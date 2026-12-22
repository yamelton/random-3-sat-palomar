module
public import TrackMidpoint.Project
import all TrackMidpoint.Project
@[expose] public section


/-! A linear pass through each proposed unsigned row gives the exact
absolute sum checked by the original signed `stats` computation. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Enclosure ThreeSat.Radar

def deviation (v : Nat) := Nat.add (Nat.sub v 140737488355328) (Nat.sub 140737488355328 v)

noncomputable def norm : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (deviation x) ih)

theorem deviation_eq (v : Nat) : mag ((v : Int)-S) = (deviation v : Int) := by
  change mag ((v : Int)-S) = (((v-140737488355328) + (140737488355328-v) : Nat) : Int)
  rw [mag,show S = 140737488355328 from by decide]
  rw [Int.max_def]
  split <;> omega

theorem norm_eq (xs : List Nat) :
    (xs.map (fun v : Nat => mag ((v:Int)-S))).sum = (norm xs : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,deviation_eq]
    change (deviation x : Int) + (norm xs : Int) = ((deviation x + norm xs : Nat) : Int)
    omega

theorem stat_total (A : Linear.Big) (n : Nat) :
    (Linear.stats A n).1 = total n (fun i => mag (Linear.val A i)) := by
  induction n with
  | zero => unfold total; rw [show Array.range 0 = #[] from Array.eq_empty_of_size_eq_zero (by simp)]; rfl
  | succ n ih =>
    rw [Linear.stats,total,Array.range_succ,Array.foldl_append]
    simp only [ih]
    rfl

theorem stat_all (A : Linear.Big) :
    (Linear.stats A A.size).1 = (A.toList.map mag).sum := by
  have he : (List.range A.size).map (Linear.val A) = A.toList := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map,List.getElem_range,Array.getElem_toList]
    have h : i < A.size := by simpa using hi
    rw [Linear.val,Array.getD,dif_pos h]
    rfl
  rw [stat_total,total_list,← he,List.map_map]
  rfl

theorem stat_norm (xs : List Nat) {n : Nat} (h : xs.length = n) :
    (Linear.stats (signed xs) n).1 = (norm xs : Int) := by
  rw [show n = (signed xs).size by simp [signed,h],stat_all,signed,
    List.toList_toArray,List.map_map]
  exact norm_eq xs

theorem stat_neg (A : Linear.Big) {n : Nat} (h : A.size = n) :
    (Linear.stats (A.map (- ·)) n).1 = (Linear.stats A n).1 := by
  rw [show n = (A.map (- ·)).size by simp [h],stat_all,Array.size_map,stat_all,
    Array.toList_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [mag,Int.max_comm]

noncomputable def safe (r : Row) :=
  decide (r.key.1 ≤ 40 ∧ mag (1+2*r.key.2) ≤ 364 ∧
    0 < (r.wt:Int) ∧ (r.wt:Int) ≤ 5*W ∧
    (norm r.re:Int) ≤ 16*S ∧ (norm r.im:Int) ≤ 16*S)

theorem safe_fits {n : Nat} {r : Row} (hv : Row.valid n r = true) (hs : safe r = true) :
    fits n r.decode = true := by
  obtain ⟨hr,hi⟩ := lengths hv
  simpa only [fits,Row.decode,stat_norm _ hr,stat_norm _ hi,safe] using hs

theorem mirror_mag (k : Int) : mag (1+2*(-1-k)) = mag (1+2*k) := by
  rw [show 1+2*(-1-k) = -(1+2*k) by omega]
  simp [mag,Int.max_comm]

theorem safe_mirror {n : Nat} {r : Row} (hv : Row.valid n r = true) (hs : safe r = true) :
    fits n (mirror r.decode) = true := by
  obtain ⟨hr,hi⟩ := lengths hv
  have him : (signed r.im).size = n := by simp [signed,hi]
  simpa only [fits,mirror,reflect,Row.decode,mirror_mag,stat_neg _ him,
    stat_norm _ hr,stat_norm _ hi,safe] using hs

theorem prepared {A : Chart} {both : Bool} {rs : List Row} {n : Nat}
    (h : A = chart both rs) (hn : A.size ≤ 12000)
    (hv : rs.all (Row.valid n) = true) (hs : rs.all safe = true) :
    ready n A = true := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨hn, ?_⟩
  change (List.range A.size).all (fits n ∘ beam A) = true
  rw [← List.all_map (p := fits n) (f := beam A),list_beams,h,chart,
    List.toList_toArray,beams,List.all_flatMap,List.all_eq_true]
  intro r hr
  have h₁ := List.all_eq_true.mp hv r hr
  have h₂ := List.all_eq_true.mp hs r hr
  cases both <;> simp [pair,safe_fits h₁ h₂,safe_mirror h₁ h₂]

theorem safe_assemble (blocks : List (List Row)) (h : blocks.all (fun r => r.all safe) = true) :
    blocks.flatten.all safe = true := by rw [List.all_flatten]; exact h

theorem safe_cons (rs : List Row) (blocks : List (List Row))
    (h : rs.all safe = true) (t : blocks.all (fun r => r.all safe) = true) :
    (rs::blocks).all (fun r => r.all safe) = true := by
  rw [List.all_cons,h,t]
  rfl

namespace Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0

def safeName (rear : Bool) :=
  if rear then `TrackMidpoint.rear_safe else `TrackMidpoint.front_safe
def allSafe (xs : Expr) :=
  eq (mkConst `Bool) (mkApp3 (mkConst `List.all [.zero]) rowTy xs
    (mkConst `TrackMidpoint.safe)) (mkConst `Bool.true)

def checkSafe (rear : Bool) : CoreM Unit := do
  let ss ← strings rear
  let mut h := reflTrue
  let mut rows := lnil rowsTy
  for j in [0:ss.size] do
    let i := ss.size-1-j
    let r := mkConst (oneBlock rear i)
    let name := Name.num (safeName rear) i
    let t ← IO.monoMsNow
    prove name (allSafe r) reflTrue
    h := mkApp4 (mkConst `TrackMidpoint.safe_cons) r rows (mkConst name) h
    rows := lcons rowsTy r rows
    IO.println s!"{name} in {(← IO.monoMsNow)-t} ms"
  let result := mkApp2 (mkConst `TrackMidpoint.safe_assemble) rows h
  prove (safeName rear) (allSafe (mkConst (table rear))) result

end Build
end TrackMidpoint
