module
public import TrackReference.State
import all TrackReference.State
public import TrackReference.Combine
import all TrackReference.Combine
@[expose] public section


namespace TrackReference.Grid
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation Packed
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def positions := (List.range N).map (grid nodes).site
def ruleOf (v : V) : Rule := positions.zip v

theorem positions_len : positions.length = N := by simp [positions]
theorem rule_len {v : V} (hv : v.length = N) : (ruleOf v).length = N := by
  rw [ruleOf,List.length_zip,hv,positions_len,min_self]

theorem rule_agrees {x : Vec} {v : V} (hv : v.length = N) (ha : agrees x v) :
    (grid nodes).rule x = ruleOf v := by
  have he : (grid nodes).size = N := rfl
  have hl : ((grid nodes).rule x).length = N := by
    rw [ThreeSat.Propagation.Grid.rule,List.length_map,List.length_range,he]
  refine List.ext_getElem (hl.trans (rule_len hv).symm) (fun i hi hj => ?_)
  have hi' : i < N := by rwa [hl] at hi
  have hi'' : i < v.length := by rwa [hv]
  have h := ha i hi'
  rw [val,List.getElem?_eq_getElem hi''] at h
  simp only [ThreeSat.Propagation.Grid.rule,ruleOf,positions,List.getElem_zip,
    List.getElem_map,List.getElem_range,h]
  rfl

theorem rule_vector (v : V) (hv : v.length = N) :
    (grid nodes).rule v.toArray = ruleOf v :=
  rule_agrees hv (fun i _ => val_array v i)

def goodNode := (List.range W).all fun i =>
  decide (0 ≤ read nodes i ∧ read nodes i ≤ 2^24)
def goodAtom := atoms.all fun p => decide (p.1 ≤ 2^65 ∧ p.2 ≤ 2^65)

theorem nodes_ok : goodNode = true := by decide +kernel
theorem atoms_ok : goodAtom = true := by decide +kernel

theorem positions_valid (x : ℤ) (hx : x ∈ positions) : 0 ≤ x ∧ x ≤ den := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have hr : i%38 < W := Nat.mod_lt _ (by decide)
  obtain ⟨hl,hh⟩ := of_decide_eq_true (List.all_eq_true.mp nodes_ok (i%38) (List.mem_range.mpr hr))
  change 0 ≤ read nodes (i%38)*2^(130-i/38) ∧ read nodes (i%38)*2^(130-i/38) ≤ den
  refine ⟨mul_nonneg hl (by positivity),?_⟩
  have hp : (2:ℤ)^(130-i/38) ≤ 2^130 := pow_le_pow_right₀ (by decide) (Nat.sub_le ..)
  exact (mul_le_mul hh hp (by positivity) (by positivity)).trans (by decide)

theorem rule_small {v : V} (h : good C v = true) : Cell.Small den (ruleOf v) := by
  intro p hp
  have hm := List.of_mem_zip (show (p.1,p.2) ∈ List.zip positions v from hp)
  have he := positions_valid p.1 hm.1
  have hv := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p.2 hm.2)
  exact ⟨he.1,he.2,hv.trans (by decide)⟩

theorem bounds_of_mem (p : ℕ × ℕ) (h : p ∈ atoms) :
    (p.1:ℤ) ≤ 2^65 ∧ (p.2:ℤ) ≤ 2^65 := by
  have he := of_decide_eq_true (List.all_eq_true.mp atoms_ok p h)
  exact_mod_cast he

theorem raw_small {i : ℕ} (hi : i < W) : Cell.Small den (raw atoms (read nodes i)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hx₁,hx₂⟩ := bounds_of_mem x hx
  obtain ⟨hy₁,hy₂⟩ := bounds_of_mem y hy
  obtain ⟨hs₁,hs₂⟩ := of_decide_eq_true (List.all_eq_true.mp nodes_ok i (List.mem_range.mpr hi))
  have hxy : (x.1:ℤ)*y.1 ≤ square :=
    (mul_le_mul hx₁ hy₁ (by positivity) (by positivity)).trans (by decide)
  change 0 ≤ read nodes i * (square-(x.1:ℤ)*y.1) ∧
    read nodes i * (square-(x.1:ℤ)*y.1) ≤ den ∧ |(x.2:ℤ)*y.2*2^20| ≤ (Cell.J:ℤ)
  refine ⟨mul_nonneg hs₁ (sub_nonneg.mpr hxy),?_,?_⟩
  · have hh : square-(x.1:ℤ)*y.1 ≤ square := sub_le_self _ (by positivity)
    exact (mul_le_mul hs₂ hh (sub_nonneg.mpr hxy) (by positivity)).trans (by decide)
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hx₂ hy₂ (by positivity) (by positivity))
      (show (0:ℤ) ≤ 2^20 by positivity)).trans (by decide)

theorem raw_length (s : ℤ) : (raw atoms s).length = 4096 := by
  have hl (L : Atoms) : (raw L s).length = L.length * L.length := by
    simp [raw,marks]
  rw [hl]
  decide

def column (R : M) (i : ℕ) :=
  check den 66 64 (10^16) (raw atoms (read nodes i))
    ((grid nodes).rule ((methodOf R).vec i))

def left (i : ℕ) := raw atoms (read nodes i)
def right (v : V) := opposite (ruleOf v)

theorem column_ok (R : M) (i : ℕ) (a b : List ℕ)
    (hs : shape R = true) (hi : i < W)
    (ha : Cell.summary den 66 64 (left i) = a)
    (hb : Cell.summary den 66 64 (right (row R i)) = b)
    (hc : Cell.readSummary 66 (List.zipWith Nat.add a b) ≤ 10^16) :
    column R i = true := by
  have hR := (shape_sound hs).1
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 _
    (row_mem R (show i < R.length by rwa [hR]))
  have hl := (good_sound hv).1
  rw [column,vec_eq,rule_vector _ hl]
  refine Cell.check_compact den_pos (raw_small hi) (rule_small hv) ?_ ha hb hc
  rw [raw_length,rule_len hl]
  decide

def Through (R : M) (n : ℕ) := ∀ i < n, column R i = true
theorem start (R : M) : Through R 0 := fun _ h => (Nat.not_lt_zero _ h).elim
theorem extend (R : M) (n : ℕ) (h : Through R n) (k : column R n = true) :
    Through R (n+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
  · exact h i hi
  exact k

theorem checked (R : M) (h : Through R W) :
    checkBase atoms nodes (Scan.matrix R) = true :=
  List.all_eq_true.mpr (fun i hi => h i (List.mem_range.mp hi))

def expense (b : ℤ) :=
  b + roundUp (2*scale*7^62) (Nat.factorial 62)

theorem end_check {v : V} {Q : Rule} {e : ℤ} {a b : List ℕ}
    (hv : good C v = true) (hs : Cell.Small den Q) (hl : N + Q.length ≤ Cell.limit)
    (ha : Cell.summary den 66 64 (ruleOf v) = a)
    (hb : Cell.summary den 66 64 (opposite Q) = b)
    (hc : Cell.readSummary 66 (List.zipWith Nat.add a b) ≤ e) :
    check den 66 64 e (ruleOf v) Q = true := by
  apply Cell.check_compact den_pos (rule_small hv) hs _ ha hb hc
  rwa [rule_len (good_sound hv).1]

theorem verify_aux (A : Plan) (Q R P : Rule) (b : ℤ)
    (hs : A.scale = scale) (hd : A.grid.den = den)
    (he : (A.run 62).budget = b)
    (hp : A.grid.rule (A.run 62).acc = P)
    (hc : check den 66 64 (10^21-expense b) P Q = true)
    (hc' : check den 66 64 (10^30-expense b) P R = true) :
    verifyRun A 62 Q R = true := by
  simp only [verifyRun,hs,hd,he,hp]
  exact Bool.and_eq_true_iff.mpr ⟨hc,hc'⟩

theorem both (R : M) (s : Data) (fine coarse : Rule) (a b c : List ℕ)
    (hsf : Cell.smallB den fine = true) (hsc : Cell.smallB den coarse = true)
    (hlf : N + fine.length ≤ Cell.limit) (hlc : N + coarse.length ≤ Cell.limit)
    (h : Represents R 62 s) (hv : good C s.acc = true)
    (ha : Cell.summary den 66 64 (ruleOf s.acc) = a)
    (hb : Cell.summary den 66 64 (opposite fine) = b)
    (hc : Cell.summary den 66 64 (opposite coarse) = c)
    (hf : Cell.readSummary 66 (List.zipWith Nat.add a b) ≤ 10^21-expense s.budget)
    (hg : Cell.readSummary 66 (List.zipWith Nat.add a c) ≤ 10^30-expense s.budget) :
    verifyRun (planOf R) 62 fine coarse = true := by
  have h₁ := end_check hv (Cell.smallB_sound hsf) hlf ha hb hf
  have h₂ := end_check hv (Cell.smallB_sound hsc) hlc ha hc hg
  exact verify_aux (planOf R) fine coarse (ruleOf s.acc) s.budget
    rfl rfl h.budget (rule_agrees h.len h.acc) h₁ h₂

end TrackReference.Grid
