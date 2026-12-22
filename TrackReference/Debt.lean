module
public import TrackReference.Packed
import all TrackReference.Packed
public import TrackReference.Codec
import all TrackReference.Codec
@[expose] public section


/-! Compute all truncation charges by removing successive blocks of
38 entries in each column. The k-th block of 38 outputs charges the
absolute sum of the last k blocks in each arrival column. -/

namespace TrackReference.Packed
open ThreeSat ThreeSat.Reference ThreeSat.Propagation Finset
set_option maxHeartbeats 75000
set_option maxRecDepth 8192

def methodOf (R : M) := scheme nodes (Scan.matrix R)
def planOf (R : M) := (methodOf R).plan

theorem vec_eq (R : M) (i : ℕ) :
    (methodOf R).vec i = (row R i).toArray := by
  simp only [methodOf,scheme,Scheme.vec,Scan.matrix,row,List.getElem?_toArray,List.getElem?_map]
  cases R[i]? <;> rfl

theorem entry_eq (R : M) (i j : ℕ) :
    (planOf R).coeff i j =
      Polynomial.delay (i-i%W) (entries R (i%W)) j := by
  change (methodOf R).entry i j = _
  rw [Scheme.entry,vec_eq,val_array]
  rfl

def costOf (L : V) := (10:ℤ)^16 + sum (L.map magnitude)
def first (L : V) := sum ((L.take W).map magnitude)
def rest (A : M) := A.map (fun v => v.drop W)

def sweep : ℕ → M → V × V :=
  Nat.rec (fun A => ([],List.replicate A.length (10^16)))
    (fun _ ih A =>
      let p := ih (rest A)
      (p.1 ++ p.2,List.zipWith (·+·) p.2 (A.map first)))

def debtData (R : M) := (sweep H R).1

def lengths (h : ℕ) (R : M) := ∀ L ∈ R, L.length = h*W

theorem lengthsOf {R : M} (hs : shape R = true) : lengths H R := by
  intro L hL
  exact (good_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 L hL)).1

theorem rest_len (A : M) : (rest A).length = A.length := List.length_map _

theorem lengths_rest {h : ℕ} {A : M} (ha : lengths (h+1) A) :
    lengths h (rest A) := by
  intro L hl
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hl
  rw [List.length_drop,ha K hK,Nat.succ_mul,Nat.add_sub_cancel]

theorem row_rest (A : M) (i : ℕ) : row (rest A) i = (row A i).drop W := by
  simp only [row,rest,List.getElem?_map]
  cases A[i]? <;> simp

theorem split_cost (L : V) : costOf (L.drop W)+first L = costOf L := by
  have he : sum (L.map magnitude) =
      sum ((L.take W).map magnitude) + sum ((L.drop W).map magnitude) := by
    unfold sum
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [costOf,costOf,first,he,add_assoc,add_comm (sum ((L.drop W).map magnitude))]

theorem combine_costs (A : M) :
    List.zipWith (·+·) ((rest A).map costOf) (A.map first) = A.map costOf := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    rw [show rest (p::A) = p.drop W :: rest A from rfl,
      List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,split_cost]

theorem sweep_total (h : ℕ) (A : M) (ha : lengths h A) :
    (sweep h A).2 = A.map costOf := by
  induction h generalizing A with
  | zero =>
    change List.replicate A.length ((10:ℤ)^16) = A.map costOf
    induction A with
    | nil => rfl
    | cons p A ih =>
      have hp := ha p List.mem_cons_self
      have hh : p = [] := List.length_eq_zero_iff.mp (by simpa using hp)
      rw [List.length_cons,List.replicate_succ,List.map_cons,hh,
        ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))]
      simp [costOf,sum]
  | succ h ih =>
    change List.zipWith (·+·) (sweep h (rest A)).2 (A.map first) = _
    rw [ih _ (lengths_rest ha),combine_costs]

theorem sweep_cons (h : ℕ) (A : M) (ha : lengths (h+1) A) :
    (sweep (h+1) A).1 = (sweep h (rest A)).1 ++ (rest A).map costOf := by
  change (sweep h (rest A)).1 ++ (sweep h (rest A)).2 = _
  rw [sweep_total h _ (lengths_rest ha)]

theorem sweep_len (h : ℕ) (A : M) (ha : lengths h A) :
    (sweep h A).1.length = h*A.length := by
  induction h generalizing A with
  | zero => simp [sweep]
  | succ h ih =>
    rw [sweep_cons _ _ ha,List.length_append,ih _ (lengths_rest ha),
      List.length_map,rest_len,Nat.succ_mul]

theorem sweep_eq (h : ℕ) (A : M) (ha : lengths h A) (hl : A.length = W)
    (i : ℕ) (hi : i < h*W) :
    val (sweep h A).1 i =
      costOf ((row A (i%W)).drop (h*W-(i-i%W))) := by
  induction h generalizing A with
  | zero => simp at hi
  | succ h ih =>
    have hr := lengths_rest ha
    have hr' := rest_len A
    have hm : (sweep h (rest A)).1.length = h*W := by rw [sweep_len _ _ hr,hr',hl]
    rw [sweep_cons h _ ha]
    rw [Nat.succ_mul] at hi ⊢
    by_cases h₁ : i < h*W
    · have he : val ((sweep h (rest A)).1 ++ (rest A).map costOf) i =
          val (sweep h (rest A)).1 i := by
        rw [val,List.getElem?_append_left (by omega)]
        rfl
      rw [he,ih _ hr (hr'.trans hl) h₁,row_rest,List.drop_drop,
          show W+(h*W-(i-i%W)) = h*W+W-(i-i%W) by omega]
    · have h₂ : i%W = i-h*W := by unfold W at *; omega
      have h₃ : h*W+W-(i-i%W) = W := by omega
      rw [h₃,val,List.getElem?_append_right (by omega),hm]
      change val ((rest A).map costOf) (i-h*W) = _
      rw [val_rowmap _ _ (by omega),row_rest,h₂]

theorem debt_length {R : M} (hs : shape R = true) : (debtData R).length = N := by
  rw [debtData,sweep_len _ _ (lengthsOf hs),(shape_sound hs).1]
  rfl

theorem omitted (L : V) (hl : L.length = N) (u : ℕ) (hu : u ≤ N) :
    total u (fun j => magnitude (read L.toArray (N-u+j))) =
      sum ((L.drop (N-u)).map magnitude) := by
  have hd : (L.drop (N-u)).length = u := by rw [List.length_drop,hl]; omega
  rw [total_eq,list_sum,List.length_map,hd]
  apply sum_congr rfl
  intro j hj
  rw [val_map _ _ (by rw [hd]; exact mem_range.mp hj),val_drop,val_array]

theorem plan_miss (S : Scheme) (i : ℕ) (hi : i < S.grid.size) :
    S.plan.miss i = S.loss + S.omitCost i :=
  read_build _ (fun j => S.loss + S.omitCost j) hi

theorem debt_eq {R : M} (hs : shape R = true) (i : ℕ) (hi : i < N) :
    (planOf R).miss i = val (debtData R) i := by
  rw [planOf,plan_miss _ _ (show i < (methodOf R).grid.size from hi),debtData,
      sweep_eq H _ (lengthsOf hs) (shape_sound hs).1 _ hi]
  unfold Scheme.omitCost
  rw [vec_eq]
  change 10^16 + total (i-i%W) (fun j => magnitude
    (read (row R (i%W)).toArray (N-(i-i%W)+j))) = _
  rw [omitted _ ((shape_sound hs).2 _ (Nat.mod_lt _ (by decide : 0 < W))).1 _ (by omega)]
  rfl

end TrackReference.Packed
