module
public import TrackReference.Grid
import all TrackReference.Grid
@[expose] public section


/-!
The 2,052 control sites are already ordered by dyadic level.
Each of the 54 complete levels has 38 normalized nodes strictly
above the half endpoint. Taking a low part doubles the remaining
coordinates and brings the next level to the same fixed nodes.
-/

namespace TrackReference.Levels
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Packed
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def level (t : ℕ) := nodes.toList.map (fun x => x*2^t)

def sites : ℕ → ℕ → V :=
  Nat.rec (fun _ => []) fun _ ih t => level t ++ ih (t-1)

theorem sites_succ (n t : ℕ) : sites (n+1) t = level t ++ sites n (t-1) := rfl
theorem level_len (t : ℕ) : (level t).length = W := by rw [level,List.length_map];rfl

theorem nodes_valid :
    nodes.toList.all (fun x => decide (2^23 < x ∧ x ≤ 2^24)) = true := by decide +kernel

theorem node_bounds (x : ℤ) (hx : x ∈ nodes.toList) : 2^23 < x ∧ x ≤ 2^24 :=
  of_decide_eq_true (List.all_eq_true.mp nodes_valid x hx)

theorem top (x : ℤ) (hx : x ∈ level 130) : den < 2*x ∧ x ≤ den := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hh⟩ := node_bounds y hy
  rw [← mul_assoc,show den = (2:ℤ)^24*2^130 from rfl]
  exact ⟨mul_lt_mul_of_pos_right (by omega) (by positivity),
    mul_le_mul_of_nonneg_right hh (by positivity)⟩

theorem below (n t : ℕ) (ht : t ≤ 129) (x : ℤ) (hx : x ∈ sites n t) :
    2*x ≤ den := by
  induction n generalizing t with
  | zero => cases hx
  | succ n ih =>
    rw [sites_succ,List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hl,hh⟩ := node_bounds y hy
      have hp : (2:ℤ)^t ≤ 2^129 := pow_le_pow_right₀ (by decide) ht
      rw [← mul_assoc,show den = (2*(2:ℤ)^24)*2^129 from rfl]
      exact mul_le_mul (by omega) hp (by positivity) (by positivity)
    · exact ih _ (by omega) hx

theorem level_twice (t : ℕ) :
    (level t).map (fun x => 2*x) = level (t+1) := by
  simp only [level,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x _
  rw [pow_succ']
  ring

theorem twice (n t : ℕ) (h : n ≤ t) :
    (sites n t).map (fun x => 2*x) = sites n (t+1) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [sites_succ,sites_succ,List.map_append,level_twice,ih _ (by omega),
      show t-1+1 = t by omega,Nat.add_sub_cancel]

def listed (a v : V) : Rule := opposite (a.zip v)

theorem listed_append (a b v : V) (ha : a.length = W) (hv : W ≤ v.length) :
    listed (a++b) v = listed a (v.take W) ++ listed b (v.drop W) := by
  have he : a.length = (v.take W).length := by rw [ha,List.length_take,min_eq_left hv]
  have h : (a++b).zip v = a.zip (v.take W) ++ b.zip (v.drop W) := by
    rw [← List.zip_append he,List.take_append_drop]
  rw [listed,h,opposite,List.map_append]
  rfl

theorem first_mem {a v : V} {p : Point} (h : p ∈ listed a v) : p.1 ∈ a := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (show (q.1,q.2) ∈ List.zip a v from hq)).1

theorem dilate_list (a v : V) :
    (listed a v).map dilate = listed (a.map (fun x => 2*x)) v := by
  simp [listed,opposite,List.zip_map_left,List.map_map,Function.comp_def,dilate]

theorem high_eq (L R : Rule) (hl : ∀ p ∈ L, den < 2*p.1)
    (hr : ∀ p ∈ R, 2*p.1 ≤ den) : high den (L++R) = L := by
  have hx : high den L = L :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hl p hp)
  have hy : high den R = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp h
    exact (not_lt_of_ge (hr p hp)) (of_decide_eq_true h)
  rw [high,List.filter_append]
  exact (congrArg₂ List.append hx hy).trans (List.append_nil _)

theorem low_eq (L R : Rule) (hl : ∀ p ∈ L, den < 2*p.1)
    (hr : ∀ p ∈ R, 2*p.1 ≤ den) : low den (L++R) = R.map dilate := by
  let f := fun p : Point => decide (2*p.1 ≤ den)
  have hx : L.filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp h
    exact (not_le_of_gt (hl p hp)) (of_decide_eq_true h)
  have hy : R.filter f = R :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hr p hp)
  change ((L++R).filter f).map dilate = _
  rw [List.filter_append,hx,hy,List.nil_append]

def peak (v : V) :=
  let L := listed (level 130) v
  Nat.add L.length (Nat.mul Cell.B (Cell.packed den 66 L))

def blocks : ℕ → V → List ℕ :=
  Nat.rec (fun _ => List.replicate 11 0)
    (fun _ ih v => peak (v.take W) :: ih (v.drop W))

theorem cell_eq (n : ℕ) (v : V) (hn : n ≤ Packed.H) (hv : v.length = n*W) :
    Cell.summary den 66 (n+10) (listed (sites n 130) v) = blocks n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hv' : W ≤ v.length := by rw [hv,Nat.succ_mul];omega
    have hl : ∀ p ∈ listed (level 130) (v.take W), den < 2*p.1 :=
      fun p hp => (top _ (first_mem hp)).1
    have hr : ∀ p ∈ listed (sites n 129) (v.drop W), 2*p.1 ≤ den :=
      fun p hp => below n 129 (by decide) _ (first_mem hp)
    have hw : (v.drop W).length = n*W := by
      rw [List.length_drop,hv,Nat.succ_mul,Nat.add_sub_cancel]
    have hn' : n ≤ 129 := by unfold Packed.H at hn; omega
    rw [sites_succ,listed_append _ _ _ (level_len _) hv',
        show n+1+10 = n+10+1 by omega,Cell.summary_succ]
    change ((high den (listed (level 130) (v.take W) ++ listed (sites n 129) (v.drop W))).length +
        Cell.B * Cell.packed den 66
          (high den (listed (level 130) (v.take W) ++ listed (sites n 129) (v.drop W)))) ::
        Cell.summary den 66 (n+10)
          (low den (listed (level 130) (v.take W) ++ listed (sites n 129) (v.drop W))) = _
    rw [high_eq _ _ hl hr,low_eq _ _ hl hr,dilate_list,twice _ _ hn',ih _ (by omega) hw]
    rfl

set_option maxHeartbeats 0 in
theorem site_data : Grid.positions = sites 54 130 := by decide +kernel

theorem control (v : V) (h : v.length = N) :
    Cell.summary den 66 64 (Grid.right v) = blocks 54 v := by
  rw [Grid.right,Grid.ruleOf,site_data]
  exact cell_eq 54 v (by decide) h

end TrackReference.Levels
