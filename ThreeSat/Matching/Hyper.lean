module
public import ThreeSat.Matching.Pattern
import all ThreeSat.Matching.Pattern
public import ThreeSat.Matching.Pop
import all ThreeSat.Matching.Pop
@[expose] public section


/-! Marginals of the exact deletion pattern. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α ι : Type*} [Fintype ι]
    {t m k j : ι → ℕ} {a : α → ι} {d : Finset α} {i : ι}

theorem ways_pre (t k : ι → ℕ) (i : ι) :
    ways t (k + unitCount i) = ways (t - unitCount i) k * t i := by
  rw [add_comm,← ways_extend,ways_unit]

theorem chance_in (ht : m ≤ t) (hm : unitCount i ≤ m) (k j : ι → ℕ) :
    chance t m (k + unitCount i) (j + unitCount i) =
      (m i:ℝ) / t i * chance (t - unitCount i) (m - unitCount i) k j := by
  have he : t - unitCount i - (m - unitCount i) = t - m := by
    funext l
    simp only [Pi.sub_apply]
    have hh : unitCount i l ≤ m l := hm l
    have hh' : m l ≤ t l := ht l
    omega
  rw [chance,chance,he,add_tsub_add_eq_tsub_right,ways_pre,ways_pre,Nat.cast_mul,Nat.cast_mul]
  ring

theorem chance_out (ht : m ≤ t) (hj : j ≤ k) (i : ι) :
    chance t m (k + unitCount i) j =
      ((t i:ℝ) - (m i:ℝ)) / t i * chance (t - unitCount i) m k j := by
  have he : t - unitCount i - m = t - m - unitCount i := tsub_right_comm
  have hd : k + unitCount i - j = k - j + unitCount i := by
    funext l
    simp only [Pi.sub_apply,Pi.add_apply]
    have hu : j l ≤ k l := hj l
    omega
  rw [chance,chance,he,hd,ways_pre,ways_pre,Nat.cast_mul,Nat.cast_mul,
    Pi.sub_apply,Nat.cast_sub (ht i)]
  ring

def exactSet (t m : ι → ℕ) (a : α → ι) (d j : Finset α) :=
  chance t m (hist a d) (hist a j)

theorem split_set {v : α} (hv : v ∉ d) (ht : m ≤ t)
    (hm : hist a (insert v d) ≤ m) (F : Finset α → ℝ) :
    (∑ j ∈ (insert v d).powerset, exactSet t m a (insert v d) j * F j) =
    ((t (a v):ℝ)-m (a v)) / t (a v) *
      (∑ j ∈ d.powerset, exactSet (t - unitCount (a v)) m a d j * F j) +
    (m (a v):ℝ) / t (a v) *
      (∑ j ∈ d.powerset, exactSet (t - unitCount (a v)) (m - unitCount (a v)) a d j * F (insert v j)) := by
  rw [sum_powerset_insert hv,mul_sum,mul_sum]
  have H := hist_succ a hv
  rw [H] at hm
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [exactSet,exactSet,H,chance_out ht (hist_mono _ (mem_powerset.mp hj)),mul_assoc]
  · apply sum_congr rfl
    intro j hj
    have hu : v ∉ j := fun he => hv (mem_powerset.mp hj he)
    rw [exactSet,exactSet,H,hist_succ a hu,chance_in ht (le_trans le_add_self hm),mul_assoc]

theorem exact_norm (ht : m ≤ t) (hm : hist a d ≤ m) (ho : hist a d ≤ t - m) :
    ∑ j ∈ d.powerset, exactSet t m a d j = 1 := by
  induction d using Finset.induction_on generalizing t m with
  | empty => simp [exactSet,chance,ways,hist,cell]
  | @insert v d hv ih =>
    have H := split_set hv ht hm (fun _ => 1)
    rw [hist_succ a hv] at hm ho
    have hs : m ≤ t - unitCount (a v) := by
      exact (le_tsub_iff_right (le_trans le_add_self (ho.trans tsub_le_self))).mpr
        (by rw [add_comm]; exact (le_tsub_iff_right ht).mp (le_trans le_add_self ho))
    have hj : hist a d ≤ t - unitCount (a v) - m := by
      rw [tsub_right_comm]
      exact le_tsub_of_add_le_right ho
    have he := ih hs (le_trans le_self_add hm) hj
    have hf := ih (tsub_le_tsub_right ht _) (le_tsub_of_add_le_right hm)
      (hj.trans (tsub_le_tsub_left tsub_le_self _))
    simp only [mul_one,he,hf] at H
    rw [H,← add_div,sub_add_cancel,div_self]
    have hh := (hm.trans ht) (a v)
    simp only [Pi.add_apply,unitCount] at hh
    exact_mod_cast Nat.ne_of_gt ((Nat.succ_pos _).trans_le hh)

theorem exact_at (ht : m ≤ t) (hm : hist a d ≤ m) (ho : hist a d ≤ t - m)
    {v : α} (hv : v ∈ d) :
    (∑ j ∈ d.powerset, exactSet t m a d j * ind (v ∈ j)) = (m (a v):ℝ) / t (a v) := by
  let D := d.erase v
  have hn : v ∉ D := notMem_erase _ _
  have hd : insert v D = d := insert_erase hv
  rw [← hd] at hm ho ⊢
  have H := split_set hn ht hm (fun j => ind (v ∈ j))
  rw [hist_succ a hn] at hm ho
  have h₀ : (∑ j ∈ D.powerset,
      exactSet (t-unitCount (a v)) m a D j * ind (v ∈ j)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have he : v ∉ j := fun hh => hn (mem_powerset.mp hj hh)
    rw [ind_false he,mul_zero]
  have hj : hist a D ≤ t - unitCount (a v) - m := by
    rw [tsub_right_comm]
    exact le_tsub_of_add_le_right ho
  have hi := exact_norm (tsub_le_tsub_right ht _) (le_tsub_of_add_le_right hm)
    (hj.trans (tsub_le_tsub_left tsub_le_self _))
  simp only [h₀,mul_zero,zero_add,mem_insert_self,ind_true,mul_one,hi] at H
  exact H

omit [Fintype ι] in
theorem hist_indicator {j : Finset α} (hj : j ⊆ d) (i : ι) :
    (hist a j i:ℝ) = ∑ v ∈ cell a d i, ind (v ∈ j) := by
  have he : (cell a d i).filter (fun v => v ∈ j) = cell a j i := by
    ext v
    rw [mem_filter,mem_cell,mem_cell]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hj h.1,h.2⟩,h.1⟩⟩
  rw [hist]
  have hw : (∑ v ∈ cell a d i, ind (v ∈ j)) =
      ∑ v ∈ cell a d i, if v ∈ j then (1:ℝ) else 0 := by
    refine sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ j <;> simp [h]
  rw [hw,sum_boole,he]

theorem exact_hist (ht : m ≤ t) (hm : hist a d ≤ m) (ho : hist a d ≤ t - m)
    (i : ι) :
    (∑ j ∈ d.powerset, exactSet t m a d j * (hist a j i:ℝ)) =
    (hist a d i:ℝ) * ((m i:ℝ)/t i) := by
  trans ∑ j ∈ d.powerset, ∑ v ∈ cell a d i, exactSet t m a d j * ind (v ∈ j)
  · apply sum_congr rfl
    intro j hj
    rw [hist_indicator (mem_powerset.mp hj),mul_sum]
  rw [sum_comm]
  trans ∑ _v ∈ cell a d i, (m i:ℝ)/t i
  · refine sum_congr rfl fun v hv => ?_
    rw [exact_at ht hm ho (mem_cell.mp hv).1,(mem_cell.mp hv).2]
  rw [sum_const,nsmul_eq_mul,hist]

end ThreeSat.Matching
