module
public import ThreeSat.Propagation.Plan
import all ThreeSat.Propagation.Plan
@[expose] public section


/-! Only the columns of the grid's top cell have to be checked. All
other columns are their dilates with an explicitly charged tail. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


namespace Scheme
variable (S : Scheme)

noncomputable def factor (i : ℕ) : ℝ := ((2:ℝ)^(i/S.width))⁻¹
theorem factor_mem (i : ℕ) : S.factor i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold factor; positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

def sameSite (i j : ℕ) := decide
  (S.grid.site (S.offset i+j) * 2^(i/S.width) = S.grid.site j)
def translates : Bool :=
  (List.range S.grid.size).all fun i =>
    (List.range (S.grid.size-S.offset i)).all (S.sameSite i)

variable {S}

theorem shift_site (h : S.translates) {i j : ℕ} (hi : i < S.grid.size)
    (hj : j < S.grid.size-S.offset i) :
    S.grid.x (S.offset i+j) = S.factor i*S.grid.x j := by
  have he := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  have hh : (S.grid.site (S.offset i+j):ℝ)*2^(i/S.width) = S.grid.site j := by exact_mod_cast he
  rw [factor,Grid.x,Grid.x,← hh]
  field_simp

theorem shift_init (h : S.translates) {i : ℕ} (hi : i < S.grid.size) :
    S.grid.x i = S.factor i*S.grid.x (i%S.width) := by
  have he : S.offset i + i%S.width = i := Nat.sub_add_cancel (Nat.mod_le _ _)
  have hh := shift_site h hi (j:=i%S.width) (by omega)
  rwa [he] at hh

theorem column_shift (h : S.translates) {i : ℕ} (hi : i < S.grid.size) (f : ℝ → ℝ) :
    S.plan.column i f =
      ∑ j ∈ range (S.grid.size-S.offset i), (read (S.vec (i%S.width)) j:ℝ) *
        f (S.factor i*S.grid.x j) := by
  have hle : S.offset i ≤ S.grid.size := le_trans (Nat.sub_le _ _) hi.le
  change (∑ j ∈ range S.grid.size,(S.entry i j:ℝ)*f (S.grid.x j)) = _
  rw [← sum_range_add_sum_Ico _ hle,sum_Ico_eq_sum_range,sum_eq_zero
    (show ∀ j ∈ range (S.offset i), (S.entry i j:ℝ)*f (S.grid.x j) = 0 by
      intro j hj; simp [entry,mem_range.mp hj]),zero_add]
  refine sum_congr rfl fun j hj => ?_
  rw [entry,if_neg (by omega),Nat.add_sub_cancel_left,shift_site h hi (mem_range.mp hj)]

theorem missing (hg : S.grid.Good) (ht : S.translates) {i : ℕ} (hi : i < S.grid.size)
    {f M} (hf : Test f M) :
    |S.grid.dot (S.vec (i%S.width)) (fun x => f (S.factor i*x)) - S.plan.column i f| ≤
      (S.omitCost i:ℝ)*M := by
  let k := S.grid.size-S.offset i
  have hk : k ≤ S.grid.size := Nat.sub_le _ _
  rw [column_shift ht hi,Grid.dot,← sum_range_add_sum_Ico _ hk,add_sub_cancel_left,
    sum_Ico_eq_sum_range,omitCost,total_eq,Int.cast_sum,sum_mul]
  have hw : S.grid.size-k = S.offset i := by unfold k offset; omega
  rw [hw]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul,magnitude_eq,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ((hf.scale (S.factor_mem i)).bound
    (Ioc_subset_Icc_self (hg.2.2.2 (k+j) (by have := mem_range.mp hj; omega)))) (abs_nonneg _)

theorem models {T : Operator} (hg : S.grid.Good) (ht : S.translates) (hw : 0 < S.width)
    (hp : 0 < S.scale) (hd : 0 < S.denominator)
    (hr : S.plan.rate ∈ Icc (0:ℝ) 7)
    (hs : ∀ {f M}, Test f M → Test (T f) M)
    (hc : ∀ (f : ℝ → ℝ) a b, T f (a*b) = T (fun x => f (a*x)) b)
    (hb : ∀ i < S.width, ∀ {f M}, Test f M →
      |(S.scale:ℝ)*T f (S.grid.x i) - S.grid.dot (S.vec i) f| ≤ (S.loss:ℝ)*M) :
    S.plan.Models T := by
  refine ⟨hg,hp,hd,hr.1,hr.2,hs,?_⟩
  intro i hi f M hf
  change i < S.grid.size at hi
  have ha := hb (i%S.width) (Nat.mod_lt _ hw) (hf.scale (S.factor_mem i))
  have hm := missing hg ht hi hf
  have he : S.plan.miss i = S.loss + S.omitCost i := read_build _ _ hi
  rw [he,Int.cast_add,add_mul]
  change |(S.scale:ℝ)*T f (S.grid.x i) - S.plan.column i f| ≤ _
  rw [shift_init ht hi,hc]
  exact (abs_sub_le _ _ _).trans (add_le_add ha hm)

end Scheme
end ThreeSat.Propagation

