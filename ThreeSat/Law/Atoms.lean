module
public import ThreeSat.Law.Basic
import all ThreeSat.Law.Basic
@[expose] public section


open OAI.DilutedSpinGlass Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

def ind (E : Prop) : ℝ := if E then 1 else 0
@[simp] theorem ind_true {E : Prop} (h : E) : ind E = 1 := if_pos h
@[simp] theorem ind_false {E : Prop} (h : ¬ E) : ind E = 0 := if_neg h
theorem ind_nonneg (E : Prop) : 0 ≤ ind E := by unfold ind; split <;> norm_num
theorem ind_le (E : Prop) : ind E ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {E F : Prop} (h : E → F) : ind E ≤ ind F := by
  by_cases he : E
  · rw [ind_true he,ind_true (h he)]
  · rw [ind_false he]; exact ind_nonneg _
theorem ind_and (E F : Prop) : ind (E ∧ F) = ind E * ind F := by
  by_cases h : E <;> simp [h]

namespace Law
variable {Ω Γ : Type*} (P : Law Ω)

def mass (E : Ω → Prop) : ℝ := P.E fun x => ind (E x)
def atom (x : Ω) : ℝ := P.mass fun y => y = x

theorem mass_nn (E : Ω → Prop) : 0 ≤ P.mass E := P.E_nonneg fun _ => ind_nonneg _
theorem mass_le (E : Ω → Prop) : P.mass E ≤ 1 :=
  (P.E_mono (fun x => ind_le (E x))).trans_eq (P.E_const 1)
theorem mass_mono {E F : Ω → Prop} (h : ∀ x, E x → F x) : P.mass E ≤ P.mass F :=
  P.E_mono fun x => ind_mono (h x)
theorem atom_nn (x : Ω) : 0 ≤ P.atom x := P.mass_nn _
theorem atom_le (x : Ω) : P.atom x ≤ 1 := P.mass_le _

theorem exists_cover : ∃ s : Finset Ω, ∀ f : Ω → ℝ, P.E f = ∑ x ∈ s, P.atom x * f x := by
  obtain ⟨ι,i,R,a,h⟩ := P.finite
  refine ⟨univ.image a,?_⟩
  intro f
  simp only [atom,mass,← P.E_mul,← P.E_sum]
  rw [h,h]
  apply R.expect_congr
  intro u
  simp [ind]

def support : Finset Ω := P.exists_cover.choose.filter fun x => 0 < P.atom x

theorem E_eq (f : Ω → ℝ) : P.E f = ∑ x ∈ P.support, P.atom x * f x := by
  rw [P.exists_cover.choose_spec f]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx h'
  have he := not_lt.mp (fun h => h' (mem_filter.mpr ⟨hx,h⟩))
  rw [le_antisymm he (P.atom_nn _),zero_mul]

@[simp] theorem mem (x : Ω) : x ∈ P.support ↔ 0 < P.atom x := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  intro h
  by_contra hn
  have he : P.atom x = 0 := by
    unfold atom mass
    rw [E_eq]
    exact sum_eq_zero fun y hy => by rw [ind_false (by rintro rfl; contradiction),mul_zero]
  exact h.ne' he

theorem E_eq_on (s : Finset Ω) (hs : P.support ⊆ s) (f : Ω → ℝ) :
    P.E f = ∑ x ∈ s, P.atom x * f x := by
  rw [P.E_eq f]
  apply sum_subset hs
  intro x _ h
  have hx := le_of_not_gt (mt (P.mem x).mpr h)
  rw [le_antisymm hx (P.atom_nn _),zero_mul]

theorem E_full [Fintype Ω] (f : Ω → ℝ) : P.E f = ∑ x, P.atom x * f x :=
  P.E_eq_on _ (subset_univ _) f

theorem total : ∑ x ∈ P.support, P.atom x = 1 := by
  simpa only [mul_one,P.E_const] using (P.E_eq (fun _ => 1)).symm

theorem atom_ext {P Q : Law Ω} (h : ∀ x, P.atom x = Q.atom x) : P = Q := by
  apply Law.ext
  intro f
  rw [P.E_eq_on _ (subset_union_left (s₂ := Q.support)),Q.E_eq_on _ (subset_union_right
    (s₁ := P.support))]
  simp_rw [h]

theorem E_mono_pos {f g : Ω → ℝ} (h : ∀ x, 0 < P.atom x → f x ≤ g x) :
    P.E f ≤ P.E g := by
  rw [P.E_eq f,P.E_eq g]
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x ((P.mem _).mp hx)) (P.atom_nn _)

theorem E_congr_pos {f g : Ω → ℝ} (h : ∀ x, 0 < P.atom x → f x = g x) :
    P.E f = P.E g :=
  le_antisymm (P.E_mono_pos fun _ ha => (h _ ha).le) (P.E_mono_pos fun _ ha => (h _ ha).ge)

theorem E_le {f : Ω → ℝ} {a : ℝ} (h : ∀ x, 0 < P.atom x → f x ≤ a) : P.E f ≤ a :=
  (P.E_mono_pos h).trans_eq (P.E_const a)
theorem E_ge {f : Ω → ℝ} {a : ℝ} (h : ∀ x, 0 < P.atom x → a ≤ f x) : a ≤ P.E f :=
  (P.E_const a).symm.trans_le (P.E_mono_pos h)

theorem map_atom (f : Ω → Γ) (y : Γ) : (P.map f).atom y = P.mass (fun x => f x = y) := rfl
theorem atom_le_map (f : Ω → Γ) (x : Ω) : P.atom x ≤ (P.map f).atom (f x) :=
  P.mass_mono fun _ h => congrArg f h

theorem bind_atom (Q : Ω → Law Γ) (y : Γ) : (P.bind Q).atom y = P.E fun x => (Q x).atom y := rfl

theorem indicator (x : Ω) (f : Ω → ℝ) :
    P.E (fun y => ind (y = x)*f y) = P.atom x*f x := by
  unfold atom mass
  rw [← E_mul]
  apply P.E_congr
  intro y
  by_cases h : y = x <;> simp [h]

theorem joint_atom (Q : Ω → Law Γ) (x : Ω) (y : Γ) :
    (P.joint Q).atom (x,y) = P.atom x * (Q x).atom y := by
  simp only [atom,mass,E_joint,Prod.mk.injEq,ind_and,E_scale]
  exact P.indicator x _

theorem prod_atom (Q : Law Γ) (x : Ω) (y : Γ) :
    (P.prod Q).atom (x,y) = P.atom x * Q.atom y := P.joint_atom _ _ _

def asFinite [Fintype Ω] : FiniteLaw Ω where
  weight := P.atom
  nonneg := P.atom_nn
  total := by simpa only [mul_one,P.E_const] using (P.E_full (fun _ => 1)).symm

theorem asFinite_E [Fintype Ω] (f : Ω → ℝ) : P.asFinite.expect f = P.E f := (P.E_full f).symm

end Law
end ThreeSat.Discrete
