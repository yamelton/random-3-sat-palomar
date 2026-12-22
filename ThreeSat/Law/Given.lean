module
public import ThreeSat.Law.Atoms
import all ThreeSat.Law.Atoms
@[expose] public section


/-! Elementary conditioning on discrete observations of arbitrary type. -/

open OAI.DilutedSpinGlass Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ : Type*} (P : Law Ω)

def restrict (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (h : 0 < P.E w) : Law Ω where
  E f := (P.E fun x => w x * f x)/P.E w
  finite := by
    obtain ⟨ι,i,R,a,he⟩ := P.finite
    let W : FiniteLaw ι :=
      { weight := fun x => R.weight x * w (a x)/P.E w
        nonneg := fun x => div_nonneg (mul_nonneg (R.nonneg _) (hw _)) h.le
        total := by
          rw [← sum_div]
          change R.expect (fun x => w (a x)) / P.E w = 1
          rw [← he,div_self h.ne'] }
    refine ⟨ι,i,W,a,?_⟩
    intro f
    rw [he (fun x => w x*f x)]
    simp only [FiniteLaw.expect,W,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]

def given (E : Ω → Prop) : Law Ω :=
  if h : 0 < P.mass E then P.restrict (fun x => ind (E x)) (fun _ => ind_nonneg _) h else P

theorem E_given {E : Ω → Prop} (h : 0 < P.mass E) (f : Ω → ℝ) :
    (P.given E).E f = (P.E fun x => ind (E x)*f x)/P.mass E := by
  rw [given,dif_pos h]
  rfl

theorem atom_given {E : Ω → Prop} (h : 0 < P.mass E) (x : Ω) :
    (P.given E).atom x = P.atom x * ind (E x) / P.mass E := by
  change (P.given E).E (fun y => ind (y = x)) = _
  rw [P.E_given h,← P.indicator x (fun y => ind (E y))]
  congr 1
  exact P.E_congr (fun _ => mul_comm _ _)

theorem mass_pos_iff (E : Ω → Prop) : 0 < P.mass E ↔ ∃ x, 0 < P.atom x ∧ E x := by
  refine ⟨fun h => ?_,?_⟩
  · by_contra! h'
    have hz : P.mass E ≤ 0 := P.E_le fun x hx => (ind_false (h' x hx)).le
    exact h.not_ge hz
  · rintro ⟨x,hx,h⟩
    exact hx.trans_le (P.mass_mono fun y hy => by rw [hy]; exact h)

theorem atom_map_pos (f : Ω → Γ) (y : Γ) :
    0 < (P.map f).atom y ↔ ∃ x, 0 < P.atom x ∧ f x = y := P.mass_pos_iff _

theorem mass_E_given (E : Ω → Prop) (f : Ω → ℝ) :
    P.mass E * (P.given E).E f = P.E fun x => ind (E x)*f x := by
  rcases (P.mass_nn E).eq_or_lt with h|h
  · rw [← h,zero_mul,← P.E_const 0]
    apply P.E_congr_pos
    intro x hx
    have hn : ¬ E x := fun he => (P.mass_pos_iff E).mpr ⟨x,hx,he⟩ |>.ne' <| h.symm
    rw [ind_false hn,zero_mul]
  · rw [P.E_given h,mul_div_cancel₀ _ h.ne']

def fiber (f : Ω → Γ) (y : Γ) := P.given fun x => f x = y
def post (f : Ω → Γ) (x : Ω) := P.fiber f (f x)

theorem atom_fiber (f : Ω → Γ) {y : Γ} (hy : 0 < (P.map f).atom y) (x : Ω) :
    (P.fiber f y).atom x = P.atom x * ind (f x = y) / (P.map f).atom y :=
  P.atom_given hy x

theorem fiber_pos (f : Ω → Γ) {y : Γ} (hy : 0 < (P.map f).atom y) (x : Ω) :
    0 < (P.fiber f y).atom x ↔ 0 < P.atom x ∧ f x = y := by
  rw [P.atom_fiber f hy,lt_div_iff₀ hy,zero_mul]
  by_cases h : f x = y <;> simp [h]

theorem fiber_map (f : Ω → Γ) (g : Ω → Δ) (y : Γ) (z : Δ) :
    (P.map f).atom y * ((P.fiber f y).map g).atom z =
      (P.map fun a => (f a,g a)).atom (y,z) := by
  change P.mass _ * (P.given _).E _ = _
  rw [mass_E_given]
  simp only [atom,mass,E_map,Prod.mk.injEq,ind_and]

theorem fiber_atom (f : Ω → Γ) (y : Γ) (x : Ω) :
    (P.map f).atom y * (P.fiber f y).atom x = P.atom x * ind (f x = y) := by
  change P.mass _ * (P.given _).E (fun a => ind (a = x)) = _
  rw [mass_E_given,← P.indicator x (fun a => ind (f a = y))]
  exact P.E_congr fun _ => mul_comm _ _

theorem disintegrate (f : Ω → Γ) :
    (P.map f).joint (P.fiber f) = P.map fun x => (f x,x) := by
  apply atom_ext
  rintro ⟨y,x⟩
  rw [joint_atom,fiber_atom]
  simp only [atom,mass,E_map,Prod.mk.injEq,ind_and]
  rw [← E_mul]
  apply E_congr
  intro a
  by_cases h : a = x <;> simp [h,mul_comm]

theorem cond_E (f : Ω → Γ) (g : Γ → Ω → ℝ) :
    (P.map f).E (fun y => (P.fiber f y).E (g y)) = P.E (fun x => g (f x) x) :=
  congrArg (fun Q : Law (Γ × Ω) => Q.E (fun a => g a.1 a.2)) (P.disintegrate f)

theorem post_E (f : Ω → Γ) (g : Ω → ℝ) :
    P.E (fun x => (P.post f x).E g) = P.E g := P.cond_E f (fun _ => g)

theorem post_atom (f : Ω → Γ) (g : Ω → Δ) {x : Ω} (hx : 0 < P.atom x) :
    ((P.post f x).map g).atom (g x) =
      (P.map fun a => (f a,g a)).atom (f x,g x)/(P.map f).atom (f x) := by
  apply (eq_div_iff (hx.trans_le (P.atom_le_map f x)).ne').mpr
  rw [mul_comm]
  exact P.fiber_map f g _ _

end ThreeSat.Discrete.Law
