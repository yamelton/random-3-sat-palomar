module
public import OAI.Probability.DilutedSpin.FiniteLaw
import all OAI.Probability.DilutedSpin.FiniteLaw
@[expose] public section


/-!
Finitely supported probability laws with arbitrary sample and output types.
The representation by a finite sample space is private to the law. This
allows conditioning and comparing laws on graphs of different sizes.
-/

open OAI.DilutedSpinGlass Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

structure Law (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  finite : ∃ (ι : Type) (_ : Fintype ι) (P : FiniteLaw ι) (a : ι → Ω),
    ∀ f : Ω → ℝ, E f = P.expect fun i => f (a i)

namespace Law

variable {Ω Γ Δ : Type*}

def ofFinite {ι : Type} [Fintype ι] (P : FiniteLaw ι) (a : ι → Ω) : Law Ω where
  E f := P.expect fun i => f (a i)
  finite := ⟨ι,_,P,a,fun _ => rfl⟩

def pure (x : Ω) : Law Ω where
  E f := f x
  finite := ⟨Unit,inferInstance,FiniteLaw.uniform,fun _ => x,fun f => by simp⟩

def map (P : Law Ω) (a : Ω → Γ) : Law Γ where
  E f := P.E fun i => f (a i)
  finite := by
    obtain ⟨ι,i,P,a',h⟩ := P.finite
    exact ⟨ι,i,P,a ∘ a',fun _ => h _⟩

def bind (P : Law Ω) (Q : Ω → Law Γ) : Law Γ where
  E f := P.E fun x => (Q x).E f
  finite := by
    obtain ⟨ι,i,P₀,a,h⟩ := P.finite
    choose κ j q b hq using fun u : ι => (Q (a u)).finite
    let T : FiniteLaw (Σ u, κ u) :=
      { weight := fun x => P₀.weight x.1 * (q x.1).weight x.2
        nonneg := fun x => mul_nonneg (P₀.nonneg _) ((q _).nonneg _)
        total := by
          simp only [Fintype.sum_sigma,← Finset.mul_sum,(q _).total,mul_one,P₀.total] }
    refine ⟨_,_,T,fun x => b x.1 x.2,?_⟩
    intro f
    rw [h]
    simp only [hq,FiniteLaw.expect,T,Fintype.sum_sigma, Finset.mul_sum,mul_assoc]

def joint (P : Law Ω) (Q : Ω → Law Γ) := P.bind fun x => (Q x).map fun y => (x,y)
def prod (P : Law Ω) (Q : Law Γ) := P.joint fun _ => Q

variable (P : Law Ω)

@[ext] theorem ext {P Q : Law Ω} (h : ∀ f, P.E f = Q.E f) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

@[simp] theorem E_finite {ι : Type} [Fintype ι] (R : FiniteLaw ι) (a : ι → Ω)
    (f : Ω → ℝ) : (ofFinite R a).E f = R.expect (fun i => f (a i)) := rfl
@[simp] theorem E_pure (a : Ω) (f : Ω → ℝ) : (pure a).E f = f a := rfl
@[simp] theorem E_map (a : Ω → Γ) (f : Γ → ℝ) : (P.map a).E f = P.E fun x => f (a x) := rfl
@[simp] theorem E_bind (Q : Ω → Law Γ) (f : Γ → ℝ) :
    (P.bind Q).E f = P.E fun x => (Q x).E f := rfl
@[simp] theorem E_joint (Q : Ω → Law Γ) (f : Ω × Γ → ℝ) :
    (P.joint Q).E f = P.E fun x => (Q x).E fun y => f (x,y) := rfl
@[simp] theorem E_prod (Q : Law Γ) (f : Ω × Γ → ℝ) :
    (P.prod Q).E f = P.E fun x => Q.E fun y => f (x,y) := rfl

theorem E_congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g :=
  congrArg P.E (funext h)

theorem E_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g := by
  obtain ⟨ι,i,R,a,he⟩ := P.finite
  rw [he,he]
  exact R.expect_mono (fun _ => h _)

theorem E_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f := by
  obtain ⟨ι,i,R,a,he⟩ := P.finite
  rw [he]
  exact R.expect_nonneg (fun _ => h _)

@[simp] theorem E_const (a : ℝ) : P.E (fun _ => a) = a := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,R.expect_const]

@[simp] theorem E_add (f g : Ω → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,h,R.expect_add]

@[simp] theorem E_sub (f g : Ω → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,h,R.expect_sub]

@[simp] theorem E_neg (f : Ω → ℝ) : P.E (fun x => -f x) = -P.E f := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,R.expect_neg]

@[simp] theorem E_scale (a : ℝ) (f : Ω → ℝ) :
    P.E (fun x => a * f x) = a * P.E f := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,R.expect_mul_left]

@[simp] theorem E_mul (f : Ω → ℝ) (a : ℝ) :
    P.E (fun x => f x * a) = P.E f * a := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,R.expect_mul_right]

@[simp] theorem E_div (f : Ω → ℝ) (a : ℝ) :
    P.E (fun x => f x / a) = P.E f / a := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h,R.expect_div]

@[simp] theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  simp only [h,FiniteLaw.expect_sum]

theorem E_comm (Q : Law Γ) (f : Ω → Γ → ℝ) :
    P.E (fun x => Q.E fun y => f x y) = Q.E (fun y => P.E fun x => f x y) := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  simp only [h,FiniteLaw.expect,E_sum,E_scale]

theorem E_abs (f : Ω → ℝ) : |P.E f| ≤ P.E (fun x => |f x|) := by
  apply abs_le.mpr
  refine ⟨?_,P.E_mono fun x => le_abs_self _⟩
  rw [← E_neg]
  exact P.E_mono fun x => neg_abs_le _

theorem E_sq (f : Ω → ℝ) : P.E f ^ 2 ≤ P.E (fun x => f x ^ 2) := by
  obtain ⟨ι,i,R,x,h⟩ := P.finite
  rw [h,h]
  exact R.sq_expect_le_expect_sq _

theorem map_map (f : Ω → Γ) (g : Γ → Δ) : (P.map f).map g = P.map (g ∘ f) := rfl
@[simp] theorem map_id : P.map id = P := rfl

end Law
end ThreeSat.Discrete
