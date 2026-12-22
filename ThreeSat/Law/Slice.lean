module
public import ThreeSat.Law.Pairs
import all ThreeSat.Law.Pairs
@[expose] public section


/-!
A slice records both an event probability and the conditional law of a
transformation of the sample. The identity still makes sense at zero mass.
-/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ Ξ : Type*}

def Slice (P : Law Ω) (E : Ω → Prop) (f : Ω → Γ) (w : ℝ) (Q : Law Γ) :=
  ∀ k : Γ → ℝ, P.E (fun x => ind (E x) * k (f x)) = w * Q.E k

variable {P : Law Ω} {Q : Law Γ} {E : Ω → Prop} {f : Ω → Γ} {w : ℝ}

theorem slice_given (hw : P.mass E = w) (hg : (P.given E).map f = Q) : Slice P E f w Q := by
  intro k
  rw [← hw,← hg,E_map,mass_E_given]

theorem slice_fiber {g : Ω → Δ} {y : Δ} (hw : (P.map g).atom y = w)
    (hg : (P.fiber g y).map f = Q) : Slice P (fun x => g x = y) f w Q :=
  slice_given hw hg

theorem slice_none (P : Law Ω) (E : Ω → Prop) (f : Ω → Γ) (Q : Law Γ)
    (h : ∀ x, 0 < P.atom x → ¬ E x) : Slice P E f 0 Q := by
  intro k
  rw [zero_mul,← P.E_const 0]
  exact P.E_congr_pos fun x hx => by rw [ind_false (h x hx),zero_mul]

theorem slice_all (P : Law Ω) : Slice P (fun _ => True) id 1 P := by
  intro k
  simp

namespace Slice

theorem prob (h : Slice P E f w Q) : P.mass E = w := by
  simpa only [Law.mass,E_const,mul_one] using h (fun _ => 1)

theorem conditional (h : Slice P E f w Q) (hw : 0 < w) : (P.given E).map f = Q := by
  apply Law.ext
  intro k
  rw [E_map,E_given _ (h.prob.symm ▸ hw),h,h.prob,mul_div_cancel_left₀ _ hw.ne']

theorem project (h : Slice P E f w Q) (g : Γ → Δ) : Slice P E (g ∘ f) w (Q.map g) :=
  fun k => h (k ∘ g)

theorem change (h : Slice P E f w Q) {g : Ω → Γ} (hg : ∀ x, 0 < P.atom x → E x → f x = g x) :
    Slice P E g w Q := by
  intro k
  rw [← h k]
  apply E_congr_pos
  intro x hx
  by_cases he : E x
  · rw [hg _ hx he]
  · simp [he]

theorem lift (h : Slice P E f w Q) {K : Ω → Law Δ} {F : Ω → Δ → Prop}
    {g : Ω → Δ → Ξ} {v : ℝ} {M : Γ → Law Ξ}
    (hk : ∀ x, 0 < P.atom x → E x → Slice (K x) (F x) (g x) v (M (f x))) :
    Slice (P.joint K) (fun z => E z.1 ∧ F z.1 z.2)
      (fun z => (f z.1,g z.1 z.2)) (w*v) (Q.joint M) := by
  intro k
  simp only [E_joint,ind_and,mul_assoc,E_scale]
  rw [← Q.E_scale,← h (fun y => v * (M y).E (fun z => k (y,z)))]
  apply P.E_congr_pos
  intro x hx
  by_cases he : E x
  · rw [hk _ hx he (fun z => k (f x,z))]
  · rw [ind_false he,zero_mul,zero_mul]

theorem prod_right (h : Slice P E f w Q) (R : Law Δ) :
    Slice (P.prod R) (fun z => E z.1) (fun z => (f z.1,z.2)) w (Q.prod R) := by
  intro k
  simp only [E_prod,E_scale]
  exact h (fun y => R.E fun z => k (y,z))

theorem prod_left (h : Slice P E f w Q) (R : Law Δ) :
    Slice (R.prod P) (fun z => E z.2) (fun z => (z.1,f z.2)) w (R.prod Q) := by
  intro k
  rw [E_prod,E_prod,← E_scale]
  exact R.E_congr fun x => h (fun y => k (x,y))

end Slice
end ThreeSat.Discrete.Law
