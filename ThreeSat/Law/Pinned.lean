module
public import ThreeSat.Law.Reweight
import all ThreeSat.Law.Reweight
@[expose] public section


open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {J Ω O I Θ : Type*}

theorem Slice.pinned {P : Law Ω} {Q : Law O} {K : O → Law I} {w : ℝ} {E : Ω → Prop}
    {f : Ω → O × I} (h : P.Slice E f w (Q.joint K)) (R : Law J) (t : Θ) :
    (R.prod P).Slice (fun p => E p.2)
      (fun p => ((t,p.1,(f p.2).1),(f p.2).2)) w
      (((R.prod Q).map (Prod.mk t)).joint fun p => K p.2.2) := by
  intro k
  rw [E_prod,E_joint,E_map,E_prod,← Law.E_scale]
  exact R.E_congr fun j => h (fun p => k ((t,j,p.1),p.2))

theorem map_prod (P : Law Ω) (Q : Law O) (f : Ω → J) (g : O → I) :
    (P.prod Q).map (fun p => (f p.1,g p.2)) = (P.map f).prod (Q.map g) :=
  Law.ext fun _ => rfl

theorem bind_congr (P : Law Ω) {K L : Ω → Law O} (h : ∀ x, 0 < P.atom x → K x = L x) :
    P.bind K = P.bind L :=
  Law.ext fun _ => P.E_congr_pos fun x hx => by rw [h x hx]

theorem joint_congr (P : Law Ω) {K L : Ω → Law O} (h : ∀ x, 0 < P.atom x → K x = L x) :
    P.joint K = P.joint L :=
  P.bind_congr fun x hx => by rw [h x hx]

end ThreeSat.Discrete.Law
