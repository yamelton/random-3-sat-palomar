module
public import ThreeSat.Channel.Incidence
import all ThreeSat.Channel.Incidence
@[expose] public section


/-! Disintegration and incidence identities for the observation
at a uniformly chosen socket of a specified public class. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

open ThreeSat.Explore
namespace ThreeSat.Channel

variable {T : Template} 

variable {P : Palette} (L : Face P)


variable {I A Y : Type}
theorem disintegrate (ν : Law Y) (K : Y → Law A) (f : A → Y → ℝ) :
    ν.E (fun y => (K y).E (fun x => f x y)) =
      (ν.bind K).E (fun x => (after ν K x).E (f x)) :=
  congrArg (fun Q : Law (A × Y) => Law.E Q (fun z => f z.1 z.2)) (swap_bayes ν K).symm

theorem posterior_of_guess (ν : Law I) (K : I → Law A) (G : A → Law I)
    (h : ∀ f : A → I → ℝ, ν.E (fun y => (K y).E (fun x => f x y)) =
      (ν.bind K).E (fun x => (G x).E (f x))) :
    posterior ν K = (ν.bind K).map G := by
  have he : (ν.bind K).joint (after ν K) = (ν.bind K).joint G :=
    Law.ext fun g => (disintegrate ν K (fun a i => g (a,i))).symm.trans (h _)
  apply Law.map_congr
  intro a ha
  apply Law.atom_ext
  intro i
  have hg := congrArg (fun Q => Law.atom Q (a,i)) he
  dsimp only at hg
  rw [Law.joint_atom,Law.joint_atom] at hg
  exact mul_left_cancel₀ ha.ne' hg

theorem weighted_type (P : Palette) (k : P.K) (g : P.I → ℝ) :
    P.mass k * (P.refLaw k).E g = ∑ i, P.e i * (ind (P.f i = k) * g i) := by
  rw [Law.E_eq_on _ _ (subset_univ _),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Palette.refAtom]
  have hp := P.pos k
  field_simp

theorem over_edge (k : P.K) (g : P.I → L.X → ℕ → ℝ) :
    P.mass k * (P.refLaw k).E (fun i => (drawHead L i).E (fun z => g i z.1 z.2)) =
      ∑ a, ∑ j ∈ L.all a, (ind (L.publicTag a j = k) * L.mass a) *
        (L.prior a).E (fun y => g (L.S.tag y j) y j) := by
  rw [weighted_type]
  conv_lhs =>
    arg 2; ext i; rhs; rw [← Law.E_scale]
  rw [across L (fun i y j => ind (P.f i = k) * g i y j)]
  rw [← over_classes L (fun y => ∑ j ∈ slots L y,
    ind (P.f (L.S.tag y j) = k) * g (L.S.tag y j) y j)]
  refine sum_congr rfl fun a _ => ?_
  have hi (y : L.Tuple a) : ∑ j ∈ slots L y,
      ind (P.f (L.S.tag y j) = k) * g (L.S.tag y j) y j =
      ∑ j ∈ L.all a, ind (L.publicTag a j = k) * g (L.S.tag y j) y j := by
    rw [slots,y.property]
    refine sum_congr rfl fun j hj => ?_
    have he := L.visible y j (by rw [y.property]; exact mem_range.mp hj)
    rw [y.property] at he
    rw [he]
  simp_rw [hi]
  rw [Law.E_sum,mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Law.E_scale]; ring

end ThreeSat.Channel
