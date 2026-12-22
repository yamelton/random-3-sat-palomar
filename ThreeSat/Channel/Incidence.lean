module
public import ThreeSat.Channel.Sensor
import all ThreeSat.Channel.Sensor
public import ThreeSat.Explore.Heads
import all ThreeSat.Explore.Heads
@[expose] public section


/-! Equivalent ways to sample an edge end. The laws are left
unnormalized so that the identities apply to either face. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

open ThreeSat.Explore
namespace ThreeSat.Channel

variable {T : Template} 

variable {P : Palette} (L : Face P)


theorem over_classes (g : L.X → ℝ) :
    ∑ a, L.mass a * (L.prior a).E (fun y => g y.val) = ∑ y, L.d y * g y := by
  rw [← sum_colours L.S.classOf (fun y => L.d y * g y)]
  refine sum_congr rfl fun a _ => ?_
  erw [Face.prior,prior_E,mul_sum]
  exact sum_congr rfl fun y _ => by
    change L.mass a * (L.d y / L.mass a * g y) = _
    rw [← mul_assoc,mul_div_cancel₀ _ (L.pos _).ne']

theorem over_colours (P : Palette) (g : P.I → ℝ) :
    ∑ k, P.mass k * (P.prior k).E (fun i => g i.val) = ∑ i, P.e i * g i := by
  rw [← sum_colours P.f (fun i => P.e i * g i)]
  refine sum_congr rfl fun k _ => ?_
  erw [Palette.prior,prior_E,mul_sum]
  exact sum_congr rfl fun i _ => by
    change P.mass k * (P.e i / P.mass k * g i) = _
    rw [← mul_assoc,mul_div_cancel₀ _ (P.pos _).ne']

theorem across (g : P.I → L.X → ℕ → ℝ) :
    ∑ i, P.e i * (drawHead L i).E (fun x => g i x.1 x.2) =
      ∑ y, L.d y * ∑ j ∈ slots L y, g (L.S.tag y j) y j := by
  have he (i : P.I) : P.e i * (drawHead L i).E (fun x => g i x.1 x.2) =
      ∑ y, L.d y * ∑ j ∈ allowed L y i, g i y j := by
    rw [← mix_E,mix,heads,sum_sigma,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [weight,← mul_assoc,mul_div_cancel₀ _ (P.active _).1.ne']
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,← sum_fiberwise_of_maps_to (g := L.S.tag y)
    (fun j (_ : j ∈ slots L y) => mem_univ _) (fun j => g (L.S.tag y j) y j)]
  exact congrArg (L.d y * ·) (sum_congr rfl fun i _ =>
    sum_congr rfl fun j hj => by rw [(mem_cell.mp hj).2])

theorem from_edge (g : P.I → ℝ) :
    ∑ y, L.d y * ∑ j ∈ slots L y, g (L.S.tag y j) = ∑ i, P.e i * g i := by
  simpa only [Law.E_const] using (across L (fun i _ _ => g i)).symm

theorem signs (g : P.I → ℝ) :
    ∑ a, L.mass a * (L.prior a).E (fun y => ∑ j : (L.full a).val, g (L.S.tag y j)) =
      ∑ i, P.e i * g i := by
  rw [← from_edge L,← over_classes L (fun y => ∑ j ∈ slots L y, g (L.S.tag y j))]
  refine sum_congr rfl fun a _ => congrArg (L.mass a * ·) (Law.E_congr _ fun y => ?_)
  rw [slots,y.property]
  exact sum_coe_sort (L.full a).val (fun j => g (L.S.tag y j))

end ThreeSat.Channel

