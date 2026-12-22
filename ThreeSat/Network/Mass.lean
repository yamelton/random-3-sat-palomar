module
public import ThreeSat.Network.Finite
import all ThreeSat.Network.Finite
@[expose] public section


/-! Marginalization and homogeneity of the finite template. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Encode

theorem project {Ω Γ : Type} (P : Law Ω) (K : Ω → Law Γ) (u : ℝ)
    (f : (P.joint K).Live → P.Live) (hf : ∀ x, (f x).val = x.val.1) (a : P.Live) :
    aggregate f (fun x => u*(P.joint K).atom x) a = u*P.atom a := by
  have he : (P.joint K).E (fun x => ind (x.1 = a.val)) = P.atom a := by
    change ((P.joint K).map Prod.fst).atom a = _
    rw [Law.joint_fst]
  rw [← he,Law.E_live,aggregate,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = a
  · rw [if_pos hx,ind_true ((hf x).symm.trans (congrArg Subtype.val hx)),mul_one]
  rw [if_neg hx,ind_false (show x.val.1 ≠ a.val from fun he =>
    hx (Subtype.ext ((hf x).trans he))),mul_zero,mul_zero]

theorem massH_Live {Ω : Type} (P : Law Ω) {z : ℝ} (hz : 0 < z) :
    massH (fun x : P.Live => z*P.atom x) = z*P.H := by
  rw [massH_eq,← mul_sum,P.live_sum,mul_one,Law.H,Law.E_live,mul_sum]
  have he : z * log z = ∑ x : P.Live, z * P.atom x * log z := by
    rw [← sum_mul,← mul_sum,P.live_sum,mul_one]
  rw [he,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [Real.log_mul hz.ne' x.2.ne']; ring

namespace Plant
variable (G : Plant)

theorem face_mass (b : Bool) : (G.face b).mass =
    fun a : G.A b => G.stock b * (G.stars b).atom a := by
  funext a
  exact project (G.stars b) (G.colour b) (G.stock b) G.visible (fun _ => rfl) a

theorem paint_mass : G.paint.mass =
    fun k : G.K => G.volume * G.keys.atom k := by
  funext k
  exact project G.keys G.state G.volume G.visibleKey (fun _ => rfl) k

theorem face_sum (b : Bool) (f : Star → ℝ) :
    ∑ a : G.A b, (G.face b).mass a * f a = G.stock b * (G.stars b).E f := by
  rw [G.face_mass,Law.E_live,mul_sum]; simp only [mul_assoc]

theorem paint_sum (f : Key → ℝ) :
    ∑ k : G.K, G.paint.mass k * f k = G.volume * G.keys.E f := by
  rw [G.paint_mass,Law.E_live,mul_sum]; simp only [mul_assoc]

theorem total (b : Bool) : ∑ a, (G.face b).mass a = G.stock b := by
  simpa only [Law.E_const,mul_one] using! G.face_sum b (fun _ => 1)

theorem v_mass : variableMass G.model = G.unit :=
  (G.total true).trans (mul_one G.unit)

theorem c_mass : clauseMass G.model = G.unit * G.ratio := G.total false

theorem e_mass : wireMass G.model = G.volume := by
  change ∑ k, G.paint.mass k = _
  simpa only [Law.E_const,mul_one] using! G.paint_sum (fun _ => 1)

theorem face_H (b : Bool) : massH (G.face b).mass = G.stock b * (G.stars b).H := by
  erw [G.face_mass,massH_Live _ (G.stock_range b).1]

theorem paint_H : massH G.paint.mass = G.volume * G.keys.H := by
  erw [G.paint_mass,massH_Live _ G.volume_range.1]

end Plant

end ThreeSat.Network
