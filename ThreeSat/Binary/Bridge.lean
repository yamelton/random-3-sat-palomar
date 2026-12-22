module
public import ThreeSat.Binary.Transport
import all ThreeSat.Binary.Transport
@[expose] public section


/-! No channel-dependent constants appear in the comparison. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

open ThreeSat.Path
theorem price_compare (R : Law (Box Ω)) (P : Law Couple)
    (hh : (R.map Box.x).E invGap ≤ 5) :
    |totalPrice R (P.map Prod.fst) - totalPrice R (P.map Prod.snd)| ≤ 15*√(effort P) := by
  let f (z : Couple) := √|z.1.val - z.2.val|
  have hf : P.E f ≤ √(effort P) :=
    le_sqrt_of_sq_le ((P.E_sq _).trans_eq (Law.E_congr _ fun _ => sq_sqrt (abs_nonneg _)))
  refine le_trans (b := 3 * √(effort P) * (R.map Box.x).E invGap) ?_
    (by nlinarith only [hh,sqrt_nonneg (effort P)])
  rw [totalPrice,totalPrice,← Law.E_sub,Law.E_map,← Law.E_scale]
  refine (Law.E_abs _ _).trans ?_
  apply Law.E_mono; intro A
  rw [Law.E_map,Law.E_map,← Law.E_sub]
  refine (Law.E_abs _ _).trans ((Law.E_mono P fun z => A.price_change z.1 z.2).trans ?_)
  rw [Law.E_mul,Law.E_scale]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) (ip _).le

namespace Construction
variable (S : Scheme) (n : ℕ)

def believed (b : Bool) := (S.history b n).map (S.estimate b n)
def coupling (b : Bool) :=
  ((S.history b n).joint (S.estimated n b)).map
    fun z => (S.estimate b n z.1,number b z.2)
def shifted := route S.toFrame true (coupling S n false)

theorem believed_cap (b : Bool) : (believed S n b).E invGap ≤ S.cap b := S.estimate_cap _ _

theorem coupling_left (b : Bool) : (coupling S n b).map Prod.fst = believed S n b := by
  apply Law.ext; intro f
  simp only [coupling,Law.E_map,Law.E_joint,Law.E_const,believed]

theorem estimated_mean (b : Bool) (f : Inside → ℝ) :
    (S.history b n).E (fun x => (S.estimated n b x).E f) =
    (S.tip b).E fun v => (Network.iid v.rest (S.history (!b) n)).E fun t =>
      f ⟨v,t,S.guess (!b) n t⟩ := by
  simp only [Scheme.estimated,Law.E_map]
  rw [S.inside_E]
  simp only [Scheme.arrival,Scheme.fill,Scheme.sample,Law.E_bind,Law.E_map,Law.E_joint,Law.E_const]

theorem coupling_right (b : Bool) :
    (coupling S n b).map Prod.snd = fire S.toFrame b (believed S n (!b)) := by
  apply Law.ext
  intro f
  refine (estimated_mean S n b fun u => f (number b u)).trans ?_
  rw [fire,Law.E_bind,believed]
  exact Law.E_congr _ fun v => iid_send b _ _ v f

theorem effort_eq (b : Bool) : effort (coupling S n b) = S.spread b n := by
  simp only [effort,coupling,Law.E_map,Law.E_joint,Scheme.spread,abs_sub_comm]

theorem shifted_left :
    (shifted S n).map Prod.fst = (coupling S n true).map Prod.snd := by
  rw [shifted,route_fst,coupling_left,coupling_right,Bool.not_true]

theorem shifted_right :
    (shifted S n).map Prod.snd =
      fire S.toFrame true (fire S.toFrame false (believed S n true)) := by
  rw [shifted,route_snd,coupling_right,Bool.not_false]

def balanceLoss := 15 * √(S.spread true n) + 15 * √(effort (shifted S n))

theorem price_bound [Inhabited Ω] {B : ℝ} (hb : Bounded S B) (R : Law (Box Ω))
    (hr : R.map Box.x = believed S n true) :
    |totalPrice (conjunction S.toFrame R) (R.map Box.x) -
      totalPrice (conjunction S.toFrame R) (transfer S.toFrame true (conjunction S.toFrame R))| ≤
      balanceLoss S n := by
  have hh : ((conjunction S.toFrame R).map Box.x).E invGap ≤ 5 := by
    rw [and_eq,hr]
    exact (and_cap _ _).trans ((believed_cap _ _ _).trans (hb.cap _))
  have hl := price_compare (conjunction S.toFrame R) (coupling S n true) hh
  have hu := price_compare (conjunction S.toFrame R) (shifted S n) hh
  rw [coupling_left,effort_eq] at hl
  rw [shifted_left,shifted_right] at hu
  rw [transfer_eq,and_eq,hr]
  exact (abs_sub_le _ _ _).trans (add_le_add hl hu)

theorem cost_bound [Inhabited Ω] {B : ℝ} (hb : Bounded S B) (R : Law (Box Ω))
    (hr : R.map Box.x = believed S n true) :
    evaluate S.toFrame R ≤ functional S.toFrame (R.bind Box.law) +
      B * balanceLoss S n := by
  rw [binary]
  have he := price_bound S n hb R hr
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) S.pos.le).trans
    (mul_le_mul_of_nonneg_right hb.beta (by unfold balanceLoss; positivity)))

theorem effort_limit {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ) :
    Vanishes (fun n => effort (shifted (S n) n)) := by
  refine Vanishes.sublinear B (((h.spread false).scale B).scale 3)
    (fun _ => Law.E_nonneg _ fun _ => abs_nonneg _) (fun _ ht => Eventually.of_forall fun n => ?_)
  have hh := effort_route (h.bounded n) true (coupling (S n) n false) (by
    rw [coupling_left]
    exact (believed_cap _ _ _).trans ((h.bounded n).cap _)) ht
  rw [effort_eq] at hh
  exact hh

theorem balance_limit {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ) :
    Vanishes (fun n => balanceLoss (S n) n) := by
  simpa only [Real.sqrt_zero,mul_zero,zero_add] using!
    (((h.spread true).sqrt.const_mul 15).add ((effort_limit h).sqrt.const_mul 15))

end Construction
end ThreeSat.Binary

