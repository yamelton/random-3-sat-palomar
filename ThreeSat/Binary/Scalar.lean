module
public import ThreeSat.Binary.Average
import all ThreeSat.Binary.Average
@[expose] public section


/-! The finite scalar functional depends only on the joint law of
the prior and posterior probabilities. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

def score (b : Bool) (a : Board) (z : Row Info.Point) :=
  value (Survey.charge b a (fun i => Info.x (z i)))
    (Survey.charge b a (fun i => Info.X (z i)))
def scalar (F : Frame) (b : Bool) (P : Law Info.Point) :=
  (F.vertex b).E fun a => (Network.iid a.ports P).E (score b a)
def square (F : Frame) (P : Law Info.Point) :=
  (F.tip false).bind fun v => (Network.iid v.rest P).map (multiply v.rest)
def functional (F : Frame) (P : Law Info.Point) :=
  scalar F true (square F P) - 2*F.ratio*scalar F false P

theorem charge_congr {f g : Row ℝ} (b : Bool) (a : Board) (h : ∀ i ∈ a.ports, f i = g i) :
    Survey.charge b a f = Survey.charge b a g := by
  have he (d : Bool) : absent a.ports a d f = absent a.ports a d g :=
    prod_congr rfl fun i hi => by rw [h i hi]
  rw [Survey.charge,Survey.charge,he,he,prod_congr rfl h]

theorem observe {s : Finset ℕ} (P : ℕ → Law Ω) (K : ℕ → Ω → Law Γ)
    [Inhabited Ω] [Inhabited Γ] (f : Row Γ → ℝ) :
    (Law.batch s P).E (fun x => (Law.batch s (fun i => K i (x i))).E f) =
    (Law.batch s fun i => (P i).bind (K i)).E f :=
  congrArg (fun Q => Law.E Q f) (Law.batch_bind s P K)

variable [Inhabited Ω] (F : Frame)
theorem gain_score (b : Bool) (a : Board) (B : Row (Box Ω)) :
    gain b a B = (Law.batch a.ports fun i => (B i).law).E (score b a) := by
  rw [← distribution,Law.E_map,gain]
  apply Law.E_congr
  intro z
  unfold score
  refine congrArg₂ value (charge_congr _ _ fun i hi => ?_) (charge_congr _ _ fun i hi => ?_)
  all_goals rw [Law.trim_val _ hi]; rfl

theorem gain_scalar (b : Bool) (R : Law (Box Ω)) :
    jointGain F b R = scalar F b (R.bind Box.law) := by
  rw [jointGain,scalar]
  apply Law.E_congr; intro a
  exact (Law.E_congr _ (gain_score b a)).trans (observe (s := a.ports) (fun _ => R)
    (fun _ => Box.law) (score b a))

theorem conjunction_law (R : Law (Box Ω)) :
    (conjunction F R).bind Box.law = square F (R.bind Box.law) := by
  apply Law.ext
  intro f
  simp only [conjunction,square,Law.E_bind,Law.E_map]
  apply Law.E_congr_pos
  intro v hv
  have hh := (Ready.of_tip hv).rest
  simp only [group_law hh,Law.E_map]
  exact observe (s := v.rest) (fun _ => R) (fun _ => Box.law) _

theorem binary (R : Law (Box Ω)) :
    evaluate F R = functional F (R.bind Box.law) +
    F.beta * (totalPrice (conjunction F R) (R.map Box.x) -
      totalPrice (conjunction F R) (transfer F true (conjunction F R))) := by
  rw [cancellation,gain_scalar,gain_scalar,conjunction_law,functional]

end ThreeSat.Binary
