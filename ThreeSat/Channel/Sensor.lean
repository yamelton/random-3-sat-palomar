module
public import ThreeSat.Channel.Entropy
import all ThreeSat.Channel.Entropy
@[expose] public section


/-! A request seen as a product of channels. Under the product reference
law, the normalized partition function is exactly the likelihood ratio
of the true observations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

open ThreeSat.Channel
namespace ThreeSat.Model.Template.Request

variable {T : Template} 

variable {J Y : Type} [Fintype J] (D : T.Request J Y) (K : Pair T.P)

abbrev Reading := (j : J) → K.obs (D.kind j).1

def suite : Law (D.Reading K) :=
  Law.tensor (fun j => K.marginal (D.kind j).1 (D.kind j).2)

def signal (y : Y) : Law (D.Reading K) :=
  Law.tensor (fun j => K.kernel (D.kind j).1 (D.ask y j))

def canon (x : D.Reading K) (j : J) : T.Msg :=
  K.guess (D.kind j).1 (D.kind j).2 (x j)

theorem canon_reference : (D.suite K).map (D.canon K) = D.reference K.messages :=
  Law.tensor_map _ (fun j => K.guess (D.kind j).1 (D.kind j).2)

theorem density_signal (y : Y) (x : D.Reading K) :
    (D.signal K y).atom x = (D.suite K).atom x * D.likelihood (D.canon K x) y := by
  rw [signal,suite,Law.tensor_atom,Law.tensor_atom,likelihood,weight,← mul_assoc,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (K.atom _ (D.correct y j) (x j)).symm

theorem density_obs (x : D.Reading K) :
    (D.prior.bind (D.signal K)).atom x = (D.suite K).atom x * D.Z (D.canon K x) := by
  rw [Law.bind_atom,Z,← Law.E_scale]
  exact D.prior.E_congr fun y => D.density_signal K y x

theorem after_obs (x : D.Reading K) (hx : 0 < (D.prior.bind (D.signal K)).atom x) :
    Cavity.after D.prior (D.signal K) x = D.predict (D.canon K x) := by
  ext f
  apply mul_left_cancel₀ hx.ne'
  rw [after_eq,D.density_obs, mul_assoc,predict,Z,tilt_eq _ (D.likelihood_nn _),
    ← Law.E_scale]
  exact D.prior.E_congr fun y => by rw [D.density_signal,mul_assoc]

theorem update_obs (f : Y → T.P.I) (ψ : T.Msg → ℝ) :
    (D.prior.bind (D.signal K)).E
        (fun x => ψ ((Cavity.after D.prior (D.signal K) x).map f)) =
      D.update K.messages f ψ := by
  refine Eq.trans (D.prior.bind (D.signal K) |>.E_congr_pos
    (g := fun x => ψ ((D.predict (D.canon K x)).map f))
    (fun x hx => by rw [D.after_obs K x hx])) ?_
  rw [Law.E_of_density (D.density_obs K),update,← D.canon_reference]
  rfl

theorem score_obs : D.score K.messages = (D.prior.bind (D.signal K)).KL (D.suite K) := by
  rw [kl_integral (Law.ac_of_density (D.density_obs K)),score,← D.canon_reference,
    Law.E_map]
  exact Law.E_congr_pos _ fun x hx => by
    rw [ratio,D.density_obs,mul_div_cancel_left₀ _ hx.ne']

def info := (D.prior.joint (D.signal K)).MI Prod.fst Prod.snd

theorem score_info : D.score K.messages + D.info K =
    D.prior.E (fun y => ∑ j, (K.kernel (D.kind j).1 (D.ask y j)).KL
      (K.marginal (D.kind j).1 (D.kind j).2)) := by
  rw [D.score_obs,info,Law.bind_info _ _ _ (fun y _ => Law.ac_of_density (D.density_signal K y))]
  apply D.prior.E_congr
  intro y
  apply Law.tensor_kl
  intro j x hx
  have he := K.atom (D.ask y j) (D.correct y j) (b := (D.kind j).1) x
  apply (Law.atom_nn _ _).lt_of_ne
  intro h₀
  rw [← h₀,zero_mul,zero_mul] at he
  exact hx.ne he

end ThreeSat.Model.Template.Request
