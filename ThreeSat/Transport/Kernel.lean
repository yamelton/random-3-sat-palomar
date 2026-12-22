module
public import ThreeSat.Transport.Move
import all ThreeSat.Transport.Move
public import ThreeSat.Limits.Envelope
import all ThreeSat.Limits.Envelope
@[expose] public section


/-! Continuity of a pair of independent draws from a correction kernel. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Weak ThreeSat.Tree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Transport


open ThreeSat.Path
variable {K : ℕ → Rate → Law Rate} {D : ℕ → Test} {d : Test} {B : ℝ}

theorem close_id : Close (fun _ => Law.pure) := by
  intro ε hε
  exact Eventually.of_forall fun _ _ => by simpa using hε.le

theorem Close.sub (h : Close K) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Close (K ∘ m) := fun _ hε => hm.eventually (h _ hε)

theorem Close.converges (h : Close K) {x : Rate} {u : ℕ → Rate}
    (hu : Tendsto u atTop (𝓝 x)) :
    Limit (fun n => K n (u n)) (Measure.dirac x) := by
  apply Weak.messages
  intro i
  have he : Tendsto (fun n => (u n).val^i) atTop (𝓝 (x.val^i)) :=
    (continuous_subtype_val.tendsto x |>.comp hu).pow _
  have hn : Vanishes (fun n => (K n (u n)).E (fun y => |(u n).val-y.val|)) := by
    refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
      ha.trans_le (Law.E_nonneg _ fun _ => abs_nonneg _),fun b hb => ?_⟩
    exact (h (b/2) (by positivity)).mono fun n hn => (hn _).trans_lt (by linarith)
  have ht : Vanishes (fun n => |(u n).val^i-(K n (u n)).E (fun y => y.val^i)|) := by
    refine (hn.scale i).le (fun _ => abs_nonneg _) fun n => ?_
    rw [← Law.E_scale,← (K n (u n)).E_const ((u n).val^i),← Law.E_sub]
    exact (Law.E_abs _ _).trans (Law.E_mono _ fun y =>
      Limits.pow_lip (rate_valid _) (rate_valid _) i)
  rw [Stability.moment,integral_dirac]
  exact Limits.near he ht fun _ => (abs_sub_comm _ _).le

theorem abs_mean {Ω : Type} (P : Law Ω) {f : Ω → ℝ} (h : ∀ x, |f x| ≤ B) :
    |P.E f| ≤ B := (P.E_abs _).trans (P.E_le fun x _ => h x)

theorem Close.vary (h : Close K) (hd : Vary D d B) :
    Vary (fun n => Scheme.duplicate (K n) (D n)) d B := by
  refine ⟨fun n x => abs_mean _ fun _ => abs_mean _ fun _ => hd.bound _ _,hd.cont,?_⟩
  intro m u x hm hu
  have hh := ((h.sub hm).converges hu.fst_nhds).prod ((h.sub hm).converges hu.snd_nhds)
  have he := hh.vary (hd.sub hm)
  rw [Measure.dirac_prod_dirac,integral_dirac] at he
  exact he

end ThreeSat.Transport
