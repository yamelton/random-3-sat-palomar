module
public import ThreeSat.Gain.Continuity
import all ThreeSat.Gain.Continuity
@[expose] public section


/-! The finite pair law can itself be treated as an experiment. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path
abbrev Reading := Info.Point


def empirical (P : Law Reading) : Experiment where
  law := P.measure
  finite := (P.measure_mean _).integrable

variable (P : Law Reading)

theorem c_empirical (i j : ℕ) : (empirical P).c i j = P.E (mixed i j) :=
  P.integral_E _

theorem b_empirical (j : ℕ) : (empirical P).b j = P.E (fun z => x z ^ j) := by
  rw [← Experiment.c_zero,c_empirical]
  unfold mixed; simp

theorem budget_empirical : budget (empirical P) = (P.map Prod.fst).E invGap :=
  P.integral_E xGap

theorem calibrated (hf : Binary.fair P) : (empirical P).Calibrated := by
  intro l
  rw [c_empirical,b_empirical]
  unfold mixed; simp only [pow_one,pow_succ' _ l]
  exact hf (fun t => t.val ^ l)

def prior (z : Row Reading) : Rates := fun i => (z i).1
def model (z : Row Reading) : Row ℝ := fun i => X (z i)

theorem in_range {p : Row ℝ} (hp : valid p) (b : Bool) (a : Board) :
    Valid (charge b a p) := by
  rw [← prob_clean hp]
  exact ⟨Law.mass_nn _ _,Law.mass_le _ _⟩

def assess (b : Bool) (a : Board) (z : Row Reading) : Reading :=
  if h : Good b a then
    (⟨1-charge b a (Survey.val (prior z)),sub_nonneg.mpr (in_range (val_valid _) b a).2,
      sub_lt_self _ (charge_pos h _)⟩,
      ⟨1-charge b a (model z),complement (in_range (fun _ => Xr _) b a)⟩)
  else default

theorem tuple_x {b : Bool} {a : Board} (ha : Good b a) (z : Row Reading) :
    x (assess b a z) = 1-charge b a (Survey.val (prior z)) := by
  rw [assess,dif_pos ha]; rfl

theorem tuple_X {b : Bool} {a : Board} (ha : Good b a) (z : Row Reading) :
    X (assess b a z) = 1-charge b a (model z) := by
  rw [assess,dif_pos ha]; rfl

theorem tuple_info {b : Bool} {a : Board} (ha : Good b a) (z : Row Reading) :
    Info.info (assess b a z) = Binary.score b a z := by
  rw [← Binary.value_info,tuple_x ha,tuple_X ha,sub_sub_cancel,sub_sub_cancel]
  rfl

def verify (F : Frame) (b : Bool) (P : Law Reading) :=
  (F.vertex b).bind fun a => (Network.iid a.ports P).map (assess b a)

def trial (F : Frame) (b : Bool) (P : Law Reading) := empirical (verify F b P)

theorem score_eq (F : Frame) (b : Bool) : Binary.scalar F b P = (trial F b P).gain := by
  change _ = ∫ z, Info.info z ∂(verify F b P).measure
  rw [Law.integral_E,verify,Law.E_bind,Binary.scalar]
  apply Law.E_congr_pos; intro a ha
  have he : Good b a := fun e => F.three a (e ▸ ha)
  exact Law.E_congr _ fun z => (tuple_info he z).symm

theorem budget_bound {S : Scheme} {B : ℝ} (h : Bounded S B) (b : Bool)
    (hp : budget (empirical P) ≤ 5) : budget (trial S.toFrame b P) ≤ B := by
  rw [trial,budget_empirical,Law.E_map,verify,Law.E_bind]
  refine le_trans ?_ (h.usual b)
  apply Law.E_mono_pos; intro a ha
  have he : Good b a := fun e => S.three a (e ▸ ha)
  refine le_trans (b := (Network.iid a.ports P).E (fun z => inverse a.ports (prior z))) ?_ ?_
  · rw [Law.E_map]
    apply Law.E_mono; intro z
    change xGap (assess b a z) ≤ _
    rw [xGap,tuple_x he,sub_sub_cancel,← inv_inv (inverse _ _)]
    exact inv_anti₀ (inv_pos.mpr (inverse_pos _ _)) (charge_le he _)
  unfold Network.iid inverse prior
  rw [Law.batch_prod _ _ (fun _ (z : Reading) => invGap z.1),prod_const,Board.ports,card_range]
  rw [budget_empirical,Law.E_map] at hp
  exact pow_le_pow_left₀ (Law.E_nonneg P (fun z => (ip z.1).le)) hp _

end ThreeSat.Gain
