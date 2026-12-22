module
public import ThreeSat.Binary.Uniform
import all ThreeSat.Binary.Uniform
@[expose] public section


/-! A condition on a single calibrated pair of real numbers suffices
for every finite observation channel, irrespective of its output space. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}


open Construction OAI.FixedClauseThreshold

def fair (P : Law Info.Point) :=
  ∀ f : Rate → ℝ,
    P.E (fun z => Info.X z * f z.1) = P.E (fun z => Info.x z * f z.1)

theorem fair_law (R : Law (Box Ω)) : fair (R.bind Box.law) :=
  by
    intro f
    rw [Law.E_bind,Law.E_bind]
    exact Law.E_congr R fun A => A.law_post f

theorem law_fst (R : Law (Box Ω)) :
    (R.bind Box.law).map Prod.fst = R.map Box.x := by
  apply Law.ext
  intro f
  simp only [Law.E_map,Law.E_bind,Box.law,Box.reading,Law.E_const]

def ScalarBound (S : ℕ → Scheme) := ∀ a : ℝ, 0 < a →
  ∀ᶠ n in atTop, ∀ P : Law Info.Point, P.map Prod.fst = believed (S n) n true →
    fair P → functional (S n).toFrame P ≤ a

variable {S : ℕ → Scheme} {r B τ : ℝ} (h : Family S r B τ)
include h

theorem difference_limit : Vanishes (fun n => difference (S n) n B) :=
  (((edgeTV_limit h).scale B).plus (siteTV_limit h)).plus ((h.stars false).scale B)

theorem controls_of_scalar (hf : ScalarBound S) : controls S := by
  intro a ha
  have he : 0 < a/3 := by positivity
  have hh : 0 < common B := h.pos.trans_le (h.bounded 0).common_le
  let τ := min 1 (a/3 / common B)
  have ht : τ ∈ Set.Ioc (0:ℝ) 1 := ⟨by unfold τ; positivity,min_le_left _ _⟩
  have hu : common B * τ ≤ a/3 := (le_div_iff₀' hh).mp (min_le_right _ _)
  have hz := ((balance_limit h).scale B).plus ((difference_limit h).scale (logCharge τ))
  filter_upwards [hf _ he,hz.eventually_le_const he] with n hn hv
  intro M L hl
  have hp := hn _ ((law_fst _).trans (base_rate (S n) n L)) (fair_law _)
  exact (uniform (S n) n L ht (h.bounded n) hl).trans (by linarith only [hp,hv,hu])

theorem lower (hp : peels S) (hf : ScalarBound S) : r ≤ limitingCenter 3 :=
  (h.criterion hp (controls_of_scalar h hf)).lower

theorem below (hp : peels S) (hf : ScalarBound S) : SatisfiableBelow r :=
  (h.criterion hp (controls_of_scalar h hf)).below

end ThreeSat.Binary
