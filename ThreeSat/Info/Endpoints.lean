module
public import ThreeSat.Info.Variances
import all ThreeSat.Info.Variances
@[expose] public section


/-!
Exact equality in the two extremal cases. No approximation or numerical
constant occurs in these identities.
-/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
open scoped NNReal
noncomputable section

namespace ThreeSat.Info.Experiment
variable {E : Experiment}

theorem Blind.power (he : E.Blind) (d : ℕ) : (E.power d).Blind := by
  have he' := sub_eq_zero.mp he
  rw [Blind,explained,power_c,power_b,he',sub_self]

theorem Hard.power (he : E.Hard) (d : ℕ) : (E.power d).Hard := by
  have he' := sub_eq_zero.mp he
  rw [Hard,hidden,power_c,power_b,he',sub_self]

theorem flip_explained (h : E.Calibrated) :
    E.explained = flip E.c 2 0 - flip E.c 0 2 := by
  have he := ((E.flip_mean 2 0).sub (E.flip_mean 0 2)).add ((orthogonal h 0).scale 2)
  have he' : Mean E.law (fun p => mixed 2 0 p - x p^2) (flip E.c 2 0 - flip E.c 0 2) := by
    refine he.congr ?_ (by ring)
    intro p
    unfold powerGap mixed
    ring
  exact ((E.c_mean 2 0).sub (E.b_mean 2)).eq.symm.trans he'.eq

theorem flip_hidden (h : E.Calibrated) :
    E.hidden = flip E.c 1 0 - flip E.c 2 0 := by
  have he := (E.flip_mean 1 0).sub (E.flip_mean 2 0)
  have he' : Mean E.law (fun p => X p*(1-X p)) (flip E.c 1 0 - flip E.c 2 0) := by
    refine he.congr ?_
    intro p
    unfold powerGap
    ring
  exact (E.hidden_mean h).eq.symm.trans he'.eq

theorem sign_flip (r : ℝ≥0) (n l : ℕ) :
    flip (E.sign r).c n l = exp (r*(flip E.c n l-1)) :=
  ((E.sign r).flip_mean n l).eq.symm.trans (E.sign_mixed r n l).eq

theorem Blind.sign (he : E.Blind) (h : E.Calibrated) (r : ℝ≥0) : (E.sign r).Blind := by
  rw [Blind,flip_explained (h.sign r),sign_flip,sign_flip,E.blind_flip h he 2 0]
  simp

theorem Hard.sign (he : E.Hard) (h : E.Calibrated) (r : ℝ≥0) : (E.sign r).Hard := by
  rw [Hard,flip_hidden (h.sign r),sign_flip,sign_flip,E.hard_flip h he 1 0]
  ring

theorem Blind.site (he : E.Blind) (h : E.Calibrated) (r : ℝ≥0) : (E.site r).Blind :=
  ((he.power 1).sign (h.power 1) r).power 1

theorem Hard.site (he : E.Hard) (h : E.Calibrated) (r : ℝ≥0) : (E.site r).Hard :=
  ((he.power 1).sign (h.power 1) r).power 1

theorem Blind.equality (he : E.Blind) (h : E.Calibrated) (rate : ℝ≥0) (r : ℝ) :
    E.value rate r = 0 := by
  rw [value,blind_gain _ (h.site rate) (he.site h rate),
    blind_gain E.clause (h.power 2) (he.power 2)]
  ring

theorem Hard.equality (he : E.Hard) (h : E.Calibrated)
    {P : Process} {r : ℝ} (hb : Balanced P r) (hp : E.prior = P.data.ν) :
    E.value P.rate r = 0 := by
  rw [cancellation hb hp,difference,hard_loss _ (h.site P.rate) (he.site h P.rate),
    hard_loss E.clause (h.power 2) (he.power 2)]
  ring

theorem equality {P : Process} {r : ℝ} (hb : Balanced P r) (hp : E.prior = P.data.ν)
    (h : E.Calibrated) (he : E.Blind ∨ E.Hard) : E.value P.rate r = 0 := by
  rcases he with he|he
  · exact he.equality h _ _
  · exact he.equality h hb hp

end ThreeSat.Info.Experiment
