module
public import ThreeSat.Info.Compound
import all ThreeSat.Info.Compound
public import ThreeSat.Info.Binomial
import all ThreeSat.Info.Binomial
@[expose] public section


/-! A Poisson list of independent marked warnings on one side of a variable. -/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
open scoped NNReal
noncomputable section

namespace ThreeSat.Info

def atLeastOne : Output Point Point := fun _ p =>
  let A := signOutput _ (fun i => (p i).1)
  (⟨1-A.val,sub_nonneg.mpr A.2.2,sub_lt_self _ A.2.1⟩,
    ⟨1-∏ i, (1-X (p i)),
      sub_nonneg.mpr (Finset.prod_le_one₀
        (fun i _ => sub_nonneg.mpr (Xr _).2) (fun i _ => sub_le_self _ (Xr _).1)),
      sub_le_self _ (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (Xr _).2))⟩)

def lack (t : Factor) : Msg := ⟨1-t.val,sub_nonneg.mpr t.2.2,sub_lt_self _ t.2.1⟩

@[fun_prop] theorem lack_meas : Measurable lack := by
  unfold lack
  apply Measurable.subtype_mk
  fun_prop

@[fun_prop] theorem atLeastOne_meas (n : ℕ) : Measurable (atLeastOne n) := by
  unfold atLeastOne
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    fun_prop
  · apply Measurable.subtype_mk
    fun_prop

theorem batch_x (n : ℕ) (v : Fin n → Point) :
    1-x (atLeastOne n v) = ∏ i, (1-x (v i)) := sub_sub_cancel _ _
theorem batch_X (n : ℕ) (v : Fin n → Point) :
    1-X (atLeastOne n v) = ∏ i, (1-X (v i)) := sub_sub_cancel _ _

theorem batch_mixed (k l n : ℕ) (v : Fin n → Point) :
    powerGap k l (atLeastOne n v) = ∏ i, powerGap k l (v i) := by
  simp only [powerGap,batch_x,batch_X,Finset.prod_mul_distrib,Finset.prod_pow]

theorem batch_inv (n : ℕ) (v : Fin n → Point) :
    xGap (atLeastOne n v) = ∏ i, xGap (v i) := by
  simp only [xGap,batch_x,Finset.prod_inv_distrib]

def poissonFlip (r : ℝ) (z : Array2) (k l : ℕ) := exp (r*(flip z k l - 1))

namespace Experiment
variable (E : Experiment) (r : ℝ≥0)

def sign : Experiment where
  law := mix r E.law atLeastOne
  prob := mix_prob r E.law atLeastOne_meas
  finite := (compound_mean (Mean.of_int E.finite) r atLeastOne_meas xGap_meas
    (fun p => (xg p).le) batch_inv).integrable

theorem sign_prior : (E.sign r).prior = (mix r E.prior signOutput).map lack := by
  change (mix r E.law atLeastOne).map Prod.fst = _
  rw [mix_map _ _ atLeastOne_meas measurable_fst,mix_map _ _ sign_meas lack_meas]
  unfold prior
  rw [mix_input_map _ _ measurable_fst (fun n => lack_meas.comp (sign_meas n))]
  rfl

theorem sign_mixed (k l : ℕ) :
    Mean (E.sign r).law (powerGap k l) (poissonFlip r E.c k l) :=
  compound_mean (E.flip_mean k l) r atLeastOne_meas (powerGap_meas k l)
    (powerGap_nonneg k l) (batch_mixed k l)

theorem sign_c (n l : ℕ) : (E.sign r).c n l = flip (poissonFlip r E.c) n l :=
  ((mean_flip (E.sign_mixed r) n l).congr
    (g := mixed n l) (fun p => flip_flip_pow n l (X p) (x p))).eq

end Experiment
end ThreeSat.Info
