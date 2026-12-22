module
public import ThreeSat.Alarm.Marked
import all ThreeSat.Alarm.Marked
@[expose] public section


/-! The second coordinate of a summary is the chance that all
alarms on one side stay quiet. Its first power suffices. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {L : Branch T} {k : ℕ}


def gap (j : ℕ) (z : Info.Point) := (1-Info.x z)^j
def quiet (b : Bool) (j : ℕ) (x y : ℝ) :=
  x^j * if b then x*y else 1
def factor (b : Bool) (j : ℕ) (z : Info.Point) :=
  quiet b j (1-Info.x z) (1-Info.X z)
def side (b : Bool) (j : ℕ) (z : Summary) := quiet b j z.1 z.2

@[fun_prop] theorem gap_meas (j : ℕ) : Measurable (gap j) := by unfold gap; fun_prop
@[fun_prop] theorem factor_meas (b : Bool) (j : ℕ) : Measurable (factor b j) := by
  unfold factor quiet; cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop
@[fun_prop] theorem side_meas (b : Bool) (j : ℕ) : Measurable (side b j) := by
  unfold side quiet; cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop

theorem quiet_ok (b : Bool) (j : ℕ) {x y : ℝ} (hx : Valid x) (hy : Valid y) :
    Valid (quiet b j x y) :=
  ok_mul (ok_pow hx j) (by split; exact ok_mul hx hy; exact one_ok)
theorem gap_ok (j : ℕ) (z : Info.Point) : Valid (gap j z) :=
  ok_pow (complement (rate_valid _)) _
theorem factor_ok (b : Bool) (j : ℕ) (z : Info.Point) : Valid (factor b j z) :=
  quiet_ok b j (complement (rate_valid _)) (complement (Info.Xr _))

theorem quiet_prod {ι : Type} (s : Finset ι) (b : Bool) (j : ℕ) (x y : ι → ℝ) :
    quiet b j (∏ i ∈ s, x i) (∏ i ∈ s, y i) =
    ∏ i ∈ s, quiet b j (x i) (y i) := by
  cases b <;> simp [quiet,prod_mul_distrib,prod_pow]

theorem tracks_gap (h : Family S r B τ) (hs : Standard S T) (L : Branch T) (k j : ℕ) :
    Tracks (fun n => finite (S n) n k) (limiting L) (gap j) :=
  (Tracks.row (plain h hs L k) j).congr fun z => Upper.row_pow j (Info.x z)

theorem tracks_factor (h : Family S r B τ) (hs : Standard S T) (L : Branch T)
    (b : Bool) (hc : b = true → Follows S k L) (j : ℕ) :
    Tracks (fun n => finite (S n) n k) (limiting L) (factor b j) := by
  cases b
  · exact (tracks_gap h hs L k j).congr (by simp [gap,factor,quiet])
  · refine ((tracks_gap h hs L k (j+1)).sub
      (Tracks.row (mark_limit h hs (hc rfl)) j)).congr (fun z => ?_)
    change _ - Upper.row j (fun i => Info.x z^i * (1-Info.x z) * Info.X z) = _
    rw [Upper.row_mul',Upper.row_mul',Upper.row_pow]
    simp only [gap,factor,quiet,if_true,pow_succ]
    ring

def sideMoment (L : Branch T) (b : Bool) (j : ℕ) := ∫ z, factor b j z ∂limiting L
def gapMoment (L : Branch T) (j : ℕ) := ∫ z, gap j z ∂limiting L

theorem side_mean (L : Branch T) (b : Bool) (j : ℕ) :
    Mean L.batch (side b j) (exp ((T.rate:ℝ)*(sideMoment L b j-1))) := by
  have hh : Mean L.pairLaw (fun z => factor b j (branchPoint z)) (sideMoment L b j) :=
    mean_pull bp_meas (show L.pairLaw.map branchPoint = limiting L from rfl)
      (Mean.of_int (bounded' (factor_meas b j) (factor_ok b j)))
  refine Info.compound_mean hh T.rate marks.pack_meas (side_meas b j)
    (fun z => (quiet_ok b j ⟨z.1.2.1.le,z.1.2.2⟩ z.2.2).1) ?_
  exact fun n x => quiet_prod univ b j (fun i => (marks.gap (x i)).val)
    (fun i => 1-marks.hit (x i))

theorem first_mean (L : Branch T) (j : ℕ) :
    Mean T.data.μ (fun a => a.val^j) (exp ((T.rate:ℝ)*(gapMoment L j-1))) := by
  have he : gapMoment L j = ∫ z, (1-z.val)^j ∂(T.data.ν.prod T.data.ν).map strength := by
    rw [gapMoment,limiting,integral_map bp_meas.aemeasurable (gap_meas j).aestronglyMeasurable,
      ← L.pair_map,integral_map pair_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    rfl
  rw [he]; exact sign_power _ _

end ThreeSat.Alarm
