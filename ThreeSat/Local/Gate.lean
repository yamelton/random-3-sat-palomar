module
public import ThreeSat.Local.Unit
import all ThreeSat.Local.Unit
@[expose] public section


/-! The two alternating support tests, with input probabilities
indexed either by edge tags or by interior histories and states. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network


def Blind (w : Decision) := ∀ z, w (mask z).1 = w z.1

def init (w : Decision) (z : Point) : ℝ :=
  if falseAt w z then 1 else if w z.1 = none then 1 else 0

def testAny (z : Point) (f : ℕ → ℝ) :=
  1 - ∏ i ∈ (focus z).otherSign, (1-f i)

def gate (w : Decision) (b : Bool) (z : Point) (f : ℕ → ℝ) :=
  if b then
    if falseAt w z then 1 else if w z.1 = none then testAny z f else 0
  else ∏ i ∈ (focus z).rest, f i

def run (w : Decision) (b : Bool) (p : Response) (z : Point) :=
  gate w b z fun j => p (z.1.1.2 j) (z.1.2 j)

def report (w : Decision) (z : Point) (r : ℝ) :=
  if w z.1 = none then r else 0

def rule (w : Decision) (b : Bool) (z : Point) (f : ℕ → ℝ) :=
  report w z (gate w b z f)

theorem init_valid (w : Decision) (z : Point) : Valid (init w z) := by
  unfold init
  split_ifs <;> first | exact one_ok | exact zero_ok

theorem gate_valid {f : ℕ → ℝ} (w : Decision) (b : Bool) (z : Point)
    (h : ∀ i ∈ (focus z).rest, Valid (f i)) : Valid (gate w b z f) := by
  have ha : Valid (testAny z f) := complement (ok_prod
    (fun _ hi => complement (h _ ((focus z).other_subset hi))))
  unfold gate
  split_ifs <;> first | exact one_ok | exact zero_ok | exact ha | exact ok_prod h

theorem gate_diff (w : Decision) (b : Bool) (z : Point) {f g : ℕ → ℝ}
    (hf : ∀ i ∈ (focus z).rest, Valid (f i)) (hg : ∀ i ∈ (focus z).rest, Valid (g i)) :
    |gate w b z f - gate w b z g| ≤ ∑ j ∈ (focus z).rest, |f j-g j| := by
  have h : |testAny z f - testAny z g| ≤ ∑ j ∈ (focus z).rest, |f j-g j| := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (focus z).other_subset
      (fun _ _ _ => abs_nonneg _))
    let hi := (focus z).other_subset
    have hu := prod_error (s := (focus z).otherSign) (f := fun i => 1-f i)
      (g := fun i => 1-g i) (fun i hj => complement (hf _ (hi hj)))
      (fun i hj => complement (hg _ (hi hj)))
    rw [testAny,testAny,sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hu
  have he : |(0:ℝ)| ≤ ∑ j ∈ (focus z).rest, |f j-g j| :=
    abs_zero.le.trans (sum_nonneg fun _ _ => abs_nonneg _)
  unfold gate
  split_ifs <;> first | exact prod_error hf hg | exact h | rw [sub_self]; exact he

theorem gate_mask {w : Decision} (h : Blind w) (b : Bool) (p : Response) (z : Point) :
    run w b p (mask z) = run w b p z := by
  have he : falseAt w (mask z) = falseAt w z := by rw [falseAt,falseAt,h]; rfl
  have hm (i) (hi : i ∈ (focus z).rest) : (mask z).1.1.2 i = z.1.1.2 i :=
    Function.update_of_ne (show i ≠ z.2 from Focus.other hi) _ _
  rw [run,run,gate,gate,he,h]
  split_ifs
  all_goals first
    | rfl
    | exact prod_congr rfl fun i hi => by rw [hm i hi]; rfl
    | exact congrArg ((1:ℝ) - ·) (prod_congr rfl fun i hi => by
        dsimp only
        rw [hm i ((focus z).other_subset hi)]; rfl)

theorem report_mask {w : Decision} (h : Blind w) (z : Point) (r : ℝ) :
    report w (mask z) r = report w z r := by rw [report,report,h]

theorem init_mask {w : Decision} (h : Blind w) (z : Point) : init w (mask z) = init w z := by
  unfold init falseAt
  rw [h]; rfl

theorem report_diff (w : Decision) (z : Point) (r s : ℝ) :
    |report w z r - report w z s| ≤ |r-s| := by
  unfold report
  split
  · exact le_rfl
  · simp

end ThreeSat.Network
