module
public import ThreeSat.Roll.Shift
import all ThreeSat.Roll.Shift
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Roll

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


variable {A B : Chart} {r s : ℕ}

theorem forward_cap (ha : Valid true A) (hb : Valid false B)
    (hr : r ≤ A.size) (hs : s ≤ B.size) (f : Input) :
    Cap r s (fun k l => U A B (data f) k l - image A B s f k l) (3/10^9) := by
  refine ⟨by norm_num, (Euclid.mono (y:=fun _ _ => (33/(S:ℝ))^2) ?_).trans ?_⟩
  · intro k hk l hl
    rw [← sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (forward_error hb (hk.trans_le hr) hl hs f) 2
  have hx : (r:ℝ) ≤ 12000 := by exact_mod_cast hr.trans (size_bound ha.shape)
  have hy : (s:ℝ) ≤ 12000 := by exact_mod_cast hs.trans (size_bound hb.shape)
  simp only [Euclid.total,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num))
    (sq_nonneg _)).trans (by norm_num [S])

def Ed : ℝ := 11/10^7

def residue (A B : Chart) (E H : Experiment) (ρ : ℝ≥0)
    (z u : Mat) (k l : ℕ) :=
  root A B k l * (rowLevel A B E ρ k l - rowLevel A B H ρ k l) -
    z k l - 2*(ρ:ℝ)*U A B u k l

variable {E : Experiment} {P : Prior.PriorTable} {J : Process}

theorem roll_cap [J.data.Bounds] (ha : Valid true A) (hb : Valid false B)
    (hr : r ≤ A.size) (hs : s ≤ B.size) (w : Limit.Data E J P) (hρ : 2*(J.rate:ℝ) ≤ 13)
    {G : Limit.Grid} {pol : Bool} (ht : shiftTest left right (shiftArr left right P G pol) = true) :
    Cap r s (residue A B E (anchor E pol) J.rate
      (image A B s (first (shiftArr left right P G pol))) (zw (C E) (Limit.center G))) Ed := by
  let f := first (shiftArr left right P G pol)
  have h₀ := (displacement ha hb w.cal (anchor_cal w.cal pol) w.prior
    ((anchor_prior E pol).trans w.prior) hρ).limit hr hs
  have h₁ := (U_bound ha hb (shift_cap w ht)).limit hr hs
  have h₂ := forward_cap ha hb hr hs f
  refine (((h₀.add h₁).add h₂).mono (by norm_num [Ed])).dominate ?_
  have hw : zw (C E) (C (anchor E pol)) = fun i j =>
      zw (C E) (Limit.center G) i j + zw (Limit.center G) (C (anchor E pol)) i j := by
    funext i j; unfold zw; ring
  intro k hk l hl
  change _ ≤ |defect A B E (anchor E pol) J.rate (C (anchor E pol)) k l +
    U A B (fun i j => task E J.rate G pol i j-data f i j) k l +
    (U A B (data f) k l - image A B s f k l)|
  rw [defect,hw,U_add,U_sub]
  unfold task
  rw [U_scale]
  change |residue A B E (anchor E pol) J.rate (image A B s f) _ k l| ≤ _
  exact le_of_eq (congrArg (fun x : ℝ => |x|) (by unfold residue; ring))

end ThreeSat.Roll
