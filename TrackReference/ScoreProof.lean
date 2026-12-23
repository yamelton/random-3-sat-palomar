module
public import TrackReference.Score
import all TrackReference.Score
public import TrackReference.NormProof
import all TrackReference.NormProof
@[expose] public section


namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.FixedLog ThreeSat.Quadrature
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem msgPairs : OnMsg (2^130) pairsA := by
  rw [show (2:ℤ)^130 = 2^65 * 2^65 by decide]
  exact on_cross msgS msgS

theorem msgFine : OnMsg (2^154) dualFine := by
  rw [siteSame]
  exact checked_msg (by decide +kernel)
theorem massFine : mass fine = 859133514705183999895081419769676289376208308260 := by
  decide +kernel

theorem massThree : total (three atoms) (fun _ => 1) = 36893488147419103232^3 := by
  rw [total_one,three,two,mass_cross,mass_cross]
  change mass singlesA * mass singlesA * mass singlesA = _
  rw [massA]
  decide

private theorem score_from_totals {Q R : Rule} {v c a b : ℤ}
    (hs : FixedLog.site Q = v) (hc : FixedLog.clause R = c)
    (ma : mass Q = a) (mb : FixedLog.total R (fun _ => 1) = b)
    (ok : decide (10^23 * |10^20 * b * v - 2*426678429402444381061*a^2*c| ≤
      22 * 10^20 * a^2 * b * FixedLog.prec) = true) : scorePass Q R = true := by
  unfold scorePass
  rw [hs,hc,ma,mb]
  exact ok

theorem passed114 : decide (scorePass fine (three atoms) = true) = true := by
  apply decide_eq_true
  have hs : FixedLog.site fine = (pairNat 308 dualFine dualFine : ℤ) := by
    rw [site_pair]
    exact pairNat_eq msgFine msgFine (by decide) (by decide)
  have hc : FixedLog.clause (three atoms) = (pairNat 195 pairsA singlesA : ℤ) :=
    pairNat_eq msgPairs msgS (by decide) (by decide)
  exact score_from_totals (hs.trans (congrArg Nat.cast checkedSite))
    (hc.trans (congrArg Nat.cast checkedClause)) massFine massThree (by decide +kernel)

#print axioms TrackReference.passed114
end TrackReference
