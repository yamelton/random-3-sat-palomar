module
public import TrackReference.Norm
import all TrackReference.Norm
@[expose] public section


namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.FixedLog ThreeSat.Quadrature
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

theorem msgS : OnMsg (2^65) singlesA := checked_msg (by decide +kernel)
theorem msgQ : OnMsg (2^130) outRule := checked_msg (by decide +kernel)

theorem massA : mass singlesA = 36893488147419103232 := by decide +kernel
theorem massQ : mass outRule = 738110396089682612177306082201126050768863274165489788379443037013798771533495165044356425656336 := by
  decide +kernel

-- Rewrite the symbolic rule first so conversion never evaluates the
-- full Cartesian product while matching the closed numerical equalities.
private theorem norm_from_totals {Q R : Rule} {a b : ℤ} {u v w : ℕ}
    (mq : OnMsg (2^130) Q) (mr : OnMsg (2^65) R)
    (ha : mass Q = a) (hb : mass R = b)
    (hu : pairNat 260 Q Q = u) (hv : pairNat 195 Q R = v) (hw : pairNat 130 R R = w)
    (test : decide (10^27 * ((u:ℤ)*b^2-2*(v:ℤ)*a*b+(w:ℤ)*a^2) ≤
      2*FixedLog.prec*a^2*b^2) = true) : normCheck Q R = true := by
  unfold normCheck
  rw [pairNat_eq mq mq (by decide : 260 < 512) (by decide),
      pairNat_eq mq mr (by decide : 195 < 512) (by decide),
      pairNat_eq mr mr (by decide : 130 < 512) (by decide),
      hu,hv,hw,ha,hb]
  exact test

theorem passed110 : decide (normCheck outRule (singles atoms) = true) = true :=
  decide_eq_true (norm_from_totals msgQ msgS massQ massA checkedU checkedV checkedW (by decide +kernel))

#print axioms TrackReference.passed110
end TrackReference
