module
public import TrackQuadrature.Stair
import all TrackQuadrature.Stair
@[expose] public section


/-! Record both signed integer endpoints of a staircase score before testing
the threshold. All quantities use the denominator from SatBall. -/
namespace TrackWindowScore
open ThreeSat Packet Enclosure Cascade TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def endpoints (v : Box) : ℤ × ℤ := (v.lo,v.hi)

def trialBounds (b : Band) (vp vn a2 b2 e2 : ℕ) (rows : List Answer) : ℤ × ℤ :=
  endpoints (finish b ⟨(vp:ℤ)-vn,a2,b2,e2⟩ (rows.foldl Answer.add Answer.zero).val)

def upperTest (bounds : ℤ × ℤ) := decide (bounds.2*10^9 ≤ -54*D)

theorem score_bounds (b : Band) {G : Limit.Grid} {z : Slope.Result}
    {x v g u : Mat} (hg : GridOK G x v g) (hy : DualOK z.dual u)
    {vp vn a2 b2 e2 : ℕ} (ht : TotalsOK z.sum vp vn a2 b2 e2)
    {rs : List Answer} (h : Table b x v g u rs) {out : ℤ × ℤ}
    (bounds : trialBounds b vp vn a2 b2 e2 rs = out) :
    endpoints (Value.score left right ThreeSat.Window.Seed.initial G b z) = out := by
  unfold TotalsOK at ht
  rw [Value.score,summary b hg hy h,ht,←finish_eq]
  exact bounds

theorem upper_of_bounds {v : Box} {p : ℤ × ℤ} (h : endpoints v = p)
    (hu : upperTest p=true) : decide (v.hi*10^9 ≤ -54*D)=true := by
  rw [← h] at hu
  exact hu

namespace Compiler.Stair
open Lean TrackQuadrature.Kernel

def signedIntExpr : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (nat n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (nat n)

def boundsCheck (id : String) (source target : Name) (value : Box) : CoreM Unit := do
  let tags := [`vp,`vn,`a2,`b2,`e2].map (fun n => mkConst (source ++ n))
  let band := mkConst (Name.str `ThreeSat.Window ("band"++id))
  let lhs := mkAppN (mkConst ``trialBounds)
    (#[band] ++ tags.toArray ++ #[mkConst (target ++ `rows)])
  let ty := mkConst ``Int
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) ty ty
  let rhs := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) ty ty (signedIntExpr value.lo) (signedIntExpr value.hi)
  let key := target ++ `interval
  lit key pair lhs rhs
  yes (target ++ `passed) (mkApp (mkConst ``upperTest) (mkConst key))

def verifyBounds (id : String) (b : Cascade.Band) (source target : Name) : CoreM Unit := do
  let r ← load id b source (←words source)
  let rows ← table target r
  let value := finish b (←totals source) (rows.foldl Answer.add Answer.zero).val
  report source value
  boundsCheck id source target value
end Compiler.Stair

#print axioms TrackWindowScore.score_bounds
#print axioms TrackWindowScore.upper_of_bounds
end TrackWindowScore
