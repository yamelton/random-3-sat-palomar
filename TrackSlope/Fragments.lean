module
public import TrackPower.PointData
import all TrackPower.PointData
@[expose] public section


/-! Compact partial proposals for independently checked rear intervals.
Each front row contributes one extra numeral. The price digits already
occur in the final row, and each guard must vanish. The kernel checks
these values with the other eight fields when using the proposal. -/
namespace TrackSlope.Fragments
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackPower.Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

def width : ℕ := 300
def bits : ℕ := 26032

def pack (v : Bag) : ℕ :=
  v.atot + (v.vp <<< 80) + (v.vn <<< 720) + (v.a2 <<< 1360) +
  (v.b2 <<< 1520) + (v.e2 <<< 2224) + (v.re <<< 2736) + (v.im <<< 14384)

def unpack (q z : ℕ) : Bag :=
  ⟨q,z &&& (2^80 - 1),0,(z >>> 80) &&& (2^640 - 1),(z >>> 720) &&& (2^640 - 1),
   (z >>> 1360) &&& (2^160 - 1),(z >>> 1520) &&& (2^704 - 1),
   (z >>> 2224) &&& (2^512 - 1),(z >>> 2736) &&& ((1 <<< 11648)-1),
   (z >>> 14384) &&& ((1 <<< 11648)-1)⟩

def take (q z i start n : ℕ) : Bag :=
  unpack ((q >>> (32*start)) &&& ((1 <<< (32*n))-1)) (z >>> (bits*i))

structure Proposal where
  value : Bag
  pieces : ℕ
  size : ℕ

partial def propose (c : Gen.Cache) (m : Mode) (start n : ℕ) : CoreM Proposal := do
  if n ≤ width then
    let v := Gen.pairCandidate c m start n
    let z := pack v
    unless z >>> bits == 0 && Gen.eqBag (unpack v.q z) v do
      throwError "Aggregate field overflow at {start} over {n} rear beams."
    return ⟨v,z,1⟩
  let d := (n/40)*20
  let a ← propose c m start d
  let b ← propose c m (start+d) (n-d)
  return ⟨Bag.join d a.value b.value,a.pieces + (b.pieces <<< (bits*a.size)),a.size+b.size⟩

def piece (name : Name) (k : ℕ) := Name.num (name ++ `pieces) k

def declarePieces (name : Name) (k z : ℕ) : CoreM Unit :=
  declare (piece name k) (mkConst ``Nat) (mkRawNatLit z)

def points (id : String) (b : Band) (count : ℕ := 0) : CoreM Unit := do
  let start ← IO.monoMsNow
  let name := Gen.nameFor id
  let n := if count == 0 then b.r else count
  let c ← Gen.prepare b.s
  let d ← Gen.fromBand id n
  let ty := mkConst ``Bag
  for k in [0:n] do
    let (_,u) ← Gen.rowArgs d b k
    let v ← propose c u 0 b.s
    Gen.declarePoint name k v.value
    declarePieces name k v.pieces
    if k%100 == 0 || k+1 == n then
      IO.println s!"{name}: {k+1}/{n} proposals with {v.size} fragments in {(← IO.monoMsNow)-start}ms."
      (← IO.getStdout).flush
  let v := name ++ `bags
  declare v (TrackBatch.Index.Build.natTo ty) (Gen.branch ty (mkConst ∘ Gen.bagAt name) 0 n)
  declare (name ++ `prices) (mkConst ``Words) (Gen.priceExpr (mkConst v))


/-- Keep the original fragment boundaries. Cuts must land on a boundary, so
the existing row proofs can check the same intervals with the same programs. -/
partial def prefixProposal (c : Gen.Cache) (m : Mode) (start n keep : ℕ) :
    CoreM Proposal := do
  if keep == 0 then return ⟨Bag.empty,0,0⟩
  if keep == n then return ← propose c m start n
  if n ≤ width || keep > n then throwError "Unaligned cut {keep} in {start}+{n}"
  let d := (n/40)*20
  if keep ≤ d then return ← prefixProposal c m start d keep
  let a ← propose c m start d
  let b ← prefixProposal c m (start+d) (n-d) (keep-d)
  return ⟨Bag.join d a.value b.value,a.pieces + (b.pieces <<< (bits*a.size)),a.size+b.size⟩

/-- Only quote prices in the active part of the staircase. A packed natural
has zero digits past its end. Bounds, the maximum, and both matrix tests
are proved again for these prices. -/
def stairPoints (id : String) (b : Band) (cut : ℕ → ℕ) : CoreM Unit := do
  let start ← IO.monoMsNow
  let name := Gen.nameFor id
  let widths := (Array.range b.r).map cut
  let cap := widths.foldl max 0
  unless 0 < cap && cap ≤ b.s do throwError "Invalid price width {cap}"
  let c ← Gen.prepare cap
  let d ← Gen.fromBand id b.r
  for k in [:b.r] do
    let n := widths[k]!
    let v ← if n == 0 then pure (Proposal.mk Bag.empty 0 0) else do
      let (_,u) ← Gen.rowArgs d b k
      prefixProposal c u 0 b.s n
    unless v.value.q >>> (32*n) == 0 do throwError "Price overflow in row {k}"
    Gen.declarePoint name k v.value
    declarePieces name k v.pieces
  let ty := mkConst ``Nat
  let prices := name ++ `prices
  declare (name ++ `priceWidth) ty (mkRawNatLit cap)
  declare prices (mkConst ``Words) (Gen.branch ty (fun k => mkConst (.num prices k)) 0 b.r)
  IO.println s!"{name}: {widths.foldl (· + ·) 0} cells, width {cap}, {(← IO.monoMsNow)-start}ms."

end TrackSlope.Fragments
