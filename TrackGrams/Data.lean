module
public import TrackGrams.Loop
import all TrackGrams.Loop
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.Global.PackedMap SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def rankAt (h : ℕ) :=
  min h 24 + min ((h-24)/2) 12 + min ((h-48)/4) 12 + min ((h-96)/8) 12 + ((h-192)/16)

def stepTest (h : ℕ) : Bool :=
  let v := segments[h]!
  if v.l=v.u then
    decide (v.l=rankAt h ∧ v.l<64 ∧ orders[v.l]! = (h+1) ∧ rankAt (h+1)=rankAt h+1)
  else
    decide (rankAt (h+1)=rankAt h ∧ 0 < v.length ∧ v.length ≤ 16 ∧
      v.fromLeft ≤ v.length ∧ v.fromRight ≤ v.length ∧ v.curvature.lo ≤ v.curvature.hi ∧
      -unit ≤ v.curvature.lo ∧ v.curvature.hi ≤ unit)

def testSegments : Bool := decide (orders.size=64 ∧ segments.size=256) &&
  (List.range 256).all stepTest &&
  (List.range 64).all (fun i => decide (orders[i]! ≤ 256))

def decayRoot := expNeg (neg (overNat pi 16))

def scalarOrbit : Bool := orbitConstants && ok pi && decide (unit ≤ pi.lo) &&
  ok aliasFactor && decide (0 ≤ aliasFactor.lo) &&
  ok decayRoot && decide (0 ≤ decayRoot.lo ∧ decayRoot.hi ≤ unit * 7 / 8)

structure Data : Prop where
  seg : testSegments = true
  core : scalarOrbit = true

theorem Data.orders_size (D : Data) : orders.size = 64 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp D.seg).1).1).1

theorem Data.seg_size (D : Data) : segments.size = 256 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp D.seg).1).1).2

theorem Data.order_max (D : Data) {r : ℕ} (h : r < 64) : orders[r]! ≤ 256 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp D.seg).2 r (List.mem_range.mpr h))

theorem Data.step_test (D : Data) {h : ℕ} (hh : h < 256) : stepTest h = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp D.seg).1).2 h (List.mem_range.mpr hh)

theorem Data.hits (D : Data) {h : ℕ} (hh : h < 256)
    (e : segments[h]!.l = segments[h]!.u) :
    segments[h]!.l=rankAt h ∧ segments[h]!.l<64 ∧ orders[segments[h]!.l]! = h+1 ∧
    rankAt (h+1)=rankAt h+1 := by
  have H := D.step_test hh
  simpa only [stepTest,if_pos e,decide_eq_true_eq] using H

theorem Data.misses (D : Data) {h : ℕ} (hh : h < 256)
    (e : segments[h]!.l ≠ segments[h]!.u) :
    let v := segments[h]!
    rankAt (h+1)=rankAt h ∧ 0 < v.length ∧ v.length ≤ 16 ∧
      v.fromLeft ≤ v.length ∧ v.fromRight ≤ v.length ∧ v.curvature.lo ≤ v.curvature.hi ∧
      -unit ≤ v.curvature.lo ∧ v.curvature.hi ≤ unit := by
  have H := D.step_test hh
  simpa only [stepTest,if_neg e,decide_eq_true_eq] using H

theorem Data.unpack (D : Data) :
    (((((orbitConstants = true ∧ ok pi = true) ∧ unit ≤ pi.lo) ∧ ok aliasFactor = true) ∧
      0 ≤ aliasFactor.lo) ∧ ok decayRoot = true) ∧
      (0 ≤ decayRoot.lo ∧ decayRoot.hi ≤ unit * 7 / 8) := by
  simpa only [scalarOrbit,Bool.and_eq_true,decide_eq_true_eq] using D.core

end TrackGrams
