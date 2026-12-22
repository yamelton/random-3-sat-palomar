module
public import TrackSlope.CatalogData
import all TrackSlope.CatalogData
public meta import TrackSlope.CatalogData
public import TrackSlope.Tables
import all TrackSlope.Tables
public meta import TrackSlope.Tables
public import TrackSlope.FastExp
import all TrackSlope.FastExp
public meta import TrackSlope.FastExp
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

namespace TrackSlope
open ThreeSat Lean

run_cmd Lean.Elab.Command.liftCoreM do
  let r := mkConst ``catalogRow
  TrackTint.Build.matrix `TrackSlope.fixed_ok (mkApp (mkConst ``checkFixed) r) 81 729 32
  TrackTint.Build.matrix `TrackSlope.positive_ok (mkApp2 (mkConst ``posCheck)
    (mkConst ``fastPositive) r) 81 729 8

theorem fixed_eq (j k : ℕ) (hj : j < 81) (hk : k < 729) :
    Radar.get (Radar.get (Slope.catalog levels) j) k = (fixed j k).val ∧
      (fixed j k).u ≤ anchor :=
  packed_eq fixed_ok (values_eq fastPositive.correct positive_ok) j k hj hk

theorem atFixed_eq (pol : Bool) (p q : Weights.Key) (hj : Tint.rank pol p q < 81)
    (hk : Tint.drift pol p q < 729) :
    Slope.atFixed (Slope.catalog levels) pol p q =
      (fixed (Tint.rank pol p q) (Tint.drift pol p q)).val :=
  (fixed_eq _ _ hj hk).1

#print axioms fixed_eq
end TrackSlope
