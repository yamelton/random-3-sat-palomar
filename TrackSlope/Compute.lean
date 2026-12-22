module
public import TrackSlope.Fast
import all TrackSlope.Fast
public import TrackSlope.GridCert
import all TrackSlope.GridCert
public import TrackSlope.GammaCert
import all TrackSlope.GammaCert
public import TrackSlope.CatalogCert
import all TrackSlope.CatalogCert
@[expose] public section


/-! Exact cell result for the original beam pair and projected scalar.
`Cell.Correct` identifies the price, transpose coefficient and all four
entries of the addend used for the row totals. -/
namespace TrackSlope
open ThreeSat ThreeSat.Radar
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem tables : Tables exp gamma := ⟨exp_eq,curve_eq⟩

theorem compute_eq (x : Fixed) (y : Roof) (v zp zn : ℕ) (cut pol : Bool)
    (zone gas : ℤ) (p q : Beam) (z : ℤ)
    (hx : Slope.atFixed (Slope.catalog levels) pol p.key q.key = x.val)
    (hy : Slope.atRoof (Slope.ceils levels gas) p.key q.key = y.val)
    (hw : p.wt*q.wt = (v:ℤ)) (hz : z = (zp:ℤ)-zn) (hc : Slope.steer zone p = cut)
    (hv : 0 < v) (hu : x.u ≤ anchor) :
    (compute x y v zp zn cut).Correct
      (Slope.compute table (Slope.catalog levels) (Slope.ceils levels gas) pol zone p q z) := by
  rw [compute.correct]
  simp only [Slope.compute,hx,hy,hw,hz,hc]
  exact evaluate_eq tables x y hu v zp zn hv cut

theorem beam_eq (v zp zn : ℕ) (cut pol : Bool) (zone gas : ℤ) (p q : Beam) (z : ℤ)
    (hj : Tint.rank pol p.key q.key < 81) (hk : Tint.drift pol p.key q.key < 729)
    (hq : q.key.1 < 41) (hw : p.wt*q.wt = (v:ℤ)) (hz : z = (zp:ℤ)-zn)
    (hc : Slope.steer zone p = cut) (hv : 0 < v) :
    (compute (fixed (Tint.rank pol p.key q.key) (Tint.drift pol p.key q.key))
      (roof gas (decide (p.key.1=0)) q.key.1) v zp zn cut).Correct
      (Slope.compute table (Slope.catalog levels) (Slope.ceils levels gas) pol zone p q z) :=
  compute_eq _ _ _ _ _ _ _ _ _ _ _ _ (atFixed_eq _ _ _ hj hk) (atRoof_eq _ _ _ hq)
    hw hz hc hv (fixed_eq _ _ hj hk).2

theorem Cell.Correct.addend_eq {x : Cell} {z : Slope.Cell} (h : x.Correct z) :
    Slope.addend z = ⟨(x.vp:ℤ)-x.vn,x.a2,x.b2,x.e2⟩ := by
  simp only [Slope.addend,h.v,h.a2,h.b2,h.e2]

#print axioms compute_eq
#print axioms beam_eq
end TrackSlope
