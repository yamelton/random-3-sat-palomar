module
public import TrackPower.Mode
import all TrackPower.Mode
@[expose] public section


namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

structure TablesOK (gas : ℤ) (base active : ℕ) : Prop where
  exp : TrackSlope.Tables TrackSlope.exp TrackSlope.gamma
  fixed : ∀ j k : ℕ, j < 81 → k < 729 →
    Radar.get (Radar.get (Slope.catalog TrackSlope.levels) j) k = (TrackSlope.fixed j k).val ∧
      (TrackSlope.fixed j k).u ≤ TrackSlope.anchor
  roof : TrackSlope.ValidRoofs gas base active

structure Frame (b : Band) (F : Phase.Table) (k : ℕ) (u : Mode) : Prop where
  valid : ∃ (base active : ℕ) (c : Columns) (p : PackedBeam) (a : Duet),
    u = mode b base active p a ∧ TablesOK b.gas base active ∧ BundleOK F c ∧
    k < frontData.size ∧ Agreement 166 (beam frontData k) p ∧ Limits p ∧ FeedOK c p a

theorem scalar {b : Band} {F : Phase.Table} {k l : ℕ} {u : Mode} {q : PackedBeam}
    (hu : Frame b F k u) (hq : Agreement 91 (beam rearData l) q)
    (ht : Limits q) (hl : l < b.s) (hs : b.s ≤ rearData.size) :
    (useBeam (act u) q).Correct (value b F k l) := by
  obtain ⟨⟨base,active,c,p,a,rfl,hw,hc,hk,hp,hb,ha⟩⟩ := hu
  let m := mode b base active p a
  let z := point m q.re.word q.im.word (q.re.total <<< 50) (q.im.total <<< 50)
  let x := TrackSlope.fixed (q.key.1 + m.row) (drift m.ref (frequency q))
  let y := TrackSlope.unpackRoof m.top q.key.1
  obtain ⟨hj,hd,hj',hd'⟩ := mode_index hb ht b base active a
  have hx : Slope.atFixed (Slope.catalog TrackSlope.levels) b.pol
      (beam frontData k).key (beam rearData l).key = x.val ∧ x.u ≤ TrackSlope.anchor := by
    unfold x m
    rw [hp.key,hq.key,hj,hd]
    exact hw.fixed _ _ hj' hd'
  have hy : Slope.atRoof (Slope.ceils TrackSlope.levels b.gas)
      (beam frontData k).key (beam rearData l).key = y.val := by
    rw [hp.key,hq.key]
    exact hw.roof.atRoof _ _ ht.key
  have hv : (beam frontData k).wt*(beam rearData l).wt = (↑(p.wt.toNat * q.wt.toNat):ℤ) := by
    rw [hp.wt,hq.wt,Int.natCast_mul,Int.toNat_of_nonneg hb.mass.le,Int.toNat_of_nonneg ht.mass.le]
  have hv' : 0 < p.wt.toNat*q.wt.toNat :=
    Nat.mul_pos (by have := hb.mass;omega) (by have := ht.mass;omega)
  have hz : val (rolled b.s k F) l = (z.p:ℤ)-z.n :=
    (projection hc hk hp ha hq hl hs).trans (val_point b base active p q a).symm
  have hcut : Slope.steer b.zone (beam frontData k) = m.cut := by
    rw [Slope.steer,hp.key];rfl
  change (TrackSlope.quick x y (p.wt.toNat*q.wt.toNat) z.p z.n m.cut).Correct _
  rw [TrackSlope.quick.correct]
  simp only [value,Slope.compute,hx.1,hy,hv,hz,hcut]
  exact TrackSlope.evalQuick_eq hw.exp x y hx.2 _ _ _ hv' _

end TrackPower.Window
