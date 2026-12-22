module
public import TrackStair.Model
import all TrackStair.Model
public import TrackStairValue.Spec
import all TrackStairValue.Spec
@[expose] public section


/-! Agreement with the original samples in each row prefix. The
remaining cells contribute only a bounded quadratic coefficient. -/
namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackStair
open ThreeSat.Info ThreeSat.Tree ThreeSat.Coordinate ThreeSat.Tint
open scoped NNReal
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {b : Band} {F : Phase.Table} {m : Widths} {q : TrackPower.Window.Words}

theorem active_cell (i j : ℕ) (hj : j < b.s) (hm : j < m i) :
    Radar.get (data b F m q i) j =
    Radar.get (Slope.samples frontData rearData b.s (Tint.levels Tint.shade)
      b.gas b.zone b.pol F i) j := by
  rw [TrackStair.data_eq _ _ _ _ _ _ hj,cell,if_pos hm,Slope.samples]
  exact (Radar.arr_lookup _ hj).symm

theorem restrict {E H : Experiment} {ρ : ℝ≥0} {z : ℕ → ℕ → ℝ}
    (hw : ∀ i < b.r, m i ≤ b.s)
    (hq : Bounded b q)
    (h : Slope.Accurate frontData rearData b.r b.s E H ρ z
      (Slope.samples frontData rearData b.s (Tint.levels Tint.shade)
        b.gas b.zone b.pol F)) :
    TrackStairValue.Accurate frontData rearData b.r b.s m E H ρ z (data b F m q) := by
  refine ⟨hw,?_,?_⟩
  · intro i hi j hj
    have hs := hj.trans_le (hw i hi)
    rw [active_cell _ _ hs hj]
    exact h i hi j hs
  intro i hi j hj hm
  refine ⟨quoted q i j,hq i hi j hj,?_⟩
  rw [TrackStair.data_eq _ _ _ _ _ _ hj,cell,if_neg (not_lt.mpr hm)]
  rfl

#print axioms active_cell
#print axioms restrict
end TrackStairLow
