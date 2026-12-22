module
public import TrackPower.Actual
import all TrackPower.Actual
@[expose] public section


/-! Mask the numerical work in each row. Omitted entries have zero
linear, error and objective coefficients. We may choose their nonnegative
quadratic prices independently, subject to the same matrix bound. -/
namespace TrackStair
open ThreeSat Packet Radar Cascade TrackPower TrackPower.Window
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Widths := ℕ → ℕ

def quoted (q : Words) (i j : ℕ) := Dense.digit 32 (q i) j
def pad (q : Words) (i j : ℕ) : Slope.Cell := ⟨quoted q i j,0,0,0,0⟩

def cell (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (i j : ℕ) :=
  if j < m i then value b F i j else pad q i j

def data (b : Band) (F : Phase.Table) (m : Widths) (q : Words) : ℕ → Array Slope.Cell :=
  fun i => arr b.s (cell b F m q i)

def result (b : Band) (F : Phase.Table) (m : Widths) (q : Words) :=
  Slope.answer frontData left.size right.size b.r
    (arr b.r fun i => Slope.group right.size b.s (data b F m q i)
      (Roll.transpose rearData b.s right.size))

def Bounded (b : Band) (q : Words) : Prop :=
  ∀ i < b.r, ∀ j < b.s, quoted q i j ≤ 65536

theorem data_eq (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (i j : ℕ)
    (hj : j < b.s) : Radar.get (data b F m q i) j = cell b F m q i j :=
  peek _ hj

end TrackStair
