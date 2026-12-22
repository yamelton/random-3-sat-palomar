module
public import ThreeSat.Windows.Verify
import all ThreeSat.Windows.Verify
public import TrackBatch.Radix
import all TrackBatch.Radix
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! Common interfaces for certificates of the 23 intervals. All tables
are indexed in the order used in the original window check. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Cascade TrackBatch

abbrev Mat := Nat → Nat → Nat
abbrev Words := Nat → Nat
abbrev Columns := Nat → Radix.Data

def grid (b : Band) (X : Limit.Inputs) :=
  ThreeSat.Window.g ThreeSat.Window.Seed.constants ThreeSat.Window.Seed.initial left right b X
def shifts (G : Limit.Grid) (b : Band) :=
  ThreeSat.Window.shifts ThreeSat.Window.Seed.initial left right G b
def view (b : Band) (F : Phase.Table) :=
  ThreeSat.Window.analyse (Tint.levels Tint.shade) left right frontData rearData b F

def GridOK (G : Limit.Grid) (x v d : Mat) : Prop :=
  ∀ i < 166, ∀ j < 91, Limit.getAt G i j = ⟨x i j,v i j,d i j⟩

def BundleOK (F : Phase.Table) (c : Columns) : Prop :=
  ∀ j < 91, Radix.Represents true 128 166 18014398509481984 36028797018963968 (c j)
    (fun i => Roll.first F i j)

def DualOK (y : Limit.Inputs) (a : Mat) : Prop :=
  ∀ i < 166, ∀ j < 91, Limit.atX y i j = (a i j : Int) - 2^62

def PricesOK (q : Array Linear.Big) (r s : Nat) (p : Mat) : Prop :=
  ∀ i < r, ∀ j < s, Linear.val (Radar.get q i) j = (p i j : Int) ∧ p i j ≤ 65536

def TotalsOK (q : Slope.Totals) (vp vn a2 b2 e2 : Nat) : Prop :=
  q = ⟨(vp : Int)-vn,a2,b2,e2⟩

def FormsOK (u : Cascade.Forms) (r : Nat) (t : Nat → Nat → Nat → Nat) : Prop :=
  ∀ k < r, ∀ i < 10, ∀ j < 10,
    Cascade.item (Radar.get u k) i j = (t k i j : ℤ) - 2^63 ∧ t k i j < 2^64

end TrackPower.Window
