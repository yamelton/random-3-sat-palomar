module
public import TrackPower.Path
import all TrackPower.Path
public import TrackSlope.Quick
import all TrackSlope.Quick
public import TrackSlope.RoofTable
import all TrackSlope.RoofTable
@[expose] public section


/-! Compact integer inputs to the scalar evaluation. The frequency is
shifted to a nonnegative coordinate. The two constant offsets in the
signed dot products cancel before the final division. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

structure Mode where
  row : ℕ
  ref : ℕ
  mass : ℕ
  top : ℕ
  cut : Bool
  re : ℕ
  im : ℕ
  rp : ℕ
  ip : ℕ
  deriving Inhabited, Repr

def mode (b : Band) (base active : ℕ) (p : PackedBeam) (a : Duet) : Mode :=
  ⟨if b.pol then 1 else p.key.1,
    if b.pol then 363 else (362 - 2*p.key.2).toNat, p.wt.toNat,
    cond (decide (p.key.1=0)) active base, decide (b.zone < 1+2*p.key.2),
    a.1.word,a.2.word,a.1.total <<< 47,a.2.total <<< 47⟩

def frequency (q : PackedBeam) := (2*q.key.2+364).toNat
def drift (ref t : ℕ) := Nat.add (Nat.sub t ref) (Nat.sub ref t)

def pmat (x y : ℕ) := Radix.raw 128 91 x y

def deltaArg (m : Mode) (r i cr ci : ℕ) : Z :=
  Z.mk (Nat.add (pmat r m.re) (Nat.add m.ip ci)) (Nat.add (pmat i m.im) (Nat.add m.rp cr))

def point (m : Mode) (r i cr ci : ℕ) := divide (deltaArg m r i cr ci)

abbrev Inputs (α : Type) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α

def useBeam {α : Type} (f : Inputs α) (q : PackedBeam) :=
  f q.key.1 (frequency q) q.wt.toNat q.re.word q.im.word (q.re.total <<< 50) (q.im.total <<< 50)

theorem val_point (b : Band) (base active : ℕ) (p q : PackedBeam) (a : Duet) :
    (point (mode b base active p a) q.re.word q.im.word (q.re.total <<< 50) (q.im.total <<< 50)).val =
      (proj a q).val := by
  rw [point,proj,val_divide,val_divide]
  apply congrArg (· / S)
  simp only [deltaArg,mode,pmat,deltaProd,prod,bars,Radix.pos,Radix.neg,Z.val,Z.add,Z.minus]
  change ((↑(Radix.raw 128 91 q.re.word a.1.word + ((a.2.total <<< 47) + (q.im.total <<< 50)) : ℕ) : ℤ)
    - ↑(Radix.raw 128 91 q.im.word a.2.word + ((a.1.total <<< 47) + (q.re.total <<< 50)) : ℕ)) =
    ↑(Radix.raw 128 91 q.re.word a.1.word + 91*(2^47*2^50) +
       (2^47*a.2.total+2^50*q.im.total) : ℕ) -
    ↑(2^47*a.1.total+2^50*q.re.total + (Radix.raw 128 91 q.im.word a.2.word + 91*(2^47*2^50)) : ℕ)
  simp only [Nat.shiftLeft_eq,Int.natCast_add,Int.natCast_mul]
  ring

structure Limits (p : PackedBeam) : Prop where
  key : p.key.1 < 41
  lower : -182 ≤ p.key.2
  upper : p.key.2 ≤ 181
  mass : 0 < p.wt

theorem limits {n : ℕ} {u : Beam} {p : PackedBeam} (hp : Agreement n u p)
    (h : fits n u = true) : Limits p := by
  rw [fits,decide_eq_true_eq,hp.key,hp.wt] at h
  have hh := h.2.1
  rw [Enclosure.mag,max_le_iff] at hh
  exact ⟨Nat.lt_succ_of_le h.1,by omega,by omega,h.2.2.1⟩

theorem mode_index {p q : PackedBeam} (hp : Limits p) (hq : Limits q)
    (b : Band) (base active : ℕ) (a : Duet) :
    let m := mode b base active p a
    q.key.1 + m.row = Tint.rank b.pol p.key q.key ∧
    drift m.ref (frequency q) = Tint.drift b.pol p.key q.key ∧
    Tint.rank b.pol p.key q.key < 81 ∧ Tint.drift b.pol p.key q.key < 729 := by
  obtain ⟨_,_,_,_⟩ := hp
  obtain ⟨_,_,_,_⟩ := hq
  cases h : b.pol <;>
    simp only [mode,h,frequency,drift,Tint.rank,Tint.drift,Bool.false_eq_true,if_false,if_true]
  all_goals
    change _ ∧ (_ - _ + (_ - _) : ℕ) = _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_⟩ <;> try omega
  all_goals trivial

noncomputable def act (m : Mode) : Inputs TrackSlope.Cell :=
  fun j t w r i cr ci =>
    let x := TrackSlope.fixed (Nat.add j m.row) (drift m.ref t)
    let y := TrackSlope.unpackRoof m.top j
    let z := point m r i cr ci
    TrackSlope.quick x y (Nat.mul m.mass w) z.p z.n m.cut

def value (b : Band) (F : Phase.Table) (k l : ℕ) :=
  Slope.compute TrackSlope.table (Slope.catalog TrackSlope.levels)
    (Slope.ceils TrackSlope.levels b.gas) b.pol b.zone
    (beam frontData k) (beam rearData l) (val (rolled b.s k F) l)

end TrackPower.Window
