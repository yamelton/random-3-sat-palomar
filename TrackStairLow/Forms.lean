module
public import TrackBatch.FormsFinish
import all TrackBatch.FormsFinish
public import TrackMidpoint.LowCompletion
import all TrackMidpoint.LowCompletion
public import TrackStair.Model
import all TrackStair.Model
@[expose] public section


/-! The two matrix replays depend on the exact integer prices. The
first-order terms of the sheet and its active mask are irrelevant. -/
namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackBatch TrackMidpoint TrackStair
open TrackPower.Window (PricesOK FormsOK GridOK grid)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option Elab.async false

def formsFor (b : Band) (X : Limit.Inputs) (T : Array Linear.Big) :=
  smallForms rearData right.size b (radii left right (grid b X) b) T

def Verified (b : Band) (X : Limit.Inputs) (q : TrackPower.Window.Words) : Prop :=
  ∀ {T : Array Linear.Big}, PricesOK T b.r b.s (quoted q) →
    Cascade.verify frontData rearData left right (grid b X) b T = true

namespace Forms
open TrackBatch.Forms

open TrackPower

/-- Unused price digits are zero when the packed word fits in the retained prefix. -/
theorem beyond {p cap j : Nat} (h : priceFits cap p = true) (hle : cap ≤ j) :
    priceAt p j = 0 := by
  change Nat.ble p ((1 <<< (32*cap))-1) = true at h
  rw [Nat.ble_eq,Nat.shiftLeft_eq,one_mul,pow_mul] at h
  have pos : 0 < (2^32:Nat)^cap := by positivity
  have lt : p < (2^32:Nat)^j :=
    lt_of_lt_of_le (by omega : p < (2^32:Nat)^cap)
      (Nat.pow_le_pow_right (by decide) hle)
  rw [priceAt,TrackPower.Dense.digit_eq,Nat.div_eq_of_lt lt,Nat.zero_mod]

/-- The full mixed block agrees with the one formed from the active columns.
This uses the original prices on the entire rectangle, including its zero tail. -/
theorem mixed_prefix {B : Chart} {v q : Linear.Big} {cap s p : Nat}
    (hcap : cap ≤ s) (hfit : priceFits cap p = true)
    (hq : ∀ l < s, Linear.val q l = (priceAt p l : Int)) :
    mixed (sheets B s 91 v) 91 q = mixed (sheets B cap 91 v) 91 q := by
  have hentry (i j : Nat) (hi : i < 10) (hj : j < 182) :
      Cascade.item (mixed (sheets B s 91 v) 91 q) i j =
      Cascade.item (mixed (sheets B cap 91 v) 91 q) i j := by
    rw [exact_mixed _ _ _ _ hi hj,exact_mixed _ _ _ _ hi hj]
    congr 1
    symm
    apply Finset.sum_subset (Finset.range_mono hcap)
    intro l hl ho
    have le : cap ≤ l := Nat.le_of_not_lt (fun h => ho (Finset.mem_range.mpr h))
    rw [hq l (Finset.mem_range.mp hl),beyond hfit le,Int.natCast_zero,mul_zero]
  apply Array.ext
  · simp [mixed,Radar.arr]
  intro i hi hu
  have hi' : i < 10 := by simpa [mixed,Radar.arr,Cascade.small,Cascade.first] using hi
  apply Array.ext
  · simp [mixed,Radar.arr,Linear.tab]
  intro j hj hv
  have hj' : j < 182 := by
    simpa [mixed,Radar.arr,Linear.tab,Cascade.small,Cascade.more,Cascade.first] using hj
  simpa [Cascade.item,Radar.get,Linear.val,Array.getD,hi,hu,hj,hv] using hentry i j hi' hj'

theorem complete_prefix {b : Band} {B : Chart} {v : Linear.Big}
    {f cap : Nat} {xs : Parts} {x : Nat → Nat → Nat}
    {q : Array Linear.Big} {prices words : Nat → Nat}
    (hf : b.f = (f:Int)) (hl : f < 1000000) (hs : b.s ≤ 10000) (hcap : cap ≤ b.s)
    (hx : Packed B v cap xs x)
    (hp : PricesOK q b.r b.s (fun i j => priceAt (prices i) j))
    (hw : Index.Segment (FormRow f cap xs prices) 0 b.r words) :
    FormsOK (smallForms B 91 b v q) b.r (formAt words) := by
  intro k hk i hi j hj
  have hc := Index.atIndex hw _ hk
  have hq : Prices cap (prices k) (get q k) :=
    ⟨le_trans hcap hs,hc.1,fun l h => hp k hk l (lt_of_lt_of_le h hcap)⟩
  let g := fun k => entries f (prices k) (fullWord (prices k) xs)
  have he := Dense.row_ok (n:=100) (g:=g) (rows:=words) (i:=k) hc.2 (10*i+j) (by omega)
  change Cascade.item (get (smallForms B 91 b v q) k) i j = (Dense.lane words k (10*i+j):Int)-2^63 ∧
    Dense.lane words k (10*i+j) < 2^64
  rw [he.1,smallForms,get_arr _ hk,
    mixed_prefix hcap hc.1 (fun l h => (hp k hk l h).1),Cascade.item,combined,
    get_arr _ (show i < Cascade.small from hi),Linear.val_tab _ (show j < Cascade.small from hj)]
  exact ⟨round_eq hf hl hx hq hi hj he.2.1,he.2.2⟩

theorem finish {b : Band} {input : Limit.Inputs} {f : Nat} {T : Array Linear.Big}
    {cap : Nat} {r prices words : Nat → Nat} {xs : Parts}
    (hm : Packet.right.size = 91) (hf : b.f = (f:Int)) (hl : f < 1000000) (hs : b.s ≤ 10000)
    (hv : ∀ j < 91, Linear.val (Cascade.radii Packet.left Packet.right
        (grid b input) b) j = (r j:Int))
    (hb : ∀ j, r j < 2^52)
    (hx : Scale.Groups r 0 cap rearPackBlocks xs)
    (hw : Index.Segment (FormRow f cap xs prices) 0 b.r words)
    (hp : PricesOK T b.r b.s (quoted prices)) (hcap : cap ≤ b.s) :
    FormsOK (formsFor b input T) b.r (formAt words) := by
  have hz : Scale.Radii (Cascade.radii Packet.left Packet.right (grid b input) b) r :=
    ⟨fun j _ => le_trans (hb j).le (by decide),hv⟩
  have he := Scale.packed (n:=cap) (xs:=xs) hz rear_rep hx
  unfold formsFor
  rw [hm]
  exact complete_prefix hf hl hs hcap he hp hw

end Forms

open TrackMidpoint.Low TrackPower.Dense

theorem band {b : Band} {X : Limit.Inputs} {T : Array Linear.Big} {x v d : Low.Mat} {t : FormData}
    {sx gap theta : Nat} {U : Nat → Factor} {L W : Nat → Nat} {p : Gram.Plan}
    (hr : b.r ≤ 2600) (hb : Parameters b gap theta)
    (hg : GridOK (grid b X) x v d)
    (ht : FormsOK (TrackStairLow.formsFor b X T) b.r t)
    (hs : sx = side b.r wideFront)
    (hl : Index.Segment (SliceOK b.r wideFront t sx) 0 525 L)
    (hu : Index.Segment (FactorOK d) 0 830 U)
    (hw : Index.Segment (RowOK gap theta U (Low.get L)) 0 830 W)
    (hp : Gram.verify (lane W) 830 (2^45) (2^32) p = true) :
    lowCheck frontData left right (grid b X) b (TrackStairLow.formsFor b X T) = true :=
  Low.check hb hg hu (reduced_ok wide_correct hr ht hs hl) hw hp

theorem combine {b : Band} {X : Limit.Inputs} {T : Array Linear.Big}
    (hs : scales left right (grid b X) b (radii left right (grid b X) b) = true)
    (ha : angle left right (grid b X) b = true)
    (hh : highCheck rearData right.size b.s b (radii left right (grid b X) b)
      (maxQ T b.r b.s) = true)
    (hl : lowCheck frontData left right (grid b X) b (TrackStairLow.formsFor b X T) = true) :
    Cascade.verify frontData rearData left right (grid b X) b T = true := by
  rw [Cascade.verify]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨hs,ha⟩,hh⟩,hl⟩

#print axioms TrackStairLow.Forms.finish
#print axioms band
#print axioms combine
end TrackStairLow
