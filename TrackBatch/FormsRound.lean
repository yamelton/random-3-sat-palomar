module
public import TrackBatch.FormsWithin
import all TrackBatch.FormsWithin
public import TrackBatch.ColumnArithmetic
import all TrackBatch.ColumnArithmetic
@[expose] public section


/-! A positive output code is a certificate that the natural subtraction
used before the Euclidean division did not truncate the signed argument. -/
namespace TrackBatch.Forms
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def units (f : Nat) := Nat.mul 576460752303423488 (Nat.sub 1000000 f)
def divis (u : Nat) := Nat.mul 57646075230342348800000 u

def diag (u i j : Nat) := bif Nat.beq i j then Nat.mul 576460752303423488 u else 0

def pos (u a h x y i j : Nat) :=
  let t := Nat.add (Nat.mul (Nat.mul 200000 h) u)
    (Nat.mul 400040000000 (innerPos a x y))
  Nat.add (Nat.mul (Nat.add t (diag u i j)) 70368744177664)
    (Nat.mul 9223372036854775808 (divis u))

def neg (u a x y : Nat) :=
  Nat.mul (Nat.add (Nat.mul (Nat.mul 200000 a) u)
    (Nat.mul 400040000000 (innerNeg a x y))) 70368744177664

def code (u a h x y i j : Nat) :=
  Nat.div (Nat.sub (pos u a h x y i j) (neg u a x y)) (divis u)

def entries (f p z l : Nat) :=
  let i := Nat.div l 10
  let j := Nat.mod l 10
  let h := lane 80 z (Nat.add (Nat.mul 182 i) j)
  code (units f) (weightedOffset p) h (vector z i) (vector z j) i j

def FormRow (f s : Nat) (xs : Parts) (prices : Nat → Nat) (i w : Nat) : Prop :=
  priceFits s (prices i) = true ∧ Dense.assemble 64
    (entries f (prices i) (fullWord (prices i) xs)) 100 0 = (w,true)

theorem certifyRow (f s : Nat) (xs : Parts) (prices : Nat → Nat) (i w : Nat)
    (h : priceFits s (prices i) = true)
    (he : Dense.assemble 64 (entries f (prices i) (fullWord (prices i) xs)) 100 0 = (w,true)) :
    FormRow f s xs prices i w := ⟨h,he⟩

private theorem diag_eq (u i j : Nat) :
    (diag u i j:Int) = Linear.delta (denom * (u:Int)) i j := by
  by_cases h : i = j
  · subst j
    rw [diag,Nat.beq_refl,cond_true,Linear.delta,if_pos rfl]
    change ((576460752303423488*u : Nat):Int) = _
    rw [Int.natCast_mul]
    rfl
  · have hh : Nat.beq i j = false := Bool.eq_false_iff.mpr (by simpa using h)
    simp [diag,hh,Linear.delta,h]

private theorem divis_eq (u : Nat) : (divis u:Int) = 100000*denom*u := by
  change ((57646075230342348800000*u : Nat):Int) = _
  rw [Int.natCast_mul]
  rfl

theorem code_eq {u a h x y i j : Nat} (hu : 0 < u) (hp : 0 < code u a h x y i j) :
    (code u a h x y i j:Int)-2^63 =
      (100000*(2*((h:Int)-a))*u + 100010*Limit.scale*(4*((innerPos a x y:Int)-innerNeg a x y)) +
        Linear.delta (denom*u) i j)*Tint.R / (100000*denom*u) := by
  let z := (100000*(2*((h:Int)-a))*u + 100010*Limit.scale*(4*((innerPos a x y:Int)-innerNeg a x y)) +
       Linear.delta (denom*u) i j)*Tint.R
  have hd : divis u ≠ 0 := (Nat.mul_pos (by decide : 0 < 57646075230342348800000) hu).ne'
  have he : (pos u a h x y i j:Int) - neg u a x y = z + ((2^63:Nat):Int)*divis u := by
    change ((((200000*h*u+400040000000*innerPos a x y+diag u i j)*70368744177664+
      9223372036854775808*divis u:Nat):Int)) -
      (((200000*a*u+400040000000*innerNeg a x y)*70368744177664:Nat):Int) = _
    unfold z
    push_cast
    rw [diag_eq,show Limit.scale = 1000000 by decide,show Tint.R = 70368744177664 by decide]
    ring
  have hr := Columns.unbias hd he hp
  change (((pos u a h x y i j - neg u a x y)/divis u:Nat):Int)-2^63 = z / _
  rw [hr,divis_eq,Int.natCast_pow,Int.cast_ofNat_Int,add_sub_cancel_right]

variable {B : Chart} {v q : Linear.Big} {s p f : Nat} {xs : Parts}
  {x : Nat → Nat → Nat} {b : Band}

theorem units_eq (hf : b.f = (f:Int)) (hl : f < 1000000) :
    (units f:Int) = denom*(Limit.scale-b.f) := by
  change ((576460752303423488*(1000000-f):Nat):Int) = _
  rw [Int.natCast_mul,Int.ofNat_sub hl.le,hf]
  rfl

theorem round_eq (hf : b.f = (f:Int)) (hl : f < 1000000)
    (hx : Packed B v s xs x) (hp : Prices s p q) {i j : Nat} (hi : i < 10) (hj : j < 10)
    (hz : 0 < entries f p (fullWord p xs) (10*i+j)) :
    roundS 91 b (mixed (sheets B s 91 v) 91 q) i j =
      (entries f p (fullWord p xs) (10*i+j):Int)-2^63 := by
  let z := fullWord p xs
  have he : entries f p z (10*i+j) = code (units f) (weightedOffset p) (lane 80 z (182*i+j))
      (vector z i) (vector z j) i j := by
    change code _ _ (lane 80 z (182*((10*i+j)/10)+((10*i+j)%10)))
      (vector z ((10*i+j)/10)) (vector z ((10*i+j)%10)) ((10*i+j)/10) ((10*i+j)%10) = _
    rw [show (10*i+j)/10=i by omega,show (10*i+j)%10=j by omega]
  have hu : 0 < units f := Nat.mul_pos (by decide : 0 < 576460752303423488) (Nat.sub_pos_of_lt hl)
  rw [he] at hz ⊢
  rw [code_eq hu hz,roundS,mixed_eq hx hp hi (show j < 182 by omega),within_eq hx hp hi hj,
    units_eq hf hl]

theorem complete {q : Array Linear.Big} {prices words : Nat → Nat}
    (hf : b.f = (f:Int)) (hl : f < 1000000) (hs : b.s ≤ 10000)
    (hx : Packed B v b.s xs x)
    (hp : Window.PricesOK q b.r b.s (fun i j => priceAt (prices i) j))
    (hw : Index.Segment (FormRow f b.s xs prices) 0 b.r words) :
    Window.FormsOK (smallForms B 91 b v q) b.r (formAt words) := by
  intro k hk i hi j hj
  have hc := Index.atIndex hw _ hk
  have hq : Prices b.s (prices k) (get q k) := ⟨hs,hc.1,hp k hk⟩
  let g := fun k => entries f (prices k) (fullWord (prices k) xs)
  have he := Dense.row_ok (n:=100) (g:=g) (rows:=words) (i:=k) hc.2 (10*i+j) (by omega)
  change item (get (smallForms B 91 b v q) k) i j = (Dense.lane words k (10*i+j):Int)-2^63 ∧
    Dense.lane words k (10*i+j) < 2^64
  rw [he.1,smallForms,get_arr _ hk,item,combined,get_arr _ (show i < Cascade.small from hi),
    Linear.val_tab _ (show j < Cascade.small from hj)]
  exact ⟨round_eq hf hl hx hq hi hj he.2.1,he.2.2⟩

#print axioms TrackBatch.Forms.complete
end TrackBatch.Forms
