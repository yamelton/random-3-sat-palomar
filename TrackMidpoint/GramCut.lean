module
public import TrackMidpoint.GramPrefix
import all TrackMidpoint.GramPrefix
@[expose] public section


/-! A shorter inner product gives exactly the same ordered residual
and rounding predicates, even for an asymmetric matrix. -/
namespace TrackMidpoint.GramPrefix
open TrackBatch Radix Gram
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

private theorem near_eq {x y u v : Nat} (e : Nat) (h : (x:Int)-y=(u:Int)-v) :
    near x y e = near u v e := by
  rw [Bool.eq_iff_iff]
  simp only [Gram.near,Bool.and_eq_true,Nat.ble_eq]
  change x ≤ y+e ∧ y ≤ x+e ↔ u ≤ v+e ∧ v ≤ u+e
  omega

private theorem fits_eq {x y u v : Nat} (h : (x:Int)-y=(u:Int)-v) :
    Gram.fits x y = Gram.fits u v := by
  rw [Bool.eq_iff_iff]
  simp only [Gram.fits,Bool.and_eq_true,Nat.ble_eq]
  change y ≤ x+code ∧ x+1 ≤ y+code ↔ v ≤ u+code ∧ u+1 ≤ v+code
  omega

private theorem rounded_eq {x y u v : Nat} (b : Nat) (h : (x:Int)-y=(u:Int)-v) :
    rounded x y b = rounded u v b := by
  rw [Bool.eq_iff_iff]
  simp only [rounded,Bool.and_eq_true,Nat.ble_eq]
  change ((bias+1 ≤ b ∧ y ≤ x+(b-bias)/2) ∧ x+(b-bias)/2+1 ≤ y+(b-bias)) ↔
    ((bias+1 ≤ b ∧ v ≤ u+(b-bias)/2) ∧ u+(b-bias)/2+1 ≤ v+(b-bias))
  omega

theorem side_eq (x y a b P Q P' Q' e : Nat) (h : (P:Int)-Q=(P':Int)-Q') :
    sideTest x y a b P Q e = sideTest x y a b P' Q' e := by
  have he (z : Nat) : ((z+Q:Nat):Int)-(P+code:Nat) = ((z+Q':Nat):Int)-(P'+code:Nat) := by
    omega
  have hf : ((P+bias*(a+b):Nat):Int)-(Q+a*b+bias*bias:Nat) =
      ((P'+bias*(a+b):Nat):Int)-(Q'+a*b+bias*bias:Nat) := by omega
  change (near (x+Q) (P+code) e && near (y+Q) (P+code) e &&
    Gram.fits (P+bias*(a+b)) (Q+a*b+bias*bias) && rounded (x+Q) (P+code) b) =
      (near (x+Q') (P'+code) e && near (y+Q') (P'+code) e &&
    Gram.fits (P'+bias*(a+b)) (Q'+a*b+bias*bias) && rounded (x+Q') (P'+code) b)
  rw [near_eq e (he x),near_eq e (he y),fits_eq hf,rounded_eq b (he x)]

def test (H : Matrix) (n : Nat) (e : Int) (p : Plan) (i j : Nat) :=
  let k := Nat.add j 1
  let a := left k (front p i)
  let b := right n k (back p j)
  sideTest (H i j) (H j i) (digit p i j) (digit p j j)
    (pos 96 k bias bias a b) (neg bias bias a b) e.toNat

def diagonal (H : Matrix) (n : Nat) (s e : Int) (p : Plan) (i : Nat) :=
  let a := front p i
  diagTest (H i i) (digit p i i)
    (pos 96 n bias bias a (back p i)) (neg bias bias a (back p i)) s e

def row (H : Matrix) (n : Nat) (s e : Int) (p : Plan) (i : Nat) :=
  rowValid n p i && allBelow (test H n e p i) i && diagonal H n s e p i

theorem valid (H : Matrix) (n : Nat) (s e : Int) (p : Plan)
    (hd : dimensions n e = true)
    (hr : allBelow (row H n s e p) n = true) : verify H n s e p = true := by
  apply Gram.combine _ _ _ _ _ hd
  simp only [dimensions,decide_eq_true_eq] at hd
  simp only [row,allBelow_true,Bool.and_eq_true] at hr
  simp only [rowOK,allBelow_true,Bool.and_eq_true]
  intro i hi
  refine ⟨⟨(hr i hi).1.1,?_⟩,(hr i hi).2⟩
  intro j hj
  have he := (prefix_full hd.2.1 (hj.trans hi) (hr i hi).1.1 (hr j (hj.trans hi)).1.1).symm.trans
    (packed_full hd.1 hd.2.1 (hr i hi).1.1 (hr j (hj.trans hi)).1.1)
  unfold Radix.inner at he
  rw [← side_eq _ _ _ _ _ _ _ _ _ he]
  exact (hr i hi).1.2 j hj

#print axioms valid
end TrackMidpoint.GramPrefix
