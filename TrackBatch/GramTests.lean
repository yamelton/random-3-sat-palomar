module
public import TrackBatch.GramPacked
import all TrackBatch.GramPacked
@[expose] public section


/-! Division-free scalar tests for the off-diagonal step.

Writing F for the Gram entry and d for the earlier diagonal,
the candidate a is correct precisely when h-F+⌊d/2⌋ lies in [0,d).
The additional bounds validate the conversion of the prefix to Int64.
Both ordered residuals are checked, so H need not be symmetric. -/
namespace TrackBatch.Gram
open ThreeSat.Linear Radix

set_option maxHeartbeats 150000

def near (x y e : Nat) := Nat.ble x (Nat.add y e) && Nat.ble y (Nat.add x e)

def fits (x y : Nat) :=
  Nat.ble y (Nat.add x code) && Nat.ble (Nat.add x 1) (Nat.add y code)

def rounded (x y b : Nat) :=
  let d := Nat.sub b bias
  let z := Nat.add x (Nat.div d 2)
  Nat.ble (Nat.add bias 1) b && Nat.ble y z && Nat.ble (Nat.add z 1) (Nat.add y d)

def sideTest (x y a b P Q e : Nat) : Bool :=
  let pos := Nat.add x Q
  let neg := Nat.add P code
  near pos neg e && near (Nat.add y Q) neg e &&
    fits (Nat.add P (Nat.mul bias (Nat.add a b)))
      (Nat.add (Nat.add Q (Nat.mul a b)) (Nat.mul bias bias)) && rounded pos neg b

def diagTest (x a P Q : Nat) (s e : Int) : Bool :=
  let h := (x:Int) - code
  let F := (P:Int) - Q
  let d := (a:Int) - bias
  let u := F - d*d
  decide (((h-F-s).natAbs:Int) ≤ e ∧ -2^63 ≤ u ∧ u < 2^63 ∧ pivot (h-s-u) 8 = d)

private theorem near_ok {x P Q : Nat} {e : Int} (he : 0 ≤ e)
    (ok : near (x+Q) (P+code) e.toNat = true) :
    ((((x:Int)-code-((P:Int)-Q)).natAbs:Int)) ≤ e := by
  simp only [near,Bool.and_eq_true,Nat.ble_eq] at ok
  change x + Q ≤ P + code + e.toNat ∧ P + code ≤ x + Q + e.toNat at ok
  omega

private theorem fits_ok {x y : Nat} (ok : fits x y = true) :
    wrap ((x:Int) - y) = (x:Int) - y := by
  simp only [fits,Bool.and_eq_true,Nat.ble_eq] at ok
  change y ≤ x + code ∧ x+1 ≤ y+code at ok
  unfold code at ok
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem rounding_ok {x y b : Nat} (w : Int) (ok : rounded x y b = true) :
    ((x:Int) - y + ((b:Int)-bias)/2 + w*((b:Int)-bias)) / ((b:Int)-bias) = w := by
  simp only [rounded,Bool.and_eq_true,Nat.ble_eq] at ok
  change ((bias+1 ≤ b ∧ y ≤ x + (b-bias)/2) ∧ x + (b-bias)/2 + 1 ≤ y + (b-bias)) at ok
  have hd : 0 < (b:Int) - bias := by omega
  have hr : ((x:Int)-y + ((b:Int)-bias)/2) / ((b:Int)-bias) = 0 := by
    apply Int.ediv_eq_zero_of_lt <;> omega
  rw [Int.add_mul_ediv_right _ _ hd.ne', hr, zero_add]

private theorem prefix_ok {a b P Q : Nat}
    (ok : fits (P+bias*(a+b)) (Q+a*b+bias*bias) = true) :
    wrap ((P:Int) - Q - ((a:Int)-bias)*((b:Int)-bias)) =
      (P:Int) - Q - ((a:Int)-bias)*((b:Int)-bias) := by
  have h := fits_ok ok
  push_cast at h
  have q : (P:Int) - Q - ((a:Int)-bias)*((b:Int)-bias) =
      (P:Int)+bias*((a:Int)+b)-((Q:Int)+a*b+(bias:Int)*bias) := by ring
  rw [q]
  exact h

theorem side_ok {x y a b P Q : Nat} {e : Int} (he : 0 ≤ e) (ha : a < cap)
    (ok : sideTest x y a b P Q e.toNat = true) :
    wrap (((x:Int)-code - wrap ((P:Int)-Q - ((a:Int)-bias)*((b:Int)-bias)) +
      ((b:Int)-bias)/2) / ((b:Int)-bias)) = (a:Int)-bias ∧
    ((((x:Int)-code-((P:Int)-Q)).natAbs:Int)) ≤ e ∧
    ((((y:Int)-code-((P:Int)-Q)).natAbs:Int)) ≤ e := by
  simp only [sideTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hx,hy⟩,hf⟩,hr⟩ := ok
  refine ⟨?_, near_ok he hx, near_ok he hy⟩
  rw [prefix_ok hf]
  have h := rounding_ok ((a:Int)-bias) hr
  change (((x+Q:Nat):Int) - ((P+code:Nat):Int) + ((b:Int)-bias)/2 +
    ((a:Int)-bias)*((b:Int)-bias)) / ((b:Int)-bias) = _ at h
  push_cast at h
  rw [show (x:Int)-code - ((P:Int)-Q - ((a:Int)-bias)*((b:Int)-bias)) +
      ((b:Int)-bias)/2 = (x:Int)+Q - ((P:Int)+code) + ((b:Int)-bias)/2 +
        ((a:Int)-bias)*((b:Int)-bias) by ring, h, coeff_wrap ha]

theorem diag_ok {x a P Q : Nat} {s e : Int} (ha : a < cap)
    (ok : diagTest x a P Q s e = true) :
    wrap (pivot ((x:Int)-code-s - wrap ((P:Int)-Q-((a:Int)-bias)*((a:Int)-bias))) 8)
      = (a:Int)-bias ∧ ((((x:Int)-code-((P:Int)-Q)-s).natAbs:Int)) ≤ e := by
  simp only [diagTest,decide_eq_true_eq] at ok
  obtain ⟨h,hl,hu,hd⟩ := ok
  refine ⟨?_,h⟩
  unfold wrap
  rw [Int64.toInt_ofInt_of_le hl hu, hd]
  exact coeff_wrap ha

end TrackBatch.Gram
