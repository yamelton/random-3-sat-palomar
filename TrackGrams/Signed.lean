module
public import TrackGrams.Score
import all TrackGrams.Score
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def orient (b : Bool) (x : I) := cond b (neg x) x

theorem orient_zero (b : Bool) : orient b zero=zero := by
  cases b <;> rfl

theorem orient_ok {x : I} (h : ok x=true) (b : Bool) : ok (orient b x)=true := by
  cases b
  · exact h
  · exact ok_neg h

theorem zero_mul_box {x : I} (h : ok x=true) : mul zero x=zero := by
  simp only [mul,within_zero.1,h,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false]
  split_ifs <;> simp [zero,whole,ceilDiv]

theorem mul_zero_box {x : I} (h : ok x=true) : mul x zero=zero := by
  simp only [mul,within_zero.1,h,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false]
  split_ifs <;> simp [zero,whole,ceilDiv]

theorem orient_prod {x y : I} (X : NonnegI x) (Y : NonnegI y) (a b : Bool) :
    mul (orient a x) (orient b y)=orient (xor a b) (mul x y) := by
  have P := X.upper
  have Q := Y.upper
  have L := X.nonneg
  have U := Y.nonneg
  by_cases z : x.hi=0
  · have E : x=zero := ibox_eq (show x.lo=0 from le_antisymm (X.ordered.trans_eq z) L) z
    subst x
    rw [orient_zero,zero_mul_box (orient_ok Y.valid b),zero_mul_box Y.valid,orient_zero]
  by_cases t : y.hi=0
  · have E : y=zero := ibox_eq (show y.lo=0 from le_antisymm (Y.ordered.trans_eq t) U) t
    subst y
    rw [orient_zero,mul_zero_box (orient_ok X.valid a),mul_zero_box X.valid,orient_zero]
  have C : ¬ (neg x).lo ≥ 0 := by change ¬ -x.hi≥0; omega
  have D : ¬ (neg y).lo ≥ 0 := by change ¬ -y.hi≥0; omega
  have R : (neg x).hi ≤ 0 := neg_nonpos.mpr L
  have S : (neg y).hi ≤ 0 := neg_nonpos.mpr U
  have F : x.lo ≥ 0 := L
  have G : y.lo ≥ 0 := U
  cases a <;> cases b <;> simp only [orient,cond_false,cond_true,Bool.false_xor,Bool.true_xor,
    Bool.not_true,Bool.not_false,mul,X.valid,Y.valid,ok_neg X.valid,ok_neg Y.valid,Bool.true_and,
    Bool.false_eq_true,if_false,if_true,if_neg C,if_neg D,if_pos F,if_pos G,if_pos R,if_pos S] <;>
    simp [neg,ceilDiv,neg_mul,mul_neg,L,U,show ¬ x.hi ≤ 0 by omega,show ¬ y.hi ≤ 0 by omega]

theorem SignedBox.nonneg {x : SignedBox} (h : x.lo≤x.hi) : NonnegI x.magnitude :=
  ⟨decide_eq_true (Int.ofNat_le.mpr h),Int.ofNat_nonneg _⟩

theorem SignedBox.prod_eq {x y : SignedBox} (X : x.lo≤x.hi) (Y : y.lo≤y.hi) :
    mul x.value y.value=(x.prod y).value ∧ (x.prod y).lo≤(x.prod y).hi := by
  have A := SignedBox.nonneg X
  have B := SignedBox.nonneg Y
  have E : mul x.magnitude y.magnitude=(x.prod y).magnitude :=
    ibox_eq (A.low_mul B (show x.magnitude.lo=x.lo from rfl) (show y.magnitude.lo=y.lo from rfl))
      (A.high_mul B (show x.magnitude.hi=x.hi from rfl) (show y.magnitude.hi=y.hi from rfl))
  have V := (A.prod B).ordered
  rw [E] at V
  have H := orient_prod A B x.negative y.negative
  rw [E] at H
  exact ⟨H,Int.ofNat_le.mp V⟩

theorem SignedBox.scale_eq {x : SignedBox} (X : x.lo≤x.hi) (m : ℕ) :
    mul (point m) x.value=(x.scale m).value ∧ (x.scale m).lo≤(x.scale m).hi := by
  have H := SignedBox.prod_eq (x:=⟨false,m,m⟩) le_rfl X
  simpa only [SignedBox.prod,Bool.false_xor] using! H

theorem Score.add_spec {s : Score} {x : SignedBox} (h : ok s.value=true) (v : x.lo≤x.hi) :
    SPA.add s.value x.value=(s.add x).value ∧ ok (s.add x).value=true := by
  have E : SPA.add s.value x.value=(s.add x).value := by
    rw [add_eq h (SignedBox.valid v)]
    cases z : x.negative <;> apply ibox_eq <;>
      simp only [Score.value,Score.add,SignedBox.value,SignedBox.magnitude,z,cond_true,cond_false,
        neg,show ∀ a b : ℕ, Nat.add a b=a+b from fun _ _ => rfl,Nat.cast_add] <;> ring
  exact ⟨E,E ▸ ok_add h (SignedBox.valid v)⟩

theorem Score.ofI_eq (x : I) : (Score.ofI x).value=x := by
  apply ibox_eq <;> simp only [Score.value,Score.ofI] <;> omega

end TrackGrams
