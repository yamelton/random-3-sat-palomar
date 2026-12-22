module
public import TrackGrams.Bounds
import all TrackGrams.Bounds
public import SPAnalysis.Products
import all SPAnalysis.Products
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem lower_ok {x : I} (h : ok x = true) : x.Contains x.lower := by
  refine ⟨le_rfl,div_le_div_of_nonneg_right ?_ I.unit_pos.le⟩
  exact_mod_cast (show x.lo ≤ x.hi from of_decide_eq_true h)

theorem ok_mul {x y : I} (hx : ok x = true) (hy : ok y = true) : ok (mul x y)=true :=
  I.valid_of_contains (I.contains_mul (lower_ok hx) (lower_ok hy))

theorem ok_recip {x : I} (hx : ok x = true) (pos : 0 < x.lo) : ok (recipPos x)=true := by
  have hh : x.lo ≤ x.hi := of_decide_eq_true hx
  have le : unit^2 / x.hi * x.hi ≤ unit^2 := Int.ediv_mul_le _ (by omega)
  have nn := Int.ediv_nonneg (sq_nonneg unit) (pos.le.trans hh)
  have he := (Int.mul_le_mul_of_nonneg_left hh nn).trans le
  have hl := Int.le_ediv_of_mul_le pos he
  have ho : (-(unit^2) / x.lo)*x.lo ≤ -(unit^2) := Int.ediv_mul_le _ pos.ne'
  have hu : unit^2/x.lo ≤ -(-(unit^2) / x.lo) := by
    apply Int.ediv_le_of_le_mul pos
    rw [neg_mul]
    omega
  simp only [recipPos,hx,decide_eq_true pos,Bool.true_and,if_true,ceilDiv]
  simp only [ok,decide_eq_true_eq]
  exact hl.trans hu

theorem ok_abs {x : I} (hx : ok x = true) : ok (absI x) = true := by
  have := show x.lo ≤ x.hi from of_decide_eq_true hx
  simp only [absI,hx,Bool.not_true,Bool.false_eq_true,if_false]
  split_ifs with h₁ h₂
  · exact hx
  · exact decide_eq_true (show -x.hi ≤ -x.lo from neg_le_neg this)
  · exact decide_eq_true (show 0 ≤ max (-x.lo) x.hi from le_max_of_le_right (by omega))

theorem ok_add {x y : I} (hx : ok x = true) (hy : ok y = true) : ok (add x y)=true :=
  I.valid_of_contains (I.contains_add (lower_ok hx) (lower_ok hy))

theorem ok_signed {x : I} (hx : ok x = true) (j : ℤ) : ok (signedScale x j) = true := by
  unfold signedScale
  split
  · exact I.valid_of_contains (I.contains_scale (lower_ok hx) _)
  · exact I.valid_of_contains (I.contains_neg (I.contains_scale (lower_ok hx) _))

theorem lower_div {a b d : ℤ} (hd : 0 < d) (h : -(b*d) ≤ a) : -b ≤ a / d :=
  Int.le_ediv_of_mul_le hd (by rw [neg_mul]; exact h)

theorem upper_ceil {a b d : ℤ} (hd : 0 < d) (h : a ≤ b*d) : ceilDiv a d ≤ b := by
  unfold ceilDiv
  apply neg_le.mp
  exact lower_div hd (neg_le_neg h)

theorem within_zero : Within zero 0 := by unfold Within; decide
theorem within_one : Within one unit := by unfold Within; decide

theorem Within.negate {x : I} {a : ℤ} (hx : Within x a) : Within (neg x) a := by
  refine ⟨I.valid_of_contains (I.contains_neg (lower_ok hx.1)),neg_le_neg hx.2.2,?_⟩
  exact neg_le.mp hx.2.1

theorem Within.absolute {x : I} {a : ℤ} (hx : Within x a) : Within (absI x) a := by
  refine ⟨ok_abs hx.1,?_⟩
  have := hx.nonneg
  simp only [absI,hx.1,Bool.not_true,Bool.false_eq_true,if_false]
  have := hx.2
  split_ifs <;> (try simp only [neg]) <;> omega

theorem Within.plus {x y : I} {a b : ℤ} (hx : Within x a) (hy : Within y b) :
    Within (add x y) (a+b) := by
  refine ⟨ok_add hx.1 hy.1,?_⟩
  simp only [add,hx.1,hy.1,Bool.true_and,if_true]
  have := hx.2
  have := hy.2
  omega

theorem Within.minus {x y : I} {a b : ℤ} (hx : Within x a) (hy : Within y b) :
    Within (sub x y) (a+b) := hx.plus hy.negate

theorem Within.nscale {x : I} {a : ℤ} (hx : Within x a) (n : ℕ) :
    Within (scale x n) (a*n) := by
  refine ⟨I.valid_of_contains (I.contains_scale (lower_ok hx.1) n),?_⟩
  simp only [scale,hx.1,if_true,←neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right hx.2.1 (by omega),
    mul_le_mul_of_nonneg_right hx.2.2 (by omega)⟩

theorem Within.zscale {x : I} {a : ℤ} (hx : Within x a) (n : ℤ) :
    Within (signedScale x n) (a*|n|) := by
  unfold signedScale
  split
  · rename_i h
    simpa only [Int.toNat_of_nonneg h,abs_of_nonneg h] using hx.nscale n.toNat
  · simpa only [Int.natCast_natAbs] using (hx.nscale n.natAbs).negate

theorem Within.over {x : I} {a b : ℤ} (hx : Within x a) {d : ℕ} (hd : 0 < d) (H : a ≤ b*d) :
    Within (overNat x d) b := by
  refine ⟨I.valid_of_contains (I.contains_overNat (lower_ok hx.1) hd),?_⟩
  simp only [overNat,hx.1,decide_eq_true hd,Bool.true_and,if_true]
  exact ⟨lower_div (by omega) ((neg_le_neg H).trans hx.2.1),upper_ceil (by omega) (hx.2.2.trans H)⟩

theorem Within.over_same {x : I} {a : ℤ} (hx : Within x a) {d : ℕ} (hd : 0 < d) :
    Within (overNat x d) a :=
  hx.over hd (le_mul_of_one_le_right hx.nonneg (by omega))

theorem Within.times {x y : I} {a b c : ℤ} (hx : Within x a) (hy : Within y b)
    (H : a*b ≤ c*unit) : Within (mul x y) c := by
  have aux {u v : ℤ} (p : |u| ≤ a) (q : |v| ≤ b) :
      -(c*unit) ≤ u*v ∧ u*v ≤ c*unit := by
    rw [← abs_le,abs_mul]
    exact (mul_le_mul p q (abs_nonneg _) hx.nonneg).trans H
  have a1 := aux hx.lo hy.lo
  have a2 := aux hx.lo hy.hi
  have a3 := aux hx.hi hy.lo
  have a4 := aux hx.hi hy.hi
  refine ⟨ok_mul hx.1 hy.1,?_⟩
  simp only [mul,hx.1,hy.1,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false]
  apply And.intro
  · apply lower_div unitP
    split_ifs <;> dsimp only <;> omega
  · apply upper_ceil unitP
    split_ifs <;> dsimp only <;> omega

theorem Within.product {x y : I} {a b : ℤ} (hx : Within x (a*unit)) (hy : Within y (b*unit)) :
    Within (mul x y) (a*b*unit) := hx.times hy (by ring_nf; exact le_rfl)

theorem within_recip {x : I} (hx : ok x = true) (hp : 0 < x.lo) {b : ℤ}
    (H : unit^2 ≤ b*x.lo) : Within (recipPos x) b := by
  have hh : x.lo ≤ x.hi := of_decide_eq_true hx
  have hp' : 0 ≤ b := nonneg_of_mul_nonneg_left ((sq_nonneg unit).trans H) hp
  refine ⟨ok_recip hx hp,?_⟩
  simp only [recipPos,hx,decide_eq_true hp,Bool.true_and,if_true]
  exact ⟨(neg_nonpos.mpr hp').trans (Int.ediv_nonneg (sq_nonneg _) (by omega)),upper_ceil hp H⟩

theorem within_rat {a b c : ℤ} (hb : 0 < b) (ha : 0 ≤ a) (h : a*unit ≤ c*b) :
    Within (rat a b) c := by
  have p := mul_nonneg ha unitP.le
  have pc := nonneg_of_mul_nonneg_left (p.trans h) hb
  refine ⟨I.valid_of_contains (I.contains_rat a b hb),?_⟩
  simp only [rat,if_pos hb]
  exact ⟨(neg_nonpos.mpr pc).trans (Int.ediv_nonneg p hb.le),upper_ceil hb h⟩

end TrackGrams
