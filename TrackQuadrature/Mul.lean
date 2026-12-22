module
public import TrackQuadrature.Signed
import all TrackQuadrature.Signed
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


/-- Primitive select without a conditional in the reduction DAG. -/
def larger (a b : ℕ) := a + (b-a)
theorem larger_cast (a b : ℕ) : (larger a b:ℤ) = max (a:ℤ) (b:ℤ) := by
  unfold larger
  omega

namespace A

def raw (x y : A) : A :=
  ⟨⟨x.l.pos*y.l.pos + x.h.neg*y.h.neg,larger (x.h.pos*y.l.neg) (x.l.neg*y.h.pos)⟩,
   ⟨larger (x.h.pos*y.h.pos) (x.l.neg*y.l.neg),x.l.pos*y.h.neg + x.h.neg*y.l.pos⟩⟩

def times (x y : A) : A :=
  let p := raw x y
  ⟨p.l.lower U,p.h.upper U⟩

/-- Specialized positive factor for the repeated mass-cosine dot products. -/
def mass (a : B) (x : A) : A :=
  ⟨⟨a.l*x.l.pos/U,ceil (a.h*x.l.neg) U⟩,
   ⟨ceil (a.h*x.h.pos) U,a.l*x.h.neg/U⟩⟩

private def L (a b c d : ℤ) :=
  max a 0 * max c 0 + max (-b) 0 * max (-d) 0 -
    max (max b 0 * max (-c) 0) (max (-a) 0 * max d 0)
private def H (a b c d : ℤ) :=
  max (max b 0 * max d 0) (max (-a) 0 * max (-c) 0) -
    (max a 0 * max (-d) 0 + max (-b) 0 * max c 0)

private theorem raw_l (a b : A) : (raw a b).l.val = L a.l.val a.h.val b.l.val b.h.val := by
  simp only [raw,L,D.val,larger_cast,Int.natCast_mul,Int.natCast_add,D.pos_val,D.neg_val]
private theorem raw_h (a b : A) : (raw a b).h.val = H a.l.val a.h.val b.l.val b.h.val := by
  simp only [raw,H,D.val,larger_cast,Int.natCast_mul,Int.natCast_add,D.pos_val,D.neg_val]

private theorem raw_eq (a b c d : ℤ) (ha : a ≤ b) (hc : c ≤ d) :
    (L a b c d,H a b c d) = if a >= 0 then
    if c >= 0 then (a*c,b*d)
    else if d <= 0 then (b*c,a*d)
    else (b*c,b*d)
  else if b <= 0 then
    if c >= 0 then (a*d,b*c)
    else if d <= 0 then (b*d,a*c)
    else (a*d,a*c)
  else if c >= 0 then (a*d,b*d)
  else if d <= 0 then (b*c,a*c)
  else (min (a*d) (b*c), max (a*c) (b*d)) := by
  have p (x : ℤ) (h : 0 ≤ x) : max x 0 = x ∧ max (-x) 0 = 0 :=
    ⟨max_eq_left h,max_eq_right (by omega)⟩
  have q (x : ℤ) (h : x ≤ 0) : max x 0 = 0 ∧ max (-x) 0 = -x :=
    ⟨max_eq_right h,max_eq_left (by omega)⟩
  by_cases a0 : 0 ≤ a
  · have b0 := a0.trans ha
    by_cases c0 : 0 ≤ c
    · have d0 := c0.trans hc
      simp [L,H,a0,c0,p b b0,p d d0,max_eq_left (mul_nonneg b0 d0)]
    · by_cases d0 : d ≤ 0
      · simp [L,H,a0,c0,d0,p b b0,q c (le_of_not_ge c0),
          max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b0 (le_of_not_ge c0)))]
      · simp [L,H,a0,c0,d0,p b b0,q c (le_of_not_ge c0),p d (le_of_not_ge d0),
          max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b0 (le_of_not_ge c0))),
          max_eq_left (mul_nonneg b0 (le_of_not_ge d0))]
  · have an := le_of_not_ge a0
    by_cases b0 : b ≤ 0
    · by_cases c0 : 0 ≤ c
      · have d0 := c0.trans hc
        simp [L,H,a0,b0,c0,q a an,p d d0,max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg an d0))]
      · have cn := le_of_not_ge c0
        by_cases d0 : d ≤ 0
        · simp [L,H,a0,b0,c0,d0,q a an,q c cn,
            max_eq_right (mul_nonneg_of_nonpos_of_nonpos an cn)]
        · have dp := le_of_not_ge d0
          simp [L,H,a0,b0,c0,d0,q a an,q c cn,p d dp,
            max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg an dp)),
            max_eq_right (mul_nonneg_of_nonpos_of_nonpos an cn)]
    · have bp := le_of_not_ge b0
      by_cases c0 : 0 ≤ c
      · have d0 := c0.trans hc
        simp [L,H,a0,b0,c0,q a an,p b bp,p d d0,
          max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg an d0)),max_eq_left (mul_nonneg bp d0)]
      · have cn := le_of_not_ge c0
        by_cases d0 : d ≤ 0
        · simp [L,H,a0,b0,c0,d0,q a an,p b bp,q c cn,
            max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp cn)),max_eq_right (mul_nonneg_of_nonpos_of_nonpos an cn)]
        · have dp := le_of_not_ge d0
          simp [L,H,a0,b0,c0,d0,q a an,p b bp,q c cn,p d dp,max_comm]

namespace R
variable {a b : A} {x y : I}

theorem times (hx : R a x) (hy : R b y) : R (a.times b) (mul x y) := by
  have he : mul x y = ⟨L x.lo x.hi y.lo y.hi / unit,ceilDiv (H x.lo x.hi y.lo y.hi) unit⟩ := by
    simp only [mul,hx.good,hy.good,Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    rw [←raw_eq _ _ _ _ (valid hx.good) (valid hy.good)]
  refine ⟨validMul hx.good hy.good,?_,?_⟩ <;>
    simp only [A.times,he,D.lower_val,D.upper_val,castU,raw_l,raw_h,hx.lo,hx.hi,hy.lo,hy.hi]

theorem mass {m : B} (hm : B.R m x) (hy : R b y) : R (A.mass m b) (mul x y) := by
  have mkv (p n : ℕ) : (D.mk p n).val = (p:ℤ)-n := rfl
  have hx := hm.pos.nn
  have he := valid hy.good
  refine ⟨validMul hm.good hy.good,?_,?_⟩
  all_goals
    simp only [A.mass]
    rw [mkv]
    simp only [Int.natCast_ediv,ceil_cast,Int.natCast_mul,castU,hm.lo,hm.hi,
      D.pos_val,D.neg_val,hy.lo,hy.hi,mul,hm.good,hy.good,Bool.and_self,Bool.not_true,
      Bool.false_eq_true,if_false,hx,if_true]
    by_cases h : 0 ≤ y.lo
    · have hh := h.trans he
      simp [h,hh,ceilDiv]
    · have hl := le_of_not_ge h
      by_cases k : y.hi ≤ 0
      · simp [h,k,ceilDiv,max_eq_right hl,max_eq_left (neg_nonneg.mpr hl)]
      · have hh := le_of_not_ge k
        simp [h,k,ceilDiv,max_eq_right hl,max_eq_left hh,max_eq_left (neg_nonneg.mpr hl),
          max_eq_right (neg_nonpos.mpr hh)]
end R
end A
end TrackQuadrature
