module
public import TrackTint.Radix
import all TrackTint.Radix
public import TrackPower.Ball
import all TrackPower.Ball
@[expose] public section


/-!
A rigorous error bound for replacing individual 260-bit ball products
by one packed integer inner product. The coefficients have 64 fractional
bits. Each product corresponds to either one or two original atoms.
-/
namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat.Enclosure TrackPower TrackStability Finset

def F : ℕ := 2^346
def G : ℕ := 2^196
def Q : ℕ := 2^282
def H : ℕ := 2^132
def tol : ℕ := 2^210
def prodErr : ℤ := (4*(A:ℤ)+4)*(Q:ℤ) + 6

structure RealFit (m : ℕ) (x : Box) (a : ℤ) : Prop where
  count : m ≤ 2
  err : 0 ≤ x.err
  size : |a| ≤ 2*(A:ℤ)
  delta : |(m:ℤ)*x.mid-a*(F:ℤ)| + (m:ℤ)*x.err ≤ 2*(F:ℤ)

structure ImagFit (y : Box) (b : ℤ) : Prop where
  err : 0 ≤ y.err
  size : |b| ≤ (A:ℤ)
  delta : |y.mid-b*(G:ℤ)| + y.err ≤ (G:ℤ)

structure Approx (v : Box) (z : ℤ) : Prop where
  err : 0 ≤ v.err
  delta : |v.mid-z*(H:ℤ)| + v.err ≤ (tol:ℤ)

private theorem triangle {x y e t s : ℤ} (h : |x-y|+e ≤ t) (hy : |y| ≤ s) :
    |x|+e ≤ t+s := by
  have ha := abs_add_le (x-y) y
  rw [sub_add_cancel] at ha
  omega

private theorem abs_div (m a d c : ℤ) (hm : 0 ≤ m) (hd : 0 < d) :
    |m*(a/d)-c| * d ≤ |m*a-c*d| + m*d := by
  have hu : |a/d*d-a| ≤ d := by
    have hu := Int.ediv_mul_le a hd.ne'
    have hl := Int.lt_ediv_add_one_mul_self a hd
    rw [add_mul,one_mul] at hl
    rw [abs_of_nonpos (by omega)]
    omega
  calc
    _ = |(m*(a/d)-c)*d| := by rw [abs_mul,abs_of_pos hd]
    _ = |m*a-c*d + m*(a/d*d-a)| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le ..).trans
      rw [abs_mul m,abs_of_nonneg hm]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hu hm)

theorem round_div {m a b d c t : ℤ} (hm : 0 ≤ m) (hd : 0 < d)
    (h : |m*a-c*d| + m*b ≤ t*d) :
    |m*(a/d)-c| + m*(b/d+2) ≤ t + 3*m := by
  apply le_of_mul_le_mul_right _ hd
  have ha := abs_div m a d c hm hd
  have hb := mul_le_mul_of_nonneg_left (Int.ediv_mul_le b hd.ne') hm
  linarith only [ha,hb,h]

private theorem raw_product {m : ℕ} {a b : ℤ} {x y : Box}
    (hx : RealFit m x a) (hy : ImagFit y b) :
    |(m:ℤ)*x.mid*y.mid - a*b*(Q:ℤ)*D| +
      (m:ℤ)*(mag x.mid*y.err+x.err*y.size) ≤ (4*(A:ℤ)+4)*(Q:ℤ)*D := by
  have hm : 0 ≤ (m:ℤ) := Int.natCast_nonneg _
  have hx0 := mul_nonneg hm hx.err
  have ha : |a*(F:ℤ)| ≤ 2*(A:ℤ)*F := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg F)]
    exact mul_le_mul_of_nonneg_right hx.size (Int.natCast_nonneg _)
  have hb : |b*(G:ℤ)| ≤ (A:ℤ)*G := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg G)]
    exact mul_le_mul_of_nonneg_right hy.size (Int.natCast_nonneg _)
  have hcx : |(m:ℤ)*x.mid| ≤ (2*(A:ℤ)+2)*F := by
    rw [add_mul]
    exact (le_add_of_nonneg_right hx0).trans ((triangle hx.delta ha).trans_eq (add_comm _ _))
  have hcy : y.size ≤ ((A:ℤ)+1)*G := by
    rw [Box.size,mag_abs,add_mul,one_mul]
    exact (triangle hy.delta hb).trans_eq (add_comm _ _)
  have hh : |b*(G:ℤ)| ≤ ((A:ℤ)+1)*G := by
    rw [add_mul,one_mul]
    exact hb.trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have hg : (Q:ℤ)*D = (F:ℤ)*G := by decide +kernel
  have hp :
      |(m:ℤ)*x.mid*y.mid-a*b*(Q:ℤ)*D| ≤
      |(m:ℤ)*x.mid| * |y.mid-b*(G:ℤ)| + |(m:ℤ)*x.mid-a*(F:ℤ)| * |b*(G:ℤ)| := by
    rw [mul_assoc (a*b),hg,
      show (m:ℤ)*x.mid*y.mid-a*b*((F:ℤ)*G) =
        (m:ℤ)*x.mid*(y.mid-b*(G:ℤ)) + ((m:ℤ)*x.mid-a*(F:ℤ))*(b*(G:ℤ)) by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul,abs_mul ((m:ℤ)*x.mid-a*(F:ℤ))])
  calc
    _ ≤ |(m:ℤ)*x.mid| * (|y.mid-b*(G:ℤ)|+y.err) +
        (|(m:ℤ)*x.mid-a*(F:ℤ)| * |b*(G:ℤ)| + ((m:ℤ)*x.err)*y.size) := by
      refine (add_le_add hp (le_refl _)).trans_eq ?_
      rw [mag_abs,abs_mul (m:ℤ),abs_of_nonneg hm]
      ring
    _ ≤ (2*(A:ℤ)+2)*F*G +
        (|(m:ℤ)*x.mid-a*(F:ℤ)| + (m:ℤ)*x.err)*(((A:ℤ)+1)*G) := by
      rw [add_mul (|_|)]
      refine add_le_add (mul_le_mul hcx hy.delta (add_nonneg (abs_nonneg _) hy.err)
        (by positivity)) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hcy hx0)
    _ ≤ (2*(A:ℤ)+2)*F*G + 2*(F:ℤ)*(((A:ℤ)+1)*G) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hx.delta (by positivity))
    _ = _ := by rw [mul_assoc (4*(A:ℤ)+4),hg]; ring

theorem product {m : ℕ} {a b : ℤ} {x y : Box}
    (hx : RealFit m x a) (hy : ImagFit y b) :
    0 ≤ (m:ℤ)*(x*y).err ∧
    |(m:ℤ)*(x*y).mid - a*b*(Q:ℤ)| + (m:ℤ)*(x*y).err ≤ prodErr := by
  have hm : 0 ≤ (m:ℤ) := Int.natCast_nonneg _
  have hd : 0 < D := by decide +kernel
  constructor
  · have hc : 0 ≤ mag x.mid := by rw [mag_abs]; exact abs_nonneg _
    have hs : 0 ≤ y.size := by
      rw [Box.size,mag_abs]
      exact add_nonneg (abs_nonneg _) hy.err
    exact mul_nonneg hm (add_nonneg
      (Int.ediv_nonneg (add_nonneg (mul_nonneg hc hy.err) (mul_nonneg hx.err hs)) hd.le)
      (by decide +kernel : (0:ℤ) ≤ 2))
  · have ht := raw_product hx hy
    rw [mul_assoc (m:ℤ) x.mid y.mid] at ht
    apply (round_div hm hd ht).trans
    unfold prodErr
    have := hx.count
    omega

theorem aggregate {u v : ℕ → ℤ} {z : ℤ} {a : ℕ → ℤ} {x : Box}
    (hm : ∀ i < M, 0 ≤ v i ∧ |u i-a i*(Q:ℤ)|+v i ≤ prodErr)
    (hz : z = ∑ i ∈ range M, a i)
    (hc : x.mid = (∑ i ∈ range M, u i) / 2^150)
    (he : x.err = (∑ i ∈ range M, v i) / 2^150 + 2) :
    Approx x z := by
  have hp : (0:ℤ) < 2^150 := by decide +kernel
  constructor
  · rw [he]
    exact add_nonneg (Int.ediv_nonneg
      (sum_nonneg (fun i hi => (hm i (mem_range.mp hi)).1)) hp.le) (by decide +kernel)
  · have hr :
        |(∑ i ∈ range M, u i) - z*(H:ℤ)*2^150| + (∑ i ∈ range M, v i)
          ≤ ((tol:ℤ)-3)*2^150 := by
      rw [mul_assoc z,show (H:ℤ)*2^150 = (Q:ℤ) by decide +kernel,hz,sum_mul,← sum_sub_distrib]
      refine (add_le_add (abs_sum_le_sum_abs ..) (le_refl _)).trans ?_
      rw [← sum_add_distrib]
      apply (sum_le_sum (g:=fun _ => prodErr) (fun i hi => (hm i (mem_range.mp hi)).2)).trans
      rw [sum_const,card_range,nsmul_eq_mul]
      decide
    rw [hc,he]
    have ht := round_div (m:=1) (a:=∑ i ∈ range M, u i) (b:=∑ i ∈ range M, v i)
      (c:=z*(H:ℤ)) (t:=(tol:ℤ)-3) (by decide +kernel) hp (by simpa only [one_mul] using hr)
    simpa only [one_mul,mul_one,sub_add_cancel] using ht

end TrackTint
