module
public import ThreeSat.Binary.Pair
import all ThreeSat.Binary.Pair
@[expose] public section


/-! Continuity of the socket charge in the incoming probability.
The observation alphabet and the channel do not enter the bound. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

open ThreeSat.Path

theorem log_cost {x : ℝ} (h : 0 < x) : -log x ≤ x⁻¹ := by
  rw [← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr h)).trans (sub_le_self _ zero_le_one)

theorem log_root {x : ℝ} (h : 0 < x) : -log x ≤ 2/√x := by
  have he := log_cost (sqrt_pos.mpr h)
  rw [log_sqrt h.le] at he
  rw [div_eq_mul_inv]
  linarith only [he]

def prob (t p : Rate) := (edge true t p).atom .A

theorem prob_range (t p : Rate) : Valid (prob t p) := ⟨Law.atom_nn _ _,Law.atom_le _ _⟩

theorem prob_change (t p q : Rate) :
    |prob t p - prob t q| ≤ |p.val-q.val| *t.val*invGap t := by
  have hp := gap_pos t p
  have hq := gap_pos t q
  have ht := sub_pos.mpr t.2.2
  have he : prob t p - prob t q =
      (q.val-p.val)*t.val*((1-t.val)/(gap t p*gap t q)) := by
    change (edge true t p).atom (out true) - (edge true t q).atom (out true) = _
    rw [out_atom,out_atom]
    field_simp
    unfold gap; ring
  have hh (x : Rate) : 1-t.val ≤ gap t x :=
    sub_le_sub_left (mul_le_of_le_one_right t.2.1 x.2.2.le) _
  rw [he,abs_mul,abs_mul,abs_of_nonneg t.2.1,abs_sub_comm q.val,
    abs_of_pos (div_pos ht (mul_pos hp hq))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) t.2.1)
  rw [invGap,← one_div,div_le_div_iff₀ (mul_pos hp hq) ht,one_mul]
  exact mul_le_mul (hh _) (hh _) ht.le hp.le

namespace Box
variable (A : Box Ω)

theorem price_eq (p : Rate) :
    A.price p = prob A.x p * (A.K true).KL A.ref + (1-prob A.x p) * (A.K false).KL A.ref := by
  change _ = (edge true A.x p).atom (out true) * _ + (1 - (edge true A.x p).atom (out true))*_
  rw [price,edge_E,out_atom]
  simp [Survey.incoming,into,out]
  have hg := gap_pos A.x p
  field_simp
  unfold gap; ring

theorem price_change (p q : Rate) :
    |A.price p - A.price q| ≤ 3 * √|p.val-q.val| * invGap A.x := by
  let a := (A.K true).KL A.ref
  let b := (A.K false).KL A.ref
  let h := |p.val-q.val|
  let d := |prob A.x p - prob A.x q|
  have hu := sub_pos.mpr A.x.2.2
  have hv := prob_change A.x p q
  have hn : Valid h := ok_dist (rate_valid _) (rate_valid _)
  have he : Valid d := ok_dist (prob_range _ _) (prob_range _ _)
  have hi := ip A.x
  have hxt : A.x.val * |a| ≤ 1 := by
    rcases A.x.2.1.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; exact zero_le_one
    have hh := A.kl_bounds (b := true) (by rwa [prior,coin_atom (rate_valid _),if_pos rfl])
    rw [prior,coin_atom (rate_valid _),if_pos rfl] at hh
    rw [abs_of_nonneg (show 0 ≤ a from hh.1)]
    exact (mul_le_mul_of_nonneg_left (hh.2.trans (log_cost hz)) hz.le).trans_eq
      (mul_inv_cancel₀ hz.ne')
  have ha : d * |a| ≤ √h * invGap A.x := by
    refine (mul_le_mul_of_nonneg_right hv (abs_nonneg a)).trans ?_
    change h*A.x.val*invGap A.x*|a| ≤ _
    rw [show h*A.x.val*invGap A.x*|a| = h*(A.x.val*|a|)*invGap A.x by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hn.1 hxt).trans
      (le_sqrt_of_sq_le (pow_le_of_le_one hn.1 hn.2 (by decide)))) hi.le
  have hb : d * |b| ≤ 2*√h * invGap A.x := by
    have hh := A.kl_bounds (b := false) (by rwa [prior,coin_atom (rate_valid _),if_neg (by decide)])
    rw [prior,coin_atom (rate_valid _),if_neg (by decide)] at hh
    rw [abs_of_nonneg (show 0 ≤ b from hh.1)]
    have hd : d^2 ≤ h*invGap A.x :=
      (pow_le_of_le_one he.1 he.2 (by decide)).trans
        (hv.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn.1 A.x.2.2.le) hi.le))
    refine (mul_le_mul (le_sqrt_of_sq_le hd) (hh.2.trans (log_root hu)) hh.1
      (sqrt_nonneg _)).trans_eq ?_
    rw [invGap,sqrt_mul hn.1,sqrt_inv]
    have hs := sqrt_pos.mpr hu
    field_simp
    rw [sq_sqrt hu.le]
  rw [price_eq,price_eq]
  have hφ : A.price p - A.price q = (prob A.x p - prob A.x q)*(a-b) := by
    rw [price_eq,price_eq]; unfold a b; ring
  rw [price_eq,price_eq] at hφ
  rw [hφ,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) he.1).trans ?_
  change d * (|a|+|b|) ≤ 3*√h*invGap A.x
  linarith only [ha,hb]

end Box
end ThreeSat.Binary
