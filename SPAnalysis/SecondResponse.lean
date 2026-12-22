module
public import SPAnalysis.ResponseSeries
import all SPAnalysis.ResponseSeries
@[expose] public section


noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace SurveyPropagation.Response

/-- The polynomial left after removing the first two terms of (q+x)^r. -/
private def remainder : ℕ → ℝ → ℝ → ℝ
  | 0,_,_ => 0
  | r+1,q,x => (q+x)*remainder r q x+(r:ℝ)*q^(r-1)

@[fun_prop] private theorem continuous_remainder (r : ℕ) (q : ℝ) : Continuous (remainder r q) := by
  induction r with
  | zero => exact continuous_const
  | succ r h => exact ((continuous_const.add continuous_id).mul h).add continuous_const

private theorem expansion (r : ℕ) (q x : ℝ) :
    (q+x)^r=q^r+(r:ℝ)*q^(r-1)*x+x^2*remainder r q x := by
  induction r with
  | zero => simp [remainder]
  | succ r ih =>
    rw [pow_succ,ih,remainder,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    cases r with
    | zero => norm_num; ring
    | succ r => simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]; ring

private theorem remainder_zero (r : ℕ) (q : ℝ) :
    remainder r q 0 = (r:ℝ)*((r-1:ℕ):ℝ)/2*q^(r-2) := by
  induction r with
  | zero => norm_num [remainder]
  | succ r ih =>
    rw [remainder,ih,add_zero]
    rcases r with _|_|r
    · norm_num
    · norm_num
    · simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

private def quotient (r : ℕ) (q c s t : ℝ) : ℝ :=
  (r:ℝ)*q^(r-1)*c*s/(1-s*t)+(c/(1-s*t))^2*remainder r q (t*(c/(1-s*t)))

private theorem continuous_quotient (r : ℕ) (q c s : ℝ) : ContinuousAt (quotient r q c s) 0 := by
  unfold quotient
  fun_prop (disch := first | norm_num | exact (continuous_remainder r q).continuousAt)

private theorem rational_expansion (r : ℕ) (q c s t : ℝ) (d : 1-s*t ≠ 0) :
    (q+t*(c/(1-s*t)))^r=q^r+(r:ℝ)*q^(r-1)*c*t+t^2*quotient r q c s t := by
  rw [expansion]
  unfold quotient
  have l : t*(c/(1-s*t)) = c*t+t^2*(c*s/(1-s*t)) := by
    simp only [div_eq_mul_inv]
    linear_combination (t*c)*(mul_inv_cancel₀ d)
  linear_combination (r:ℝ)*q^(r-1)*l

/-- Extract the quadratic coefficient from the actual real series and a
continuous second divided difference. The factor bound controls the tail. -/
private theorem extract (B : ℕ → ℝ) (hb : ∀ n, |B n| ≤ 2) (C : ℝ) (D : ℝ → ℝ)
    (hd : ContinuousAt D 0)
    (hs : ∀ p : Message, HasSum (fun n => B n*(p:ℝ)^n) (C+B 1*(p:ℝ)+(p:ℝ)^2*D p)) :
    B 2 = D 0 := by
  let z : Message := ⟨0,by norm_num,by norm_num⟩
  have bc : B 0=C := by
    have h := (hs z).tsum_eq
    rw [tsum_eq_single 0 (fun j hj => by simp [z,zero_pow hj])] at h
    simpa [z] using h
  let x (n : ℕ) := (1/2:ℝ)^(n+1)
  have xp (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have xu (n : ℕ) : x n ≤ 1/2 := by
    exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega : 1 ≤ n+1)).trans_eq (pow_one _)
  have lim : Tendsto x atTop (𝓝 0) := by
    simpa [x,pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/2:ℝ)
  have est (n : ℕ) : |B 2-D (x n)| ≤ 4*x n := by
    let p : Message := ⟨x n,(xp n).le,(xu n).trans_lt (by norm_num)⟩
    let a (j : ℕ) := B j*(x n)^j
    have exactSum := (hs p)
    have sm : Summable a := exactSum.summable
    have e := sm.sum_add_tsum_nat_add 3
    rw [show (∑' j, a j) = C+B 1*x n+(x n)^2*D (x n) from exactSum.tsum_eq] at e
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at e
    dsimp only [a] at e
    simp only [bc,pow_one,pow_zero,mul_one,zero_add] at e
    have geo := hasSum_geometric_of_lt_one (xp n).le p.2.2
    have bound (j : ℕ) : |a (j+3)| ≤ (2*(x n)^3)*(x n)^j := by
      dsimp only [a]; rw [abs_mul,abs_of_nonneg (pow_nonneg (xp n).le _),pow_add]
      calc _ ≤ 2*((x n)^j*(x n)^3) := mul_le_mul_of_nonneg_right (hb _) (by positivity)
           _ = _ := by ring
    have st := (summable_nat_add_iff 3).mpr sm
    have raw := st.abs.tsum_le_tsum bound (geo.summable.mul_left _)
    rw [tsum_mul_left,geo.tsum_eq] at raw
    have norm := norm_tsum_le_tsum_norm (f := fun j => a (j+3)) (by simpa only [Real.norm_eq_abs] using st.abs)
    simp only [Real.norm_eq_abs] at norm
    have den : (1-x n)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith only [xu n]) (by norm_num)).mpr (by linarith only [xu n])
    have four := (norm.trans raw).trans (mul_le_mul_of_nonneg_left den (by positivity))
    have val : (x n)^2*(B 2-D (x n))= -(∑' j, a (j+3)) := by linarith only [e]
    have hv := congrArg abs val
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)] at hv
    apply le_of_mul_le_mul_left (a := (x n)^2) _ (sq_pos_of_pos (xp n))
    linarith only [hv,four]
  have left : Tendsto (fun n => |B 2-D (x n)|) atTop (𝓝 |B 2-D 0|) := (tendsto_const_nhds.sub (hd.tendsto.comp lim)).abs
  have right := lim.const_mul 4
  rw [mul_zero] at right
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' left right est))

private def diag (r : ℕ) (q c s : ℝ) : ℝ :=
  (r:ℝ)*q^(r-1)*c*s+(r:ℝ)*((r-1:ℕ):ℝ)/2*q^(r-2)*c^2

private theorem coefficient_two {r : ℕ} {q s w : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (s0 : 0 ≤ s) (s1 : s < 1) (sum : q+s+w=1)
    {B : ℕ → ℝ} (hb : ∀ h, |B h| ≤ 2) (first : B 1=(r:ℝ)*q^(r-1)*w*(1-q))
    (ev : ∀ p : Message, HasSum (fun h => B h*(p:ℝ)^h)
      (((q+w*(p:ℝ))/(1-s*(p:ℝ)))^r+(q*(1-(p:ℝ))/(1-q*(p:ℝ)))^r)) :
    B 2 = diag r q ((1-q)*(q+w)) s+diag r q (-q*(1-q)) q := by
  let C := (1-q)*(q+w)
  let E := -q*(1-q)
  have vals (p : Message) (a : ℝ) (a0 : 0 ≤ a) (a1 : a < 1) : 1-a*(p:ℝ) ≠ 0 := by
    have h := mul_le_of_le_one_right a0 p.2.2.le
    linarith only [h,a1]
  have form (p : Message) : HasSum (fun h => B h*(p:ℝ)^h)
      (2*q^r+B 1*(p:ℝ)+(p:ℝ)^2*(quotient r q C s p+quotient r q E q p)) := by
    have ps := vals p s s0 s1
    have pq := vals p q q0 q1
    have pos : (q+w*(p:ℝ))/(1-s*(p:ℝ))=q+(p:ℝ)*(C/(1-s*(p:ℝ))) := by
      apply (div_eq_iff ps).2
      dsimp only [C]
      have id := div_mul_cancel₀ ((1-q)*(q+w)) ps
      linear_combination (p:ℝ)*q*sum - (p:ℝ)*id
    have neg : q*(1-(p:ℝ))/(1-q*(p:ℝ))=q+(p:ℝ)*(E/(1-q*(p:ℝ))) := by
      apply (div_eq_iff pq).2
      dsimp only [E]
      linear_combination -(p:ℝ)*(div_mul_cancel₀ (-q*(1-q)) pq)
    have h := ev p
    rw [pos,neg,rational_expansion _ _ _ _ _ ps,rational_expansion _ _ _ _ _ pq] at h
    convert h using 1
    rw [first]; dsimp only [C,E]; ring
  have value := extract B hb (2*q^r) (fun t => quotient r q C s t+quotient r q E q t)
    ((continuous_quotient r q C s).add (continuous_quotient r q E q)) form
  simpa [quotient,diag,remainder_zero,C,E,mul_comm,mul_left_comm,mul_assoc] using value

private theorem bern (r : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (r:ℝ)*q^(r-1)*(1-q) ≤ 1 := by
  have c : (r:ℝ)*q^(r-1) ≤ ∑ j ∈ Finset.range r, q^j := by
    calc
      _ = ∑ _ ∈ Finset.range r, q^(r-1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one q0 q1 (by
        have h := Finset.mem_range.mp hj; omega)
  have up := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr q1)
  rw [geom_sum_mul_neg] at up
  exact up.trans (sub_le_self _ (pow_nonneg q0 _))

private def baseline (r : ℕ) (q : ℝ) : ℝ := q^r*(1-q)*((r:ℝ)*(1-q)-q)
private def correction (r : ℕ) (q w : ℝ) : ℝ :=
  q^(r-1)*(1-q)*(1-2*q-w)+((r-1:ℕ):ℝ)/2*q^(r-2)*(1-q)^2*(2*q+w)

private theorem baseline_bound (r : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    |baseline r q| ≤ 1/4 := by
  let u := (r:ℝ)*q^r*(1-q)^2
  let v := q^r*q*(1-q)
  have u0 : 0 ≤ u := by dsimp only [u]; positivity
  have v0 : 0 ≤ v := mul_nonneg (mul_nonneg (pow_nonneg q0 _) q0) (sub_nonneg.mpr q1)
  have lo := mul_nonneg q0 (sub_nonneg.mpr q1)
  have u1 : u ≤ q*(1-q) := by
    cases r with
    | zero => simpa [u] using lo
    | succ n =>
      have b := mul_le_mul_of_nonneg_right (bern (n+1) q0 q1) lo
      dsimp [u]; simp only [Nat.add_sub_cancel,one_mul] at b
      rw [pow_succ]; linarith only [b]
  have v1 : v ≤ q*(1-q) := by
    dsimp [v]; rw [mul_assoc]; exact mul_le_of_le_one_left lo (pow_le_one₀ q0 q1)
  have h : q*(1-q) ≤ 1/4 := by nlinarith only [sq_nonneg (q-1/2)]
  rw [show baseline r q = u-v by unfold baseline u v; ring]
  exact abs_le.mpr ⟨by linarith only [h,u0,v1],by linarith only [h,v0,u1]⟩

private theorem correction_bound (r : ℕ) {q w : ℝ} (q0 : 0 ≤ q) (w0 : 0 ≤ w) (sum : q+w ≤ 1) :
    |correction r q w| ≤ 2 := by
  have q1 : q ≤ 1 := by linarith only [w0,sum]
  have d0 := sub_nonneg.mpr q1
  have d1 := sub_le_self (1:ℝ) q0
  have e : |1-2*q-w| ≤ 1 := abs_le.mpr ⟨by linarith only [sum,q1],by linarith only [q0,w0]⟩
  have a : |q^(r-1)*(1-q)*(1-2*q-w)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg q0 _) d0)]
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ q0 q1) d0 d1) (abs_nonneg _) e
  have b := bern (r-1) q0 q1
  rw [show r-1-1=r-2 by omega] at b
  have be := mul_le_one₀ b d0 d1
  have b' : ((r-1:ℕ):ℝ)/2*q^(r-2)*(1-q)^2*(2*q+w) ≤ 1 := by
    have d : 0 ≤ ((r-1:ℕ):ℝ)*q^(r-2)*(1-q)*(1-q) := by positivity
    have h := mul_le_mul_of_nonneg_left (by linarith only [q1,sum] : 2*q+w ≤ 2) d
    linarith only [be,h]
  unfold correction
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (show 0 ≤ ((r-1:ℕ):ℝ)/2*q^(r-2)*(1-q)^2*(2*q+w) by positivity)]
  linarith only [a,b']

/-- The second insertion coefficient also exhibits cancellation between signs. -/
theorem insertion_two {r : ℕ} {q s w : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (s0 : 0 ≤ s) (s1 : s < 1) (w0 : 0 ≤ w) (sum : q+s+w=1)
    {B : ℕ → ℝ} (hb : ∀ h, |B h| ≤ 2) (first : B 1=(r:ℝ)*q^(r-1)*w*(1-q))
    (ev : ∀ p : Message, HasSum (fun h => B h*(p:ℝ)^h)
      (((q+w*(p:ℝ))/(1-s*(p:ℝ)))^r+(q*(1-(p:ℝ))/(1-q*(p:ℝ)))^r)) :
    |B 2| ≤ (r:ℝ)*(1/4+2*w) := by
  have eqn := coefficient_two q0 q1 s0 s1 sum hb first ev
  have id : B 2 = (r:ℝ)*(baseline r q+w*correction r q w) := by
    rw [eqn,show s=1-q-w by linarith only [sum]]
    unfold diag baseline correction
    rcases r with _|_|r <;> simp only [Nat.cast_zero,Nat.cast_succ,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_sub_one,zero_mul,zero_add,pow_zero,pow_succ] <;> ring
  rw [id,abs_mul,abs_of_nonneg (Nat.cast_nonneg r)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg w0,mul_comm 2]
  exact add_le_add (baseline_bound r q0 q1.le)
    (mul_le_mul_of_nonneg_left (correction_bound r q0 w0 (by linarith only [s0,sum])) w0)

end SurveyPropagation.Response
