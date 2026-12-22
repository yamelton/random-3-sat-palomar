module
public import TrackQuadrature.Basic
import all TrackQuadrature.Basic
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


/-- Integer bisection. The initial interval need only fit the remaining iteration budget. -/
private def bisect (n : ℕ) (_ : ℕ) (s : MProd ℕ ℕ) : ForInStep (MProd ℕ ℕ) :=
  if s.2 - s.1 ≤ 1 then .done s else
  let m := (s.1+s.2)/2
  if m*m ≤ n then .yield ⟨m,s.2⟩ else .yield ⟨s.1,m⟩

private theorem bisect_ok (n : ℕ) (ks : List ℕ) (a b : ℕ)
    (ha : a^2 ≤ n) (hb : n < b^2) (hw : b ≤ a + 2^ks.length) :
    let l := (forIn (m:=Id) ks (⟨a,b⟩ : MProd ℕ ℕ) (bisect n)).1
    l^2 ≤ n ∧ n < (l+1)^2 := by
  induction ks generalizing a b with
  | nil =>
    simp only [List.length_nil,pow_zero] at hw
    exact ⟨ha,hb.trans_le (Nat.pow_le_pow_left hw _)⟩
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases small : b-a ≤ 1
    · simp only [bisect,if_pos small]
      exact ⟨ha,hb.trans_le (Nat.pow_le_pow_left (by omega : b≤a+1) _)⟩
    rw [List.length_cons,pow_succ] at hw
    let m := (a+b)/2
    by_cases hm : m*m ≤ n
    · simp only [bisect,if_neg small,show (a+b)/2=m by rfl,if_pos hm]
      exact ih m b (by simpa only [sq] using hm) hb (by unfold m; omega)
    · simp only [bisect,if_neg small,show (a+b)/2=m by rfl,if_neg hm]
      exact ih a m ha (by rw [sq]; omega) (by unfold m; omega)

theorem sqrt_ok (n : ℕ) : (floorSqrt n)^2 ≤ n ∧ n < (floorSqrt n+1)^2 := by
  let r := 2^(n.log2/2+1)
  have he : floorSqrt n =
      (forIn (m:=Id) [:n.log2+3] (⟨0,r⟩ : MProd ℕ ℕ) (bisect n)).1 := rfl
  rw [he,Std.Legacy.Range.forIn_eq_forIn_range']
  apply bisect_ok
  · simp
  · unfold r
    rw [←pow_mul]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · simp only [List.length_range',zero_add]
    apply Nat.pow_le_pow_right (by decide)
    simp [Std.Legacy.Range.size]
    omega

private theorem sqrt_z (x : ℤ) (hx : 0 ≤ x) :
    let l : ℤ := floorSqrt x.toNat
    l^2 ≤ x ∧ x < (l+1)^2 := by
  have hh := sqrt_ok x.toNat
  have q : (floorSqrt x.toNat : ℤ)^2 ≤ (x.toNat:ℤ) ∧
      (x.toNat:ℤ) < ((floorSqrt x.toNat:ℤ)+1)^2 := by exact_mod_cast hh
  simpa only [Int.toNat_of_nonneg hx] using q

theorem sqrtI_ok {x : I} (hx : Pos x) : ok (sqrtI x) = true := by
  let l : ℤ := floorSqrt (x.lo*unit).toNat
  let r : ℤ := floorSqrt (x.hi*unit).toNat
  have hl : l^2 ≤ x.lo*unit := (sqrt_z _ (Int.mul_nonneg hx.nn up.le)).1
  have hr : x.hi*unit ≤ (r+1)^2 := (sqrt_z _ (Int.mul_nonneg hx.hi up.le)).2.le
  have h := le_of_sq_le_sq
    (hl.trans ((mul_le_mul_of_nonneg_right (valid hx.good) up.le).trans hr))
    (show 0 ≤ r+1 by unfold r; omega)
  simp only [sqrtI,hx.good,hx.nn,decide_true,Bool.and_self,if_true]
  change ok (if (decide (l^2 ≤ x.lo*unit) && decide (x.hi*unit ≤ (r+1)^2)) then
    ⟨l,r+1⟩ else invalid) = true
  simp [hl,hr,ok,h]

end TrackQuadrature
