module
public import TrackGrams.Arithmetic
import all TrackGrams.Arithmetic
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev RootState := MProd ℕ ℕ

def rootStep (n _ : ℕ) (s : RootState) : Id (ForInStep RootState) :=
  if s.snd-s.fst≤1 then .done ⟨s.fst,s.snd⟩ else
    let m := (s.fst+s.snd)/2
    if m*m≤n then .yield ⟨m,s.snd⟩ else .yield ⟨s.fst,m⟩

def rootPost (n x : ℕ) := x*x ≤ n ∧ n < (x+1)*(x+1)

theorem root_loop (n k i : ℕ) (l r : ℕ) (hl : l*l ≤ n) (hr : n < r*r)
    (w : r-l ≤ 2^k) :
    rootPost n (forIn (m:=Id) (List.range' i k) (⟨l,r⟩:RootState) (rootStep n)).fst := by
  have stop (u v : ℕ) (L : u*u ≤ n) (R : n < v*v) (gap : v-u ≤ 1) : rootPost n u :=
    ⟨L,R.trans_le (Nat.mul_le_mul (by omega) (by omega))⟩
  induction k generalizing i l r with
  | zero =>
    rw [List.range'_zero,List.forIn_nil]
    exact stop l r hl hr w
  | succ k ih =>
    rw [List.range'_succ,List.forIn_cons]
    by_cases close : r-l≤1
    · have E : rootStep n i ⟨l,r⟩ = .done ⟨l,r⟩ := by simp [rootStep,close]
      rw [E]
      exact stop l r hl hr close
    rw [pow_succ] at w
    let m := (l+r)/2
    by_cases h : m*m≤n
    · have E : rootStep n i ⟨l,r⟩ = .yield ⟨m,r⟩ := by simp [rootStep,close,←show m=(l+r)/2 from rfl,h]
      rw [E]
      exact ih (i+1) m r h hr (by omega)
    · have E : rootStep n i ⟨l,r⟩ = .yield ⟨l,m⟩ := by simp [rootStep,close,←show m=(l+r)/2 from rfl,h]
      rw [E]
      exact ih (i+1) l m hl (by omega) (by omega)

theorem root_spec (n : ℕ) : rootPost n (floorSqrt n) := by
  let r := 2 ^ (n.log2 / 2 + 1)
  have E : floorSqrt n =
      (forIn (m:=Id) [:n.log2+3] (⟨0,r⟩:RootState) (rootStep n)).fst := rfl
  rw [E,Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : n < r*r := by
    unfold r
    rw [←pow_add]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have w : r-0 ≤ 2^(n.log2+3) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa [Std.Legacy.Range.size] using root_loop n (n.log2+3) 0 0 r (by simp) hr w

theorem root_unique {n x : ℕ} (h : rootPost n x) : floorSqrt n = x := by
  obtain ⟨l,r⟩ := root_spec n
  by_cases lo : x < floorSqrt n
  · have := (Nat.mul_le_mul lo lo).trans l
    exact (h.2.not_ge this).elim
  by_cases hi : floorSqrt n < x
  · have := (Nat.mul_le_mul hi hi).trans h.1
    exact (r.not_ge this).elim
  omega

theorem root_mono {n m : ℕ} (h : n ≤ m) : floorSqrt n ≤ floorSqrt m := by
  by_contra g
  have k : floorSqrt m+1 ≤ floorSqrt n := by omega
  exact (root_spec m).2.not_ge ((Nat.mul_le_mul k k).trans ((root_spec n).1.trans h))

theorem sqrt_formula {x : I} (hx : ok x=true) (hp : 0 ≤ x.lo) :
    ok (sqrtI x)=true ∧ (sqrtI x).hi = (floorSqrt (x.hi*unit).toNat : ℤ)+1 := by
  have he : x.lo ≤ x.hi := of_decide_eq_true hx
  have hm := Int.mul_le_mul_of_nonneg_right he unitP.le
  have ln := mul_nonneg hp unitP.le
  have hn := ln.trans hm
  let l := floorSqrt (x.lo*unit).toNat
  let h := floorSqrt (x.hi*unit).toNat
  have ll : (l:ℤ)^2 ≤ x.lo*unit := by
    rw [← Int.toNat_of_nonneg ln,pow_two]
    exact_mod_cast (root_spec _).1
  have uu : x.hi*unit ≤ ((h:ℤ)+1)^2 := by
    rw [← Int.toNat_of_nonneg hn,pow_two]
    exact_mod_cast (root_spec _).2.le
  have ord : l ≤ h := root_mono (by omega)
  simp only [sqrtI,hx,decide_eq_true hp,Bool.true_and,if_true,
    show floorSqrt (x.lo*unit).toNat = l from rfl,show floorSqrt (x.hi*unit).toNat = h from rfl,
    decide_eq_true ll,decide_eq_true uu]
  simp only [ok,decide_eq_true_eq]
  exact ⟨by omega,trivial⟩

theorem pow_two_I (x : I) : powI x 2 = mul one (mul x x) := by
  unfold powI
  simp [Std.Legacy.Range.forIn_eq_forIn_range',Nat.log2_two,Std.Legacy.Range.size,List.range'_succ,List.forIn_cons]

theorem abs_formula {x : I} (hx : ok x=true) :
    0 ≤ (absI x).lo ∧ (absI x).hi = max (-x.lo) x.hi := by
  have H := show x.lo ≤ x.hi from of_decide_eq_true hx
  simp only [absI,hx,Bool.not_true,Bool.false_eq_true,if_false]
  split_ifs <;> (try simp only [neg]) <;> constructor <;> first | rfl | trivial | omega

theorem square_formula {x : I} (hx : ok x=true) :
    ok (powI (absI x) 2)=true ∧ 0 ≤ (powI (absI x) 2).lo ∧
    (powI (absI x) 2).hi = ceilDiv (max (-x.lo) x.hi * max (-x.lo) x.hi) unit := by
  let a := absI x
  have A := ok_abs hx
  have H := abs_formula hx
  have B := ok_mul A A
  have E : mul a a = ⟨a.lo*a.lo/unit,ceilDiv (a.hi*a.hi) unit⟩ := by
    simp [mul,a,A,H.1]
  have low : 0 ≤ (mul a a).lo := by
    rw [E]
    exact Int.ediv_nonneg (mul_self_nonneg _) unitP.le
  rw [pow_two_I]
  refine ⟨ok_mul within_one.1 B,?_⟩
  have R : mul one (mul a a) = mul a a := by
    have e : mul one (mul a a) =
        ⟨one.lo * (mul a a).lo / unit,ceilDiv (one.hi * (mul a a).hi) unit⟩ := by
      have O : 0 ≤ one.lo := by decide
      have K : ok (mul a a)=true := B
      rw [mul]
      simp only [within_one.1,K,O,low,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,if_true]
    rw [e,show one.lo=unit by decide,show one.hi=unit by decide,ceilDiv,
      ←mul_neg,Int.mul_ediv_cancel_left _ unitP.ne',Int.mul_ediv_cancel_left _ unitP.ne',neg_neg]
  change 0 ≤ (mul one (mul a a)).lo ∧ _
  rw [R]
  refine ⟨low,?_⟩
  rw [E]
  simp only [a,H.2]

end TrackGrams
