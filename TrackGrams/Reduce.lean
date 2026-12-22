module
public import TrackGrams.Nonneg
import all TrackGrams.Nonneg
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

abbrev ReduceState := MProd ℕ I

def reductionStep (_ : ℕ) (s : ReduceState) : Id (ForInStep ReduceState) :=
  if s.snd.hi ≤ unit/32 then .done ⟨s.fst,s.snd⟩
  else .yield ⟨s.fst+1,overNat s.snd 2⟩

def reductionLoop (x : I) : ReduceState :=
  forIn (m:=Id) [:20] (⟨0,x⟩:ReduceState) reductionStep

def Reduction.state (v : Reduction) : ReduceState := ⟨v.count,⟨v.lo,v.hi⟩⟩

theorem minArg_eq : (minArg:ℤ)=unit/32 := by decide
theorem maxArg_eq : (maxArg:ℤ)=(bits:ℤ)*unit := by decide
theorem cap_size : maxArg ≤ minArg * 2^20 := by decide

theorem half_eq {v : Reduction} (h : v.lo≤v.hi) :
    overNat v.state.snd 2 = (reduceHalf v).state.snd := by
  have K : ok v.state.snd=true := by
    change decide ((v.lo:ℤ) ≤ v.hi)=true
    exact decide_eq_true (by omega)
  rw [over_eq K (by decide)]
  apply ibox_eq
  · change (v.lo:ℤ)/↑(2:ℕ) = (↑(v.lo >>> 1):ℤ)
    rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv]
  change ceilDiv v.hi ↑(2:ℕ) = (↑((v.hi+1) >>> 1):ℤ)
  rw [ceil_eq _ (by decide),Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Nat.cast_add]
  rfl

theorem reduce_succ (v : Reduction) (n : ℕ) :
    reduceArg v (n+1) =
      cond (Nat.ble (reduceArg v n).hi minArg) (reduceArg v n) (reduceHalf (reduceArg v n)) := rfl

theorem reduce_stop (v : Reduction) (h : v.hi ≤ minArg) (n : ℕ) : reduceArg v n=v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reduce_succ,ih,Nat.ble_eq.mpr h]; rfl

theorem reduce_continue (v : Reduction) (h : ¬ v.hi ≤ minArg) (n : ℕ) :
    reduceArg v (n+1)=reduceArg (reduceHalf v) n := by
  induction n with
  | zero =>
    rw [reduce_succ,show reduceArg v 0=v from rfl,
      show Nat.ble v.hi minArg=false from Bool.eq_false_iff.mpr (fun z => h (Nat.ble_eq.mp z))]
    rfl
  | succ n ih =>
    rw [reduce_succ,ih]
    rfl

theorem half_order {v : Reduction} (h : v.lo≤v.hi) :
    (reduceHalf v).lo ≤ (reduceHalf v).hi := by
  change (v.lo >>> 1) ≤ ((v.hi+1) >>> 1)
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem reduce_spec (n i : ℕ) (v : Reduction)
    (h : v.lo ≤ v.hi) (u : v.hi ≤ minArg * 2^n) :
    let w := reduceArg v n
    forIn (m:=Id) (List.range' i n) v.state reductionStep = w.state ∧
    w.lo ≤ w.hi ∧ w.hi ≤ minArg := by
  dsimp only
  induction n generalizing i v with
  | zero =>
    rw [List.range'_zero,List.forIn_nil]
    exact ⟨rfl,h,by simpa [reduceArg] using u⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    by_cases close : v.hi≤minArg
    · have C : v.state.snd.hi ≤ unit/32 := by
        rw [←minArg_eq]; simp only [Reduction.state]; exact_mod_cast close
      have E : reductionStep i v.state = .done v.state := by
        unfold reductionStep
        rw [if_pos C]
      rw [E,reduce_stop _ close]
      exact ⟨rfl,h,close⟩
    have C : ¬ v.state.snd.hi ≤ unit/32 := by
      rw [←minArg_eq]; simp only [Reduction.state]; exact_mod_cast close
    have E : reductionStep i v.state = .yield (reduceHalf v).state := by
      unfold reductionStep
      rw [if_neg C,half_eq h]
      rfl
    have U : (reduceHalf v).hi ≤ minArg*2^n := by
      change ((v.hi+1) >>> 1) ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      rw [pow_succ,← mul_assoc] at u
      omega
    rw [E,reduce_continue _ close]
    exact ih (i+1) (reduceHalf v) (half_order h) U

private theorem final_state (w : Reduction) (hl : w.lo ≤ w.hi) (hu : w.hi ≤ minArg) :
    NonnegI w.state.snd ∧ w.state.snd.hi ≤ unit/32 := by
  refine ⟨⟨decide_eq_true (Int.ofNat_le.mpr hl),Int.ofNat_nonneg _⟩,?_⟩
  rw [← minArg_eq]
  exact Int.ofNat_le.mpr hu

theorem reduction_result (a b : ℕ) (h : a ≤ b) (p : a ≤ maxArg) :
    let w := reduceArg ⟨a,min b maxArg,0⟩ 20
    reductionLoop ⟨a,min (b:ℤ) maxArg⟩ = w.state ∧
    NonnegI w.state.snd ∧ w.state.snd.hi ≤ unit/32 := by
  let v : Reduction := ⟨a,min b maxArg,0⟩
  have H := reduce_spec 20 0 v (le_min h p) ((min_le_right b _).trans cap_size)
  dsimp only
  rw [reductionLoop,Std.Legacy.Range.forIn_eq_forIn_range',←Nat.cast_min]
  exact ⟨H.1,final_state (reduceArg v 20) H.2.1 H.2.2⟩

end TrackGrams
