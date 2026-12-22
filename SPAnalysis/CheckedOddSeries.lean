module
public import SPAnalysis.OddTaylor
import all SPAnalysis.OddTaylor
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA.I
set_option maxRecDepth 8000

theorem int_unit_pos : (0:ℤ)<unit := pow_pos (by decide : (0:ℤ)<2) bits

/-- Induct across a consecutive range in an executable loop. -/
theorem nat_range_invariant {S : Type} (P : ℕ → S → Prop) (step : ℕ → S → S)
    (next : ∀ i s, P i s → P (i+1) (step i s)) (b n : ℕ) (init : S) (start : P b init) :
    P (b+n) (forIn (m:=Id) (List.range' b n 1) init (fun i s => .yield (step i s))) := by
  induction n generalizing b init with
  | zero => simpa using! start
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    exact (show b+(n+1)=(b+1)+n by omega) ▸ ih (b+1) (step b init) (next b init start)

theorem contains_widen {w : I} {s t : ℝ} (h : w.Contains s) (n : ℕ)
    (err : |t-s| ≤ (n:ℝ)/(unit:ℝ)) : (widenUnits w n).Contains t := by
  have ⟨a,b⟩ := abs_le.mp err
  have ⟨c,d⟩ := h
  simp only [widenUnits,valid_of_contains h,if_true,Contains,lower,upper,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  change (w.lo:ℝ)/(unit:ℝ) ≤ s at c
  change s≤(w.hi:ℝ)/(unit:ℝ) at d
  constructor
  · rw [sub_div]; linarith
  · rw [add_div]; linarith

private abbrev State := MProd I I
private def oddStep (v : I) (i : ℕ) (s : State) : State := ⟨mul s.1 v, add s.2 (overNat s.1 (2*i+1))⟩
private def oddRun (v u : I) (n : ℕ) : State :=
  forIn (m:=Id) [:n] (⟨u,zero⟩ : State) (fun i s => .yield (oddStep v i s))

private theorem sum_correct {x q : ℝ} {v u : I} (hu : u.Contains x) (hv : v.Contains q) (n : ℕ) :
    (oddRun v u n).2.Contains (∑ i ∈ Finset.range n,oddTerm x q i) := by
  let P (i : ℕ) (s : State) := s.1.Contains (x*q^i) ∧ s.2.Contains (∑ j ∈ Finset.range i,oddTerm x q j)
  have go (i : ℕ) (s : State) (h : P i s) : P (i+1) (oddStep v i s) := by
    constructor
    · rw [pow_succ,←mul_assoc]; exact contains_mul h.1 hv
    · rw [Finset.sum_range_succ]; exact contains_add h.2 (contains_overNat h.1 (Nat.succ_pos _))
  have init : P 0 ⟨u,zero⟩ := by
    constructor
    · simpa using hu
    · simpa [zero] using contains_whole 0
  have h := (nat_range_invariant P (oddStep v) go 0 n _ init).2
  simpa [oddRun,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using h

theorem contains_atanInv (n : ℕ) (hn : 5≤n) : (atanInv n).Contains (Real.arctan (1/(n:ℝ))) := by
  let x := rat 1 n
  let v := neg (mul x x)
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : x.Contains (1/(n:ℝ)) := by simpa [x] using contains_rat 1 (n:ℤ) (by omega)
  have hv : v.Contains (-(1/(n:ℝ))^2) := by simpa [v,pow_two] using contains_neg (contains_mul hx hx)
  have h := sum_correct hx hv 96
  have err := atan_tail_one_unit (x:=1/(n:ℝ)) (by
    rw [abs_of_pos (one_div_pos.mpr hp)]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))
  have repr : atanInv n = widenUnits (oddRun v x 96).2 1 := by simp only [atanInv,if_neg (not_lt.mpr hn)]; rfl
  rw [repr]; exact contains_widen h 1 (by simpa using err)

theorem contains_pi : SPA.pi.Contains Real.pi := by
  have h := contains_sub (contains_scale (contains_atanInv 5 (by decide)) 16)
    (contains_scale (contains_atanInv 239 (by decide)) 4)
  change (sub _ _).Contains _
  convert h using 1
  have m := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num only [Nat.cast_ofNat,one_div]
  linarith only [m]

theorem contains_logUnit {z : I} {a : ℝ} (hz : z.Contains a) (za : 0≤z.lo) (a0 : 0<a)
    (okOut : ok (logUnit z)=true) : (logUnit z).Contains (Real.log a) := by
  let u := divPos (sub z one) (add z one)
  let x := (a-1)/(a+1)
  have one' : one.Contains (1:ℝ) := by simpa [one] using contains_whole 1
  have den : 0<(add z one).lo := by
    rw [add,valid_of_contains hz,valid_of_contains one']
    change 0 < z.lo+1*unit
    rw [one_mul]
    exact add_pos_of_nonneg_of_pos za int_unit_pos
  have hx : u.Contains x := contains_divPos (contains_sub hz one') (contains_add hz one') den
  by_cases bad : (!ok u || decide ((absI u).hi > unit/2))=true
  · exfalso
    have repr : logUnit z = invalid := by simp only [logUnit,show divPos (sub z one) (add z one)=u by rfl,if_pos bad]; rfl
    rw [repr] at okOut
    contradiction
  have upper : (absI u).hi ≤ unit/2 := by simpa [valid_of_contains hx] using bad
  have bound : |x|≤1/2 := by
    refine (contains_absI hx).2.trans ?_
    apply (div_le_iff₀ unit_pos).2
    have hd : (absI u).hi*2 ≤ unit := by omega
    exact (by exact_mod_cast hd : ((absI u).hi:ℝ)*2≤(unit:ℝ)) |> fun hh => by linarith
  have hv : (mul u u).Contains (x^2) := by simpa [pow_two] using contains_mul hx hx
  have err := log_tail_one_unit bound
  have eqn : Real.log (1+x)-Real.log (1-x)=Real.log a := by
    have xx : |x|<1 := bound.trans_lt (by norm_num)
    rw [←Real.log_div (by linarith [abs_lt.mp xx]) (by linarith [abs_lt.mp xx])]
    congr 1
    dsimp [x]; field_simp; ring
  rw [eqn] at err
  have repr : logUnit z = widenUnits (scale (oddRun (mul u u) u 200).2 2) 1 := by
    simp only [logUnit,show divPos (sub z one) (add z one)=u by rfl,if_neg bad]; rfl
  rw [repr]
  apply contains_widen (contains_scale (sum_correct hx hv 200) 2)
  simpa [mul_comm] using err

end SPA.I

