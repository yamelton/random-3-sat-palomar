module
public import SPAnalysis.CheckedExpSeries
import all SPAnalysis.CheckedExpSeries
@[expose] public section


noncomputable section
namespace SPA.I
set_option maxRecDepth 8000

private abbrev S := MProd ℕ I
private def halve (_ : ℕ) (s : S) : ForInStep S :=
  if s.2.hi≤unit/32 then .done s else .yield ⟨s.1+1,overNat s.2 2⟩
private def initial (a : I) : I := ⟨-a.hi,min (-a.lo) ((bits:ℤ)*unit)⟩
private def reduced (a : I) : S := forIn (m:=Id) [:20] (⟨0,initial a⟩ : S) halve
private def squares (m : ℕ) (b : I) : I :=
  forIn (m:=Id) [:m] b (fun _ b => .yield (mul b b))

private theorem squares_contains {b : I} {t : ℝ} (h : b.Contains (Real.exp t)) (m : ℕ) :
    (squares m b).Contains (Real.exp ((2:ℝ)^m*t)) := by
  let P (n : ℕ) (v : I) := v.Contains (Real.exp ((2:ℝ)^n*t))
  have go (i : ℕ) (v : I) (p : P i v) : P (i+1) (mul v v) := by
    change (mul v v).Contains (Real.exp _)
    rw [show (2:ℝ)^(i+1)*t=2^i*t+2^i*t by rw [pow_succ]; ring,Real.exp_add]
    exact contains_mul p p
  have r := nat_range_invariant P (fun _ v => mul v v) go 0 m b (by simpa [P] using h)
  simpa [P,squares,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using r

private def Inv (x : ℝ) (s : S) := s.2.Contains (x/(2:ℝ)^s.1) ∧ 0≤ s.2.lo
private theorem reduction (x : ℝ) (ks : List ℕ) (s : S) (hs : Inv x s) :
    Inv x (forIn (m:=Id) ks s halve) := by
  induction ks generalizing s with
  | nil => exact hs
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases cut : s.2.hi≤unit/32
    · simpa [halve,cut] using! hs
    · simp only [halve,if_neg cut]
      apply ih
      constructor
      · have h := contains_overNat hs.1 (by decide : 0<2)
        convert h using 1
        rw [pow_succ,div_div]; norm_num
      · simp only [overNat,valid_of_contains hs.1,show decide (0<2)=true by rfl,Bool.and_self,if_true]
        exact Int.ediv_nonneg hs.2 (by decide)

private def top : ℤ := (bits:ℤ)*unit
private theorem cutoff {x : ℝ} (h : x ≤ -(bits:ℝ)) : Real.exp x ≤ 1/(unit:ℝ) := by
  have lo : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have p := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) lo bits
  have e : (unit:ℝ)≤Real.exp (bits:ℝ) := by
    simpa only [unit,Int.cast_pow,Int.cast_ofNat,←Real.exp_nat_mul, mul_one] using p
  rw [one_div]
  exact (Real.exp_le_exp.mpr h).trans ((Real.exp_neg _).le.trans (inv_anti₀ unit_pos e))

private def finish (a : I) (s : S) : I :=
  if s.2.hi>unit/32 then invalid else
  let final := squares s.1 (expSmallBox s.2)
  if !ok final then invalid else if a.lo < -top then ⟨0,final.hi⟩ else final

private theorem exp_repr (a : I) : expNeg a =
    (if (!ok a || decide (a.hi>0))=true then invalid else
     if a.hi≤ -top then ⟨0,1⟩ else finish a (reduced a)) := by rfl

/-- Every accepted interval produced by the executable for a nonpositive
exponent encloses the mathematical exponential, including saturation. -/
theorem contains_expNeg {a : I} {x : ℝ} (hx : a.Contains x) (okOut : ok (expNeg a)=true) :
    (expNeg a).Contains (Real.exp x) := by
  have va := valid_of_contains hx
  by_cases bad : (!ok a || decide (a.hi>0))=true
  · rw [exp_repr,if_pos bad] at okOut; contradiction
  have hi : a.hi≤0 := by simpa [va] using bad
  have x0 : x≤0 := hx.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) unit_pos.le)
  have cap : (top:ℝ)/(unit:ℝ)=(bits:ℝ) := by
    simp [top,unit_pos.ne']
  rw [exp_repr,if_neg bad] at okOut ⊢
  by_cases tail : a.hi≤ -top
  · rw [if_pos tail]
    constructor
    · simpa [I.lower] using (Real.exp_pos x).le
    · simp only [I.upper,Int.cast_one]
      apply cutoff
      rw [←cap,←neg_div]
      exact hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast tail) unit_pos.le)
  rw [if_neg tail] at okOut ⊢
  let y := min (-x) (bits:ℝ)
  have y0 : 0≤y := le_min (neg_nonneg.mpr x0) (Nat.cast_nonneg _)
  have hInit : Inv y ⟨0,initial a⟩ := by
    change (initial a).Contains (y/(2:ℝ)^0) ∧ 0≤ -a.hi
    rw [pow_zero,div_one]
    refine ⟨⟨?_,?_⟩,neg_nonneg.mpr hi⟩
    · change ((-a.hi:ℤ):ℝ)/(unit:ℝ)≤ min (-x) _
      rw [Int.cast_neg,neg_div]
      apply le_min (neg_le_neg hx.2)
      change -((a.hi:ℝ)/(unit:ℝ))≤(bits:ℝ)
      rw [←cap,←neg_div]
      apply div_le_div_of_nonneg_right _ unit_pos.le
      exact_mod_cast (show -a.hi≤top by omega)
    · change y ≤ ((min (-a.lo) top : ℤ):ℝ)/(unit:ℝ)
      rw [Int.cast_min,←min_div_div_right unit_pos.le,Int.cast_neg,neg_div,cap]
      exact min_le_min (neg_le_neg hx.1) le_rfl
  have inv : Inv y (reduced a) := by
    unfold reduced; rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact reduction y _ _ hInit
  let s := reduced a
  change ok (finish a s)=true at okOut
  change (finish a s).Contains _
  by_cases higher : s.2.hi>unit/32
  · rw [finish,if_pos higher] at okOut; contradiction
  have bound : y/(2:ℝ)^s.1≤1/32 := by
    refine inv.1.2.trans ?_
    apply (div_le_iff₀ unit_pos).2
    have upper : s.2.hi*32 ≤ unit := by omega
    have realBound : (s.2.hi:ℝ)*32 ≤ (unit:ℝ) := by exact_mod_cast upper
    linarith
  have sm := exp_small_contains inv.1 inv.2 bound
  have sq := squares_contains sm s.1
  have eqn : (2:ℝ)^s.1*(-(y/(2:ℝ)^s.1))= -y := by field_simp
  rw [eqn] at sq
  change (squares s.1 (expSmallBox s.2)).Contains (Real.exp (-y)) at sq
  have vs : ok (squares s.1 (expSmallBox s.2))=true := valid_of_contains sq
  rw [finish,if_neg higher]
  simp only [vs,Bool.not_true,Bool.false_eq_true,if_false]
  by_cases clipped : a.lo < -top
  · rw [if_pos clipped]
    constructor
    · simpa [I.lower] using (Real.exp_pos x).le
    · have le : x≤ -y := by dsimp [y]; linarith only [min_le_left (-x) (bits:ℝ)]
      exact (Real.exp_le_exp.mpr le).trans sq.2
  · rw [if_neg clipped]
    have hh : -(bits:ℝ)≤x := by
      apply le_trans _ hx.1
      rw [←cap,←neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt clipped) unit_pos.le
    simpa [y,min_eq_left (by linarith : -x≤(bits:ℝ))] using sq

end SPA.I

