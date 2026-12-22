module
public import SPAnalysis.CheckedDamping
import all SPAnalysis.CheckedDamping
@[expose] public section


noncomputable section
namespace SPA.I
set_option maxRecDepth 8000

private abbrev S := MProd ℕ I
private def twice (_ : ℕ) (s : S) : ForInStep S :=
  if s.2.lo≥unit then .done s else .yield ⟨s.1+1,scale s.2 2⟩
private def scaled (a : I) : S := forIn (m:=Id) [:bits+1] (⟨0,a⟩ : S) twice
private def inv (x : ℝ) (s : S) := s.2.Contains ((2:ℝ)^s.1*x) ∧ 0<s.2.lo

private theorem scan (x : ℝ) (ks : List ℕ) (s : S) (hs : inv x s) :
    inv x (forIn (m:=Id) ks s twice) := by
  induction ks generalizing s with
  | nil => exact hs
  | cons i ks ih =>
    rw [List.forIn_cons]
    by_cases high : s.2.lo≥unit
    · simpa only [twice,if_pos high] using! hs
    · simp only [twice,if_neg high]
      apply ih
      constructor
      · have w := contains_scale hs.1 2
        change (scale s.2 2).Contains ((2:ℝ)^(s.1+1)*x)
        rw [pow_succ]
        convert! w using 1; push_cast; ring
      · rw [scale,valid_of_contains hs.1]
        exact mul_pos hs.2 (by decide)

private theorem valid_sub_parts {a b : I} (valid : ok (sub a b)=true) : ok a=true ∧ ok b=true := by
  by_cases good : ok a=true
  · refine ⟨good,?_⟩
    by_contra! bad
    have hi : b.hi<b.lo := by simpa [ok] using bad
    have n : ok (neg b)=false := by simpa [ok,neg] using hi
    have eqn : sub a b=invalid := by simp [sub,add,n]
    rw [eqn] at valid; contradiction
  · have no : ok a=false := by simpa using good
    have eqn : sub a b=invalid := by simp [sub,add,no]
    rw [eqn] at valid; contradiction

theorem contains_logBelowOne {a : I} {x : ℝ} (hx : a.Contains x) (valid : ok (logBelowOne a)=true) :
    (logBelowOne a).Contains (Real.log x) := by
  let bad := (!ok a || decide (a.lo≤0) || decide (a.hi>unit))
  have repr : logBelowOne a = if bad then invalid else
      sub (logUnit (scaled a).2) (scale ln2 (scaled a).1) := rfl
  by_cases b : bad=true
  · rw [repr,if_pos b] at valid; contradiction
  have lo : 0<a.lo := by
    by_contra! hn
    have : bad=true := by simp [bad,hn]
    contradiction
  have x0 : 0<x := (div_pos (by exact_mod_cast lo) unit_pos).trans_le hx.1
  let s := scaled a
  have ss : inv x s := by
    unfold s scaled; rw [Std.Legacy.Range.forIn_eq_forIn_range']; apply scan
    exact ⟨by simpa using hx,lo⟩
  rw [repr,if_neg b] at valid ⊢
  obtain ⟨vz,vs⟩ := valid_sub_parts valid
  have v2 : ok ln2=true := by
    by_contra! no
    have eqn : scale ln2 (scaled a).1=invalid := by simp [scale,no]
    rw [eqn] at vs; contradiction
  have hh := contains_logUnit ss.1 ss.2.le (mul_pos (by positivity) x0) vz
  have ha : (whole 2).Contains (2:ℝ) := by simpa using contains_whole 2
  have ii := contains_logUnit ha (by change 0≤2*unit; exact mul_nonneg (by decide) int_unit_pos.le) (by norm_num) v2
  have fin := contains_sub hh (contains_scale ii s.1)
  rw [Real.log_mul (by positivity) x0.ne',Real.log_pow] at fin
  convert! fin using 1; ring

end SPA.I

