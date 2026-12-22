module
public import SPAnalysis.CheckedGramEntry
import all SPAnalysis.CheckedGramEntry
public import SPAnalysis.GramCellDensity
import all SPAnalysis.GramCellDensity
public import SPAnalysis.CheckedExpNeg
import all SPAnalysis.CheckedExpNeg
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA.Global
set_option maxRecDepth 1200

private theorem nullable_div {p q : I} {a b : ℝ} (hp : p.Contains a) (hq : q.Contains b) :
    divPos p q=invalid ∨ (divPos p q).Contains (a/b) := by
  by_cases good : 0<q.lo
  · exact .inr (I.contains_divPos hp hq good)
  · left
    simp [divPos,recipPos,good,mul,ok,invalid]

private theorem base_box (n : ℕ) {b : ℝ} {t u : I} (ht : t.Contains b) (hu : u.Contains (Real.exp (-Real.pi*b))) :
    baseWeightBox n t u = invalid ∨ (baseWeightBox n t u).Contains (cellBase n b) := by
  let e := Real.exp (-Real.pi*b)
  have h2 : (mul u u).Contains (e^2) := by simpa [e,pow_two] using I.contains_mul hu hu
  have oo : one.Contains (1:ℝ) := by simpa [one] using I.contains_whole 1
  by_cases oneMode : n=1
  · simp only [baseWeightBox,cellBase,if_pos oneMode]
    rw [mul_comm (4:ℝ) (Real.exp _)]
    simpa only [Nat.cast_ofNat,e] using nullable_div (I.contains_scale hu 4) (I.contains_add oo h2)
  · simp only [baseWeightBox,cellBase,if_neg oneMode]
    by_cases z : n=0
    · simpa [z,e,mul_comm,mul_assoc,mul_left_comm] using
        nullable_div (I.contains_scale (I.contains_mul ht hu) 4) (I.contains_sub oo h2)
    · simpa [z,e,mul_comm,mul_assoc,mul_left_comm] using
        nullable_div (I.contains_scale (I.contains_mul ht hu) 2) (I.contains_sub oo h2)

private def stepWeight (base : ℕ) (left : I) (i : ℕ) (w : I) : I :=
  let b := base+2*i
  mul w (overNat (add (rat (b*b) 4) (mul left left)) ((b+1)*(b+2)))

private theorem cell_repr (n : ℕ) (right left u : I) :
    cellWeightBox n right left u =
      forIn (m:=Id) [:(n-baseMode n)/2] (baseWeightBox (baseMode n) right u)
        (fun i w => .yield (stepWeight (baseMode n) left i w)) := rfl

private theorem box_zero (right left u : I) :
    cellWeightBox 0 right left u = baseWeightBox 0 right u := by
  rw [cell_repr]
  simp only [baseMode, if_pos rfl, Nat.zero_sub, Nat.zero_div,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rfl

private def invariant (b : ℕ) (t : ℝ) (i : ℕ) (w : I) :=
  w=invalid ∨ ∃ c : ℝ, w.Contains c ∧ c≤density (b+2*i) t

private theorem invalid_mul (x : I) : mul invalid x = invalid := by
  simp [mul,ok,invalid]

private theorem next_box (b : ℕ) {l t : ℝ} (l0 : 0≤l) (lt : l≤t) (tp : 0<t)
    {left : I} (hl : left.Contains l) (i : ℕ) (w : I) (h : invariant b t i w) :
    invariant b t (i+1) (stepWeight b left i w) := by
  rcases h with h|⟨c,hc,cBound⟩
  · left; rw [h]; exact invalid_mul _
  · let m := b+2*i
    have rb : (rat (m*m) 4).Contains ((m:ℝ)^2/4) := by
      simpa [pow_two] using I.contains_rat ((m*m:ℕ):ℤ) 4 (by decide)
    have bounds := I.contains_overNat (I.contains_add rb (I.contains_mul hl hl)) (by positivity : 0<(m+1)*(m+2))
    refine .inr ⟨_,I.contains_mul hc bounds,?_⟩
    rw [show b+2*(i+1)=m+2 by dsimp [m]; omega]
    have later := lift_cell_bound m l0 lt tp cBound
    push_cast
    simpa only [pow_two, mul_div_assoc] using later

private theorem run_box (b j : ℕ) {l t : ℝ} (l0 : 0≤l) (lt : l≤t) (tp : 0<t)
    {left : I} (hl : left.Contains l) (w : I) (start : invariant b t 0 w) :
    invariant b t j (forIn (m:=Id) [:j] w (fun i a => .yield (stepWeight b left i a))) := by
  have h := I.nat_range_invariant (invariant b t) (stepWeight b left)
    (next_box b l0 lt tp hl) 0 j w start
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using h

private theorem finish_box (b j n : ℕ) (t : ℝ) (w : I)
    (okW : ok w=true) (zeroMode : n ≠ 0) (endidx : b+2*j=n)
    (fin : invariant b t j w) : w.lower ≤ gramWeight n t := by
  rcases fin with h|⟨c,hc,d⟩
  · rw [h] at okW; contradiction
  · rw [endidx] at d
    simpa [gramWeight,zeroMode] using hc.1.trans d

/-- At every positive frequency inside a cell, the weight passed to the matrix
test is a lower bound for its exact density. Mode zero uses its t² weighting. -/
theorem checked_cell_weight (n : ℕ) {l t r : ℝ} (l0 : 0≤l) (lt : l≤t) (tp : 0<t) (tr : t≤r)
    {left right u : I} (hl : left.Contains l) (hr : right.Contains r) (hu : u.Contains (Real.exp (-Real.pi*r)))
    (okW : ok (cellWeightBox n right left u)=true) :
    (cellWeightBox n right left u).lower ≤ gramWeight n t := by
  let b := baseMode n
  by_cases zeroMode : n=0
  · subst n
    rw [box_zero] at okW ⊢
    rw [gramWeight,if_pos rfl]
    rcases base_box 0 hr hu with i|i
    · rw [i] at okW; contradiction
    · exact i.1.trans (zero_cell_bound tp tr)
  have initial := base_box b hr hu
  have bpos : 0<b := by simp only [b,baseMode,if_neg zeroMode]; split <;> decide
  have initialBound : cellBase b r≤density b t := by
    dsimp only [b,baseMode]
    simp only [if_neg zeroMode]
    split
    · exact one_cell_bound tp.le tr
    · exact two_cell_bound tp tr
  have start : invariant b t 0 (baseWeightBox b right u) := by
    rcases initial with h | h
    · exact .inl h
    · exact .inr ⟨_,h,by simpa using initialBound⟩
  let j := (n-b)/2
  have endidx : b+2*j=n := by
    dsimp [j,b,baseMode]; split_ifs <;> omega
  refine finish_box b j n t _ okW zeroMode endidx ?_
  rw [cell_repr]
  exact run_box b j l0 lt tp hl _ start

/-- The exponential factor used in every frequency cell is enclosed at its
true value when the executable accepts it. -/
theorem mesh_decay_contains (okE : ok (expNeg (neg (overNat SPA.pi mesh)))=true) :
    (expNeg (neg (overNat SPA.pi mesh))).Contains (Real.exp (-Real.pi/(mesh:ℝ))) := by
  have h := I.contains_expNeg (I.contains_neg (I.contains_overNat I.contains_pi (by decide : 0< mesh))) okE
  simpa only [neg_div] using h

/-- One update of the decay accumulator in `modeTables` advances to the
right edge of the next cell. The initial value at the origin is one. -/
theorem advance_mesh_decay (j : ℕ) {u : I} (atLeft : u.Contains (Real.exp (-Real.pi*((j:ℝ)/mesh))))
    (okE : ok (expNeg (neg (overNat SPA.pi mesh)))=true) :
    (mul u (expNeg (neg (overNat SPA.pi mesh)))).Contains (Real.exp (-Real.pi*((j+1:ℕ)/ (mesh:ℝ)))) := by
  have h := I.contains_mul atLeft (mesh_decay_contains okE)
  rw [←Real.exp_add] at h
  convert h using 1
  congr 1; push_cast; ring

end SPA.Global

