module
public import SPAnalysis.TrialLaws
import all SPAnalysis.TrialLaws
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
@[expose] public section


noncomputable section
open SurveyPropagation MeasureTheory Set
namespace SPA

abbrev RealAtoms := List (ℝ × ℝ)
def Represents (l : Law) (a : RealAtoms) :=
  List.Forall₂ (fun (x : I × I) (z : ℝ × ℝ) => x.1.Contains z.1 ∧ x.2.Contains z.2) l a
def atomAverage (a : RealAtoms) (f : ℝ → ℝ) := (a.map (fun z => z.2*f z.1)).sum
def exactAtoms (r : Trial) : RealAtoms := r.atoms.map (fun z => ((z.1:ℝ)/r.xden,(z.2:ℝ)/r.wden))
def exactProducts : RealAtoms → ℕ → RealAtoms
  | [],n => if n=0 then [(1,1)] else []
  | (x,w)::l,n => (List.range (n+1)).flatMap fun i =>
    (exactProducts l (n-i)).map fun (p,a) => (x^i*p,(n.choose i:ℝ)*w^i*a)

private theorem factorial_correct (n : ℕ) : factorial n=Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorial,List.range_succ,List.foldl_append]
    change factorial n*(n+1)=_
    rw [ih,Nat.factorial_succ,mul_comm]
theorem choose_correct (n i : ℕ) : choose n i=n.choose i := by
  by_cases h : i≤n
  · simp [choose,show ¬i>n from not_lt.mpr h,factorial_correct,Nat.choose_eq_factorial_div_factorial h]
  · simp [choose,lt_of_not_ge h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem atoms_represent (r : Trial) (valid : TrialLaw.Valid r) : Represents (atoms r) (exactAtoms r) := by
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_same.mpr; intro z _
  exact ⟨by simpa using I.contains_rat z.1 r.xden (by exact_mod_cast valid.1),
    by simpa using I.contains_rat z.2 r.wden (by exact_mod_cast valid.2.1)⟩

theorem products_represent {l : Law} {a : RealAtoms} (rep : Represents l a) (n : ℕ) :
    Represents (products l n) (exactProducts a n) := by
  induction rep generalizing n with
  | nil =>
    by_cases h : n=0
    · simpa [products,exactProducts,h,Represents] using And.intro
        (show one.Contains 1 by simpa [one] using I.contains_whole 1) (show one.Contains 1 by simpa [one] using I.contains_whole 1)
    · simp [products,exactProducts,h,Represents]
  | @cons a b l xs h _ ih =>
    obtain ⟨x,w⟩ := a; obtain ⟨y,z⟩ := b; obtain ⟨px,pw⟩ := h
    have batch (i : ℕ) :
        Represents ((products l (n-i)).map fun (p,w') => (mul (powI x i) p,mul (scale (powI w i) (choose n i)) w'))
          ((exactProducts xs (n-i)).map fun (p,v) => (y^i*p,(n.choose i:ℝ)*z^i*v)) := by
      apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      refine (ih (n-i)).imp ?_
      intro p q near
      refine ⟨I.contains_mul (I.contains_powI px _) near.1,?_⟩
      have incl := I.contains_mul (I.contains_scale (I.contains_powI pw i) (choose n i)) near.2
      simpa only [choose_correct,mul_comm (z^i)] using incl
    have combine (is : List ℕ) : Represents
        (is.flatMap fun i => (products l (n-i)).map fun (p,w') => (mul (powI x i) p,mul (scale (powI w i) (choose n i)) w'))
        (is.flatMap fun i => (exactProducts xs (n-i)).map fun (p,v) => (y^i*p,(n.choose i:ℝ)*z^i*v)) := by
      induction is with
      | nil => exact .nil
      | cons i is prev => exact List.rel_append (batch i) prev
    exact combine _

theorem contains_average {l : Law} {a : RealAtoms} (rep : Represents l a)
    (F : I → I) (f : ℝ → ℝ) (atPoint : ∀ p∈l, ∀ z∈a,p.1.Contains z.1 → (F p.1).Contains (f z.1)) :
    (expectation l F).Contains (atomAverage a f) := by
  have fold {l : Law} {a : RealAtoms} (h : Represents l a)
      (point : ∀ p∈l, ∀ z∈a,p.1.Contains z.1 → (F p.1).Contains (f z.1))
      (start : I) (u : ℝ) (hs : start.Contains u) :
      (l.foldl (fun v p => add v (mul p.2 (F p.1))) start).Contains (u+atomAverage a f) := by
    induction h generalizing start u with
    | nil => simpa [atomAverage] using hs
    | @cons x y l a xy _ ih =>
      have next := I.contains_add hs (I.contains_mul xy.2 (point x (by simp) y (by simp) xy.1))
      simpa only [List.foldl_cons,atomAverage,List.map_cons,List.sum_cons,add_assoc] using
        ih (fun p hp z hz => point p (by simp [hp]) z (by simp [hz])) _ _ next
  simpa [expectation] using fold rep atPoint zero 0 (by simpa [zero] using I.contains_whole 0)

private theorem average_flatMap (a : List ℕ) (g : ℕ → RealAtoms) (f : ℝ → ℝ) :
    atomAverage (a.flatMap g) f=(a.map (fun i => atomAverage (g i) f)).sum := by
  induction a with
  | nil => rfl
  | cons i l ih => simpa [atomAverage] using congrArg (fun z => atomAverage (g i) f+z) ih

private theorem average_lift (a : RealAtoms) (v w : ℝ) (h : ℕ) :
    atomAverage (a.map (fun z => (v*z.1,w*z.2))) (·^h) = (w*v^h)*atomAverage a (·^h) := by
  induction a with
  | nil => simp [atomAverage]
  | cons z a ih =>
    simp only [List.map_cons,atomAverage,List.sum_cons] at ih ⊢
    rw [ih,mul_pow]; ring

/-- The multiplicity groups used by the endpoint executable have the exact
moments of the iid product, including duplicated atom locations. -/
theorem product_atom_moment (a : RealAtoms) (n h : ℕ) :
    atomAverage (exactProducts a n) (·^h)=(atomAverage a (·^h))^n := by
  induction a generalizing n with
  | nil => by_cases e : n=0 <;> simp [exactProducts,atomAverage,e,zero_pow]
  | cons z a ih =>
    obtain ⟨x,w⟩ := z
    rw [exactProducts,average_flatMap]
    let S := atomAverage a (·^h)
    have term (i : ℕ) :
        atomAverage ((exactProducts a (n-i)).map fun (p,b) => (x^i*p,(n.choose i:ℝ)*w^i*b)) (·^h) =
          (w*x^h)^i*S^(n-i)*(n.choose i) := by
      have l := average_lift (exactProducts a (n-i)) (x^i) ((n.choose i:ℝ)*w^i) h
      change _= _ at l
      rw [l,ih,mul_pow,←pow_mul,←pow_mul,mul_comm i h]; dsimp [S]; ring
    simp_rw [term]
    change _=(w*x^h+S)^n
    rw [add_pow]
    have range_sum (f : ℕ → ℝ) (m : ℕ) : ((List.range m).map f).sum=∑ i ∈ Finset.range m,f i := by
      induction m with
      | zero => simp
      | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    exact range_sum _ _

end SPA
