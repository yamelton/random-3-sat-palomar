module
public import SPAnalysis.CheckedGramMoments
import all SPAnalysis.CheckedGramMoments
@[expose] public section


open SurveyPropagation.Fourier
namespace SPA.Global

noncomputable section

private def atComplex (a : ℤ × ℤ) : ℂ := ⟨(a.1:ℝ),(a.2:ℝ)⟩

private def pairValue (t : ℝ) : List (ℤ × ℤ) → ℂ
  | [] => 0
  | a::p => atComplex a+(t:ℂ)*pairValue t p

def realValue (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | c::p => (c:ℝ)+t*realValue t p

private theorem step_value (b : ℤ) (t : ℝ) (p : List (ℤ × ℤ)) (a : ℤ × ℤ) :
    pairValue t (featureStep b a p)=atComplex a+((b:ℂ)-2*(t:ℂ)*Complex.I)*pairValue t p := by
  induction p generalizing a with
  | nil => simp [featureStep,pairValue]
  | cons head p ih =>
    rcases head with ⟨r,i⟩
    simp only [featureStep,pairValue,ih]
    have add : atComplex (b*r+a.1,b*i+a.2)=(b:ℂ)*atComplex (r,i)+atComplex a := by
      apply Complex.ext <;> simp [atComplex,Complex.mul_re,Complex.mul_im]
    have mul : atComplex (2*i,-2*r)= -2*Complex.I*atComplex (r,i) := by
      apply Complex.ext <;> simp [atComplex,Complex.mul_re,Complex.mul_im]
    rw [add,mul]; ring

theorem feature_den_pos (h : ℕ) : 0<featureDen h := by
  induction h with
  | zero => decide
  | succ h ih => simp only [featureDen]; positivity

private theorem complex_value (n h : ℕ) (t : ℝ) :
    pairValue t (featureInts n h)=(featureDen h:ℂ)*coefficient (node n t) h := by
  induction h with
  | zero => apply Complex.ext <;> simp [featureInts,featureDen,pairValue,atComplex,coefficient]
  | succ h ih =>
    rw [featureInts,step_value,ih,featureDen,coefficient]
    have zero : atComplex (0,0)=0 := by apply Complex.ext <;> simp [atComplex]
    have ne : (h:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_pos h).ne'
    have z : node n t=(n:ℂ)/2+(t:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [node,Complex.div_ofNat_re,Complex.div_ofNat_im]
    rw [zero,zero_add,z]; push_cast; field_simp [ne]; ring

private theorem real_part (p : List (ℤ × ℤ)) (t : ℝ) :
    realValue t (p.map Prod.fst)=(pairValue t p).re := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [realValue,pairValue,atComplex,Complex.mul_re,ih]

private theorem full_value (n h : ℕ) (t : ℝ) :
    realValue t ((featureInts n h).map Prod.fst)=(featureDen h:ℝ)*(coefficient (node n t) h).re := by
  rw [real_part,complex_value]; simp [Complex.mul_re]

private theorem const_zero (h : ℕ) : coefficient (node 0 0) (h+1)=0 := by
  induction h with
  | zero => simp [coefficient,node]; rfl
  | succ h ih => rw [coefficient,ih]; simp

def gramFeature (n h : ℕ) (t : ℝ) :=
  if n=0 then (coefficient (node n t) h).re/t else (coefficient (node n t) h).re

/-- Values of the actual polynomial features at every positive frequency,
with the factor t removed in mode zero as required by its adjusted weight. -/
theorem feature_values (n j : ℕ) {t : ℝ} (tp : 0<t) :
    realValue t (rowInts n (j+1))/(featureDen (j+1):ℝ)=gramFeature n (j+1) t := by
  have dp : (featureDen (j+1):ℝ)≠0 := by exact_mod_cast (feature_den_pos _).ne'
  by_cases nz : n=0
  · subst n
    let p := (featureInts 0 (j+1)).map Prod.fst
    have c : realValue 0 p=0 := by dsimp only [p]; rw [full_value,const_zero]; simp
    have tailH (s : List ℤ) (c0 : realValue 0 s=0) : t*realValue t s.tail=realValue t s := by
      cases s with
      | nil => simp [realValue]
      | cons a xs => simp only [realValue,zero_mul,add_zero] at c0; simp only [realValue,List.tail_cons,c0,zero_add]
    have tail := tailH p c
    simp only [rowInts,if_true,gramFeature]
    change realValue t p.tail / _=_
    apply (div_eq_div_iff dp tp.ne').mpr
    rw [mul_comm,tail,show realValue t p=_ from full_value 0 (j+1) t,mul_comm]
  · simp only [rowInts,if_neg nz,gramFeature,full_value]
    field_simp [dp]

end
end SPA.Global
