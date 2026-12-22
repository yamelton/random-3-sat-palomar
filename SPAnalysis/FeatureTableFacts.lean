module
public import SPAnalysis.GramFeatures
import all SPAnalysis.GramFeatures
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA.Global

def rowReals (n h : ℕ) := (rowInts n h).map (fun (a : ℤ) => (a:ℝ)/(featureDen h:ℝ))

def polynomialValue (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | c::cs => c+t*polynomialValue t cs

theorem row_value (n j : ℕ) {t : ℝ} (tp : 0<t) :
    polynomialValue t (rowReals n (j+1))=gramFeature n (j+1) t := by
  have scale (cs : List ℤ) (d : ℝ) : polynomialValue t (cs.map (fun (a : ℤ) => (a:ℝ)/d))=realValue t cs/d := by
    induction cs with
    | nil => simp [polynomialValue,realValue]
    | cons a p ih => simp only [List.map_cons,polynomialValue,realValue,ih]; ring
  rw [rowReals,scale]; exact feature_values n j tp

theorem checked_feature_coefficients (n dim : ℕ) (j : Fin dim) :
    List.Forall₂ I.Contains (features n dim)[j.val]!.toList (rowReals n (j.val+1)) := by
  have hd : 0 < (featureDen (j.val+1):ℤ) := by exact_mod_cast feature_den_pos (j.val+1)
  have each (cs : List ℤ) : List.Forall₂ I.Contains
      (cs.map (fun a => rat a (featureDen (j.val+1))))
      (cs.map (fun (a : ℤ) => (a:ℝ)/(featureDen (j.val+1):ℝ))) := by
    induction cs with
    | nil => exact .nil
    | cons a p ih => exact .cons (by simpa using I.contains_rat a _ hd) ih
  simpa [features,rowReals,j.isLt] using each (rowInts n (j.val+1))

end SPA.Global
