module
public import SPAnalysis.FeatureTableFacts
import all SPAnalysis.FeatureTableFacts
public import SPAnalysis.Products
import all SPAnalysis.Products
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global

def gramWeight (n : ℕ) (t : ℝ) := if n=0 then t^2*density 0 t else density n t
def gramMoment (n h : ℕ) := ∫ t in Ioi (0:ℝ), t^h*gramWeight n t

private def Enclosure (v : I) (x : ℝ) := v=invalid ∨ v.Contains x

private theorem zero_safe : Enclosure zero (0:ℝ) := Or.inr (by simpa [zero] using I.contains_whole 0)

private theorem add_safe {a b : I} {x y : ℝ} (ha : Enclosure a x) (hb : Enclosure b y) :
    Enclosure (add a b) (x+y) := by
  rcases ha with rfl|ha
  · left; simp [add,ok,invalid]
  rcases hb with rfl|hb
  · left; simp [add,ok,invalid]
  exact Or.inr (I.contains_add ha hb)

private theorem mul_safe {a b : I} {x y : ℝ} (ha : Enclosure a x) (hb : Enclosure b y) :
    Enclosure (mul a b) (x*y) := by
  rcases ha with rfl|ha
  · left; simp [mul,ok,invalid]
  rcases hb with rfl|hb
  · left; simp [mul,ok,invalid]
  exact Or.inr (I.contains_mul ha hb)

private theorem moment_entry (n d j : ℕ) :
    Enclosure ((evenMoments n d).getD j invalid) (gramMoment n (2*j)) := by
  have sz : (evenMoments n d).size=d+1 := by simp [evenMoments]
  by_cases inRange : j<d+1
  · right
    have szj : j<(evenMoments n d).size := by rwa [sz]
    have e : (evenMoments n d).getD j invalid=(evenMoments n d)[j]! := by
      simp [Array.getD,szj]
    rw [e]
    by_cases nz : n=0
    · subst n; exact checked_even_zero_moment d ⟨j,inRange⟩
    · simpa only [gramMoment,gramWeight,if_neg nz] using checked_even_moment n d (Nat.pos_of_ne_zero nz) ⟨j,inRange⟩
  · left; have h : ¬j<(evenMoments n d).size := by rwa [sz]
    simp [Array.getD,h]

private theorem zero_value {p : I} {x : ℝ} (hp : p.Contains x) (a : p.lo=0) (b : p.hi=0) : x=0 := by
  have lo := hp.1; have hi := hp.2
  simp [I.lower,I.upper,a,b] at lo hi; exact le_antisymm hi lo

private theorem cell_sound (n d i j : ℕ) {p q : I} {x y : ℝ} (hx : p.Contains x) (hy : q.Contains y) :
    Enclosure (gramCell (evenMoments n d) i j p q) (x*y*gramMoment n (i+j)) := by
  unfold gramCell
  split
  · rename_i h
    have h' : (p.lo=0 ∧ p.hi=0) ∨ (q.lo=0 ∧ q.hi=0) := by simpa using h
    rcases h' with h|h
    · simpa [zero_value hx h.1 h.2] using zero_safe
    · simpa [zero_value hy h.1 h.2] using zero_safe
  · split
    · rename_i even
      have m := moment_entry n d ((i+j)/2)
      rw [show 2*((i+j)/2)=i+j by omega] at m
      exact mul_safe (Or.inr (I.contains_mul hx hy)) m
    · exact Or.inl rfl

def realFold (term : ℕ → ℝ → ℝ) : ℕ → List ℝ → ℝ
  | _,[] => 0
  | i,a::as => term i a+realFold term (i+1) as

private theorem fold_sound (term : ℕ → I → I) (value : ℕ → ℝ → ℝ)
    (each : ∀ i p x, p.Contains x → Enclosure (term i p) (value i x))
    (i : ℕ) {ps : List I} {xs : List ℝ} (h : List.Forall₂ I.Contains ps xs) :
    Enclosure (gramFold term i ps) (realFold value i xs) := by
  induction h generalizing i with
  | nil => exact zero_safe
  | cons hx _ ih => exact add_safe (each _ _ _ hx) (ih (i+1))

theorem gram_entry_terms (n d : ℕ) (p q : ThreeBox.Box) {xs ys : List ℝ}
    (px : List.Forall₂ I.Contains p.toList xs) (qy : List.Forall₂ I.Contains q.toList ys)
    (valid : ok (gramEntry p q (evenMoments n d))=true) :
    (gramEntry p q (evenMoments n d)).Contains
      (realFold (fun i x => realFold (fun j y => x*y*gramMoment n (i+j)) 0 ys) 0 xs) := by
  have h : Enclosure (gramEntry p q (evenMoments n d)) _ :=
    fold_sound _ _ (fun i _ _ hx => fold_sound _ _ (fun j _ _ hy => cell_sound n d i j hx hy) 0 qy) 0 px
  rcases h with err|h
  · rw [err] at valid; contradiction
  · exact h

end SPA.Global
