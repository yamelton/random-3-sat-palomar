module
public import ThreeSat.Local.Criterion
import all ThreeSat.Local.Criterion
public import ThreeSat.Stability.Distribution
import all ThreeSat.Stability.Distribution
@[expose] public section


/-! Independent requests and the probability of a consistent star. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

abbrev Rate := Stability.Msg
abbrev Rates := Row Rate
abbrev Bits := Row Bool

instance : Inhabited Rate := ⟨⟨0,le_rfl,zero_lt_one⟩⟩

def val (p : Rates) (i : ℕ) := (p i : ℝ)
def valid (p : Row ℝ) := ∀ i, Valid (p i)
theorem rate_valid (t : Rate) : Valid t := ⟨t.2.1,t.2.2.le⟩
theorem val_valid (p : Rates) : valid (val p) := fun i => rate_valid (p i)

def bits (s : Finset ℕ) (p : Row ℝ) := Law.batch s (fun i => Scale.coin (p i))
def silent (s : Finset ℕ) (a : Board) (d : Bool) (x : Bits) :=
  ∀ i ∈ s, a.sign i = d → x i = false
def full (s : Finset ℕ) (x : Bits) := ∀ i ∈ s, x i = true
def clean (b : Bool) (a : Board) (x : Bits) :=
  if b then silent a.ports a true x ∨ silent a.ports a false x
  else ¬full a.ports x
def absent (s : Finset ℕ) (a : Board) (d : Bool) (p : Row ℝ) :=
  ∏ i ∈ s, if a.sign i = d then 1-p i else 1
def charge (b : Bool) (a : Board) (p : Row ℝ) :=
  if b then Stability.norm (absent a.ports a true p) (absent a.ports a false p)
  else 1-∏ i ∈ a.ports, p i

theorem ind_all (s : Finset ℕ) (E : ℕ → Prop) :
    ind (∀ i ∈ s, E i) = ∏ i ∈ s, ind (E i) := by
  rw [← prod_coe_sort s (fun i => ind (E i)),← Law.ind_all]
  simp

theorem ind_not (E : Prop) : ind (¬E) = 1-ind E := by by_cases h : E <;> simp [h]

theorem ind_or (E F : Prop) : ind (E ∨ F) = ind E + ind F - ind (E ∧ F) := by
  by_cases he : E <;> by_cases hf : F <;> simp [he,hf]

variable {p : Row ℝ} (hp : valid p)
include hp in
theorem prob_full (s : Finset ℕ) :
    (bits s p).mass (full s) = ∏ i ∈ s, p i := by
  simp only [Law.mass,full,ind_all,bits]
  rw [Law.batch_prod s _ (fun _ x => ind (x = true))]
  simp [Scale.coin_E (hp _)]

include hp in
theorem prob_silent (s : Finset ℕ) (a : Board) (d : Bool) :
    (bits s p).mass (silent s a d) = absent s a d p := by
  simp only [Law.mass,silent,ind_all,bits]
  rw [Law.batch_prod s _ (fun i x => ind (a.sign i = d → x = false))]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : a.sign i = d <;> simp [Scale.coin_E (hp _),h]

theorem silent_both (s : Finset ℕ) (a : Board) (d : Bool) (x : Bits) :
    (silent s a d x ∧ silent s a (!d) x) ↔ ∀ i ∈ s, x i = false := by
  constructor
  · intro h i hi
    have hu := h.1 i hi
    have hv := h.2 i hi
    cases d <;> cases ht : a.sign i <;> simp_all
  · exact fun h => ⟨fun i hi _ => h i hi,fun i hi _ => h i hi⟩

include hp in
theorem prob_both (s : Finset ℕ) (a : Board) (d : Bool) :
    (bits s p).mass (fun x => silent s a d x ∧ silent s a (!d) x) =
    absent s a d p * absent s a (!d) p := by
  simp only [Law.mass,silent_both,ind_all,bits,absent]
  rw [Law.batch_prod s _ (fun _ x => ind (x = false)),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases d <;> cases a.sign i <;> simp [Scale.coin_E (hp _)]

include hp in
theorem prob_clean (b : Bool) (a : Board) :
    (bits a.ports p).mass (clean b a) = charge b a p := by
  cases b
  · simp only [clean,Bool.false_eq_true,if_false,Law.mass,ind_not,Law.E_sub,Law.E_const,charge]
    exact congrArg ((1:ℝ)-·) (prob_full hp _)
  · simp only [clean,if_true,Law.mass,ind_or,Law.E_sub,Law.E_add,charge,Stability.norm]
    exact congrArg₂ (·-·) (congrArg₂ (·+·) (prob_silent hp _ _ _) (prob_silent hp _ _ _))
      (prob_both hp _ _ true)

theorem absent_range (s : Finset ℕ) (a : Board) (d : Bool) (p : Rates) :
    absent s a d (val p) ∈ Set.Ioc (0:ℝ) 1 := by
  have hr (i : ℕ) : (if a.sign i = d then 1 - val p i else 1) ∈ Set.Ioc (0:ℝ) 1 := by
    split
    · exact ⟨sub_pos.mpr (p i).2.2,sub_le_self _ (p i).2.1⟩
    · exact ⟨zero_lt_one,le_rfl⟩
  exact ⟨prod_pos fun i _ => (hr i).1,prod_le_one₀ (fun i _ => (hr i).1.le)
    (fun i _ => (hr i).2)⟩

theorem prod_range {s : Finset ℕ} (h : s.Nonempty) (p : Rates) :
    (∏ i ∈ s, val p i) ∈ Set.Ico (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := h
  have hh := ok_prod (s := s.erase i) (f := val p) (fun j _ => val_valid p j)
  rw [← mul_prod_erase _ _ hi]
  exact ⟨mul_nonneg (p i).2.1 hh.1,(mul_le_of_le_one_right (p i).2.1 hh.2).trans_lt (p i).2.2⟩

def Good (b : Bool) (a : Board) := b = false → a.n = 3

theorem charge_pos {b : Bool} {a : Board} (ha : Good b a) (p : Rates) :
    0 < charge b a (val p) := by
  cases b
  · exact sub_pos.mpr (prod_range (s := a.ports)
      (by simp [Board.ports,ha rfl]) p).2
  · exact Stability.norm_pos (absent_range _ _ _ _) (absent_range _ _ _ _)

end ThreeSat.Survey
