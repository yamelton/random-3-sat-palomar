module
public import ThreeSat.Quadrature.Cell
import all ThreeSat.Quadrature.Cell
@[expose] public section


/-! Integer-weighted quadrature on a single multiplicative cell.
D is the positive common denominator of the abscissae. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Quadrature

open ThreeSat.Tree


abbrev Point := ℤ × ℤ
abbrev Rule := List Point

-- Supply zero explicitly so the program only needs the additive operation.
def mass (L : Rule) := @List.sum ℤ Int.instAdd ⟨Int.ofNat 0⟩ (L.map Prod.snd)
def variation (L : Rule) := @List.sum ℤ Int.instAdd ⟨Int.ofNat 0⟩ (L.map fun p => |p.2|)

noncomputable def eval (D : ℤ) (L : Rule) (f : ℝ → ℝ) :=
  (L.map fun p => (p.2:ℝ)*f (p.1/D)).sum

def center (D : ℤ) (e : Point) : Point :=
  (e.1, e.2*(4*e.1-3*D)/(3*D))

def localCost (D : ℤ) : ℕ → Rule → ℤ
  | 0,L => 2 * variation L
  | n+1,L => |mass L| + 2*L.length + localCost D n (L.map (center D))

def fits (D : ℤ) (L : Rule) : Prop := ∀ p ∈ L, D ≤ 2*p.1 ∧ p.1 ≤ D

variable {D : ℤ} {L : Rule}

theorem ediv_bound (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ)/b - ↑(a / b)| ≤ 1 := by
  have h₁ : (↑(a / b):ℝ)*b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h₂ : (a:ℝ) < (↑(a / b)+1 : ℝ)*b := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hh := (le_div_iff₀ hb').mpr h₁
  rw [← div_lt_iff₀] at h₂
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]; linarith
  · exact hb'

theorem loc {p : Point} (hd : 0 < D) (hp : D ≤ 2*p.1 ∧ p.1 ≤ D) :
    (p.1:ℝ)/D ∈ cell := by
  have hh : (0:ℝ) < D := by exact_mod_cast hd
  refine ⟨(le_div_iff₀ hh).mpr ?_, (div_le_one hh).mpr (by exact_mod_cast hp.2)⟩
  have : (D:ℝ) ≤ 2*p.1 := by exact_mod_cast hp.1
  linarith

theorem center_error (hd : 0 < D) (p : Point) :
    |(p.2:ℝ)*coord (p.1/D) - (center D p).2| ≤ 1 := by
  have h := ediv_bound (p.2*(4*p.1-3*D)) (3*D) (by omega)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at h
  rw [show (p.2:ℝ)*coord (p.1/D) = (p.2:ℝ)*(4*p.1-3*D)/(3*D) by
    rw [coord]; field_simp]
  exact h

@[simp] theorem eval_cons (D : ℤ) (L : Rule) (p : Point) (f : ℝ → ℝ) :
    eval D (p::L) f = (p.2:ℝ)*f (p.1/D)+eval D L f := by simp [eval]
@[simp] theorem eval_nil (D : ℤ) (f : ℝ → ℝ) : eval D [] f = 0 := by simp [eval]
@[simp] theorem eval_append (D : ℤ) (L R : Rule) (f : ℝ → ℝ) :
    eval D (L++R) f = eval D L f + eval D R f := by simp [eval]

theorem eval_le {M : ℝ} {f : ℝ → ℝ} (L : Rule)
    (h : ∀ p ∈ L, |f (p.1/D)| ≤ M) :
    |eval D L f| ≤ (variation L:ℝ)*M := by
  induction L with
  | nil => simp [variation]
  | cons p L ih =>
    rw [eval_cons,show variation (p::L) = |p.2|+variation L by simp [variation],
      Int.cast_add,Int.cast_abs,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) (abs_nonneg _)

theorem fits_cons {p : Point} (h : fits D (p::L)) : fits D L :=
  fun _ hx => h _ (List.mem_cons_of_mem _ hx)

theorem fits_center (h : fits D L) : fits D (L.map (center D)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem eval_error {a M : ℝ} {f g : ℝ → ℝ} (hd : 0 < D) (h : fits D L)
    (hg : Local g M) (he : ∀ x ∈ cell, f x = a+coord x*g x) :
    |eval D L f - ((mass L:ℝ)*a+eval D (L.map (center D)) g)| ≤ 2*L.length*M := by
  induction L with
  | nil => simp [mass]
  | cons p L ih =>
    have hp := loc hd (h p (List.mem_cons_self ..))
    have hh := mul_le_mul (center_error hd p) (hg.bound hp) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hh
    rw [List.map_cons,eval_cons,eval_cons,he _ hp,show mass (p::L) = p.2+mass L by simp [mass],
      Int.cast_add,List.length_cons,Nat.cast_succ]
    have hx := abs_le.mp (ih (fits_cons h))
    have hv := abs_le.mp hh
    dsimp only [center] at *
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hv.1,hv.2]

theorem sound {M : ℝ} {f : ℝ → ℝ} (hd : 0 < D) (h : fits D L) (hf : Local f M) (n : ℕ) :
    |eval D L f| ≤ (localCost D n L:ℝ)*M := by
  induction n generalizing f L with
  | zero =>
    rw [localCost,Int.cast_mul,Int.cast_ofNat,mul_comm (2:ℝ),mul_assoc]
    exact eval_le L (fun p hp => hf.bound (loc hd (h p hp)))
  | succ n ih =>
    obtain ⟨a,g,ha,hg,he⟩ := hf.extract
    have hh := eval_error hd h hg he
    have h₁ := (abs_mul (mass L:ℝ) a).le.trans
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    have h₂ := ih (fits_center h) hg
    have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    rw [localCost,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_abs]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end ThreeSat.Quadrature
