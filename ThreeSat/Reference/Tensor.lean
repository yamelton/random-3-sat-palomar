module
public import ThreeSat.Reference.Measure
import all ThreeSat.Reference.Measure
public import ThreeSat.Reference.Distribution
import all ThreeSat.Reference.Distribution
@[expose] public section


/-! Exact product laws for the dyadic survey, including the independent
pair of messages on an incoming clause and a triple for the score. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability

def singles (L : Atoms) : Rule := L.map fun p => (p.1,p.2)
def cross (L R : Rule) : Rule :=
  L.flatMap fun p => R.map fun q => (p.1*q.1,p.2*q.2)
def two (L : Atoms) := cross (singles L) (singles L)
def three (L : Atoms) := cross (two L) (singles L)

theorem mass_cross (L R : Rule) : mass (cross L R) = mass L * mass R := by
  induction L with
  | nil => simp [cross,mass]
  | cons p L ih =>
    have hh : mass (R.map fun q => (p.1*q.1,p.2*q.2)) = p.2*mass R := by
      clear ih
      induction R with
      | nil => simp [mass]
      | cons q R h =>
        simp only [mass,List.map_cons,List.sum_cons,mul_add] at h ⊢
        rw [h]
    rw [show cross (p::L) R = (R.map fun q => (p.1*q.1,p.2*q.2)) ++ cross L R from rfl,
      show ∀ a b, mass (a++b) = mass a + mass b by simp [mass],hh,ih,
      show mass (p::L) = p.2+mass L by simp [mass],add_mul]

theorem on_cross {L R : Rule} {D E : ℤ} (h : OnMsg D L) (k : OnMsg E R) :
    OnMsg (D*E) (cross L R) := by
  intro p hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,b,c⟩ := h x hx
  obtain ⟨d,e,f⟩ := k y hy
  exact ⟨mul_nonneg a d,(mul_le_mul_of_nonneg_right b.le d).trans_lt
    (mul_lt_mul_of_pos_left e (a.trans_lt b)),mul_nonneg c f⟩

theorem cross_pow (D E : ℤ) (L R : Rule) (i : ℕ) :
    eval (D*E) (cross L R) (·^i) = eval D L (·^i)*eval E R (·^i) := by
  induction L with
  | nil => simp [cross]
  | cons p L ih =>
    rw [show cross (p::L) R = (R.map fun q => (p.1*q.1,p.2*q.2)) ++ cross L R from rfl,
      eval_append,ih,eval_cons,add_mul]
    congr 1
    clear ih
    induction R with
    | nil => simp
    | cons q R h =>
      rw [List.map_cons,eval_cons,eval_cons,h,mul_add]
      simp only [Int.cast_mul,← div_mul_div_comm,mul_pow]
      ring

theorem cross_mom (D E : ℤ) (L R : Rule) (i : ℕ) :
    average (D*E) (cross L R) (·^i) = average D L (·^i)*average E R (·^i) := by
  rw [Propagation.average,mass_cross,Int.cast_mul,cross_pow,← div_mul_div_comm]
  rfl

theorem to_marks (L : Atoms) (f : ℝ → ℝ) :
    eval square (marks L) f = (2:ℝ)^20 * eval square (two L) (fun u => f (1-u)) := by
  have hw (R : Rule) :
      eval square (R.map fun p => (square-p.1,p.2*2^20)) f =
        (2:ℝ)^20 * eval square R (fun u => f (1-u)) := by
    induction R with
    | nil => simp
    | cons p R ih =>
      rw [List.map_cons,eval_cons,ih,eval_cons,mul_add]
      have hp : (0:ℝ) < square := by exact_mod_cast square_pos
      push_cast
      rw [sub_div,div_self hp.ne']
      ring
  rw [← hw]
  simp only [marks,two,cross,singles,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]

structure Survey (μ : Measure Msg) (L : Atoms) : Prop where
  sites : OnMsg unit (singles L)
  total : mass (singles L) = unit
  moments : ∀ i, moment μ i = average unit (singles L) (·^i)

theorem unit_pos : 0 < unit := by norm_num [unit]
theorem unit_sq : unit * unit = square := by norm_num [unit,square]

variable {μ ν : Measure Msg} {L : Atoms}

theorem Survey.realizes [IsProbabilityMeasure ν] (h : Survey μ L)
    (hν : ∀ i, moment ν i = (moment μ i)^2) : Realizes ν L := by
  have he (i : ℕ) : moment ν i = average (unit*unit) (two L) (·^i) := by
    rw [hν,h.moments,pow_two,two,cross_mom]
  have hw : mass (two L) = square := by rw [two,mass_cross,h.total,unit_sq]
  intro f
  rw [by_moments (mul_pos unit_pos unit_pos) (on_cross h.sites h.sites)
    (show 0 < mass (two L) by rw [hw]; exact square_pos) he (fun v => f (1-v)),
    Propagation.average,← two,hw,unit_sq,act]
  simp only [one_mul,to_marks]
  norm_num [scale,square]
  ring

theorem Survey.triple [IsProbabilityMeasure ν] (h : Survey μ L)
    (hν : ∀ i, moment ν i = (moment μ i)^3) (f : ℝ → ℝ) :
    (∫ x : Msg, f x.val ∂ν) = average (square*unit) (three L) f := by
  rw [← unit_sq]
  apply by_moments (mul_pos (mul_pos unit_pos unit_pos) unit_pos)
    (on_cross (on_cross h.sites h.sites) h.sites)
  · rw [mass_cross,mass_cross,h.total]
    exact mul_pos (mul_pos unit_pos unit_pos) unit_pos
  intro i
  rw [hν,h.moments,cross_mom,cross_mom]
  ring

end ThreeSat.Reference
