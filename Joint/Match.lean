module
public import Joint.EnergyLimits
import all Joint.EnergyLimits
public import Joint.Poisson
import all Joint.Poisson
@[expose] public section


/-! Specializations to k=3 of arXiv:2612.21251v1, Theorem 1.1 and
Proposition 7.4. Sampling and ProperEnergy quantify over *all*
sequences with the given limiting density. The last theorem writes out
the common floor convention at the critical density. -/

open Filter MeasureTheory
open scoped Topology
noncomputable section

namespace Random3SAT.Joint
open Unified Unified.Quotient Unified.ConcreteSite

def Theorem_1_1 : Prop :=
  IsLeast PoissonValues alphaVar ∧ Threshold alphaVar ∧ Sampling alphaVar ∧
  ProperEnergy alphaVar ∧ |alphaVar - 426678429402444381061/10^20| < 4/10^21

def Proposition_7_4 : Prop :=
  (∀ r : ℝ, Prediction r ↔ r = alphaVar) ∧
  AllMinimizers alphaVar ∧
  ∀ (μ : ℕ → Survey) (ν : Survey), Iterates alphaVar μ → Tendsto μ atTop (𝓝 ν) →
    ∃ y : Literal, law y = ν ∧ ZeroSurvey site (by decide : 0 < 2) alphaVar y ∧
      (generated alphaVar y).val ≠ 0 ∧ R3 (generated alphaVar y) = alphaVar

theorem of_paper (H : Paper) : Theorem_1_1 ∧ Proposition_7_4 := by
  obtain ⟨cl,_,_,_,_,_,concl⟩ := H
  obtain ⟨r,hp,uniq⟩ := cl.1
  have ht := (cl.2.1 r).mp hp
  obtain ⟨bound,sampling,_,_,_,sel⟩ := concl r hp
  obtain ⟨μ,ν,hi,hc,_⟩ := hp.2
  obtain ⟨hl,he,hall⟩ := attained ht (sel μ ν hi hc)
  unfold Theorem_1_1 Proposition_7_4
  rw [poisson_values,he]
  refine ⟨⟨hl,ht,sampling,energy_of_threshold ht,bound⟩,
    fun a => ⟨uniq a,fun e => e.symm ▸ hp⟩,hall,?_⟩
  exact fun u v hu hv => selected_minimizer ht.1 (sel u v hu hv)

theorem alpha_formula : alphaVar = sInf PoissonValues := by
  rw [poisson_values]
  rfl

theorem critical (h : Theorem_1_1) :
    Tendsto (fun n : ℕ => meanPerVariable (@violations n ⌊alphaVar*n⌋₊) n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => meanPerVariable (@setViolations n ⌊alphaVar*n⌋₊) n) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => frequency (@violations n ⌊alphaVar*n⌋₊)
        (fun v => ε*n < v)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => frequency (@setViolations n ⌊alphaVar*n⌋₊)
        (fun v => ε*n < v)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (⌊alphaVar*n⌋₊:ℝ) / n) atTop (𝓝 alphaVar) :=
    (tendsto_nat_floor_mul_div_atTop h.2.1.1.le).comp tendsto_natCast_atTop_atTop
  exact (h.2.2.2.1 _ _ hc).1 le_rfl

end Random3SAT.Joint
