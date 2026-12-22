module
public import ThreeSat.Encode.Growth
import all ThreeSat.Encode.Growth
public import ThreeSat.Model.Fixed
import all ThreeSat.Model.Fixed
@[expose] public section


/-! Reduction from the iid clause model to finite templates with a
bound on the surviving risk and a fixed-array inequality. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {T : Template}

open OAI.DilutedSpinGlass

namespace Format

variable (F : Format T)

/-- In an arbitrary sequence of near-target profiles, the formula has
few violations on average. No bounds on the public entropy are in this condition. -/
def EnergyBound (E : ℝ) :=
  ∀ (N : ℕ → ℝ) (x : ℕ → T.Profile), Growth T atTop N x →
    (∀ i, T.slack (x i)) → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    ∀ n m, ∀ [NeZero n] [NeZero m], numVars T (x i) = n → clauses T (x i) = m →
      (F.iidLaw (x i) n m).expect energy / N i ≤ E + η

/-- All rates in this predicate are per unit of the template scale. -/
structure Works (r δ a D E : ℝ) : Prop where
  read : F.D.Readable
  support : F.EnergyBound E
  fixed : T.FixedBound D
  openFlag : a ∈ Set.Ioo (0:ℝ) 1
  density : |clauseMass T - r * variableMass T| < δ * variableMass T
  entropy : F.cost a + D < δ * variableMass T
  few : E < δ * variableMass T

variable {F} {r δ a D E : ℝ}

theorem Works.finite (h : F.Works r δ a D E) (M : ℕ) :
    ∃ n m : ℕ, ∃ _ : NeZero n, M ≤ n ∧ |(m:ℝ)-r*n| ≤ δ*n ∧
      ∃ P : FiniteLaw (Instance n m), KL P FiniteLaw.uniform ≤ δ*n ∧ P.expect energy ≤ δ*n := by
  obtain ⟨b,x,hb,hx,hs,hc⟩ := T.cost_of_planting h.fixed
  let N := fun i => (b i:ℝ)
  have hg : Growth T atTop N x := ⟨tendsto_natCast_atTop_atTop.comp hb,hs⟩
  have he := (overhead_zero T).eventually (gt_mem_nhds
    (by linarith only [h.entropy] : (0:ℝ) < δ * variableMass T - F.cost a - D))
  obtain ⟨p,hp,hp'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and he).exists
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min
    (show 0 < δ * variableMass T - E by linarith only [h.few])
    (show 0 < δ * variableMass T - F.cost a - overhead T p - D by linarith only [hp']))
  obtain ⟨hj,hk⟩ := lt_min_iff.mp hη'
  have hu := hg.n.const_mul δ
  have hd := (hg.m.sub (hg.n.const_mul r)).abs.eventually_lt hu h.density
  have hK := ((hg.price F a p).add_const (D+η)).eventually_lt hu (by linarith only [hk])
  have hE := hu.eventually (lt_mem_nhds (show E+η < δ * variableMass T by linarith only [hj]))
  obtain ⟨i,hN,hn,hm,hM,ht,ht',ht'',hg',hc'⟩ :=
    ((hg.top.eventually (eventually_gt_atTop 0)).and
    ((hg.n_top.eventually (eventually_gt_atTop 0)).and
    ((hg.m_top.eventually (eventually_gt_atTop 0)).and
    ((hg.n_top.eventually (eventually_ge_atTop M)).and
    (hd.and (hK.and (hE.and ((h.support N x hg hx η hη).and (hc η hη))))))))).exists
  let n := numVars T (x i)
  let m := clauses T (x i)
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  refine ⟨n,m,inferInstance,hM,?_,F.iidLaw (x i) n m,?_,?_⟩
  · rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hN,← mul_div_assoc] at ht
    exact ((div_lt_div_iff_of_pos_right hN).mp ht).le
  · have hh := div_le_div_of_nonneg_right
      (F.entropy (hx i).2.1 (n := n) (m := m) rfl rfl h.read h.openFlag hp) hN.le
    rw [add_div] at hh
    rw [← mul_div_assoc] at ht'
    exact (div_le_div_iff_of_pos_right hN).mp (hh.trans
      ((add_le_add le_rfl hc').trans ht'.le))
  · rw [← mul_div_assoc] at ht''
    exact (div_le_div_iff_of_pos_right hN).mp ((hg' n m rfl rfl).trans ht''.le)

end Format

def Approximation (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (T : Template) (F : Format T) (a D E : ℝ), F.Works r δ a D E

theorem Approximation.cheap {r : ℝ} (h : Approximation r) : CheapPlanting r := by
  intro δ hδ M
  obtain ⟨_,_,_,_,_,hf⟩ := h δ hδ
  exact hf.finite M

end ThreeSat.Encode

