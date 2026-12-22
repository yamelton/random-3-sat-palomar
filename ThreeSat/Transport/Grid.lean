module
public import ThreeSat.Weak.Full
import all ThreeSat.Weak.Full
public import ThreeSat.Survey.Adjust
import all ThreeSat.Survey.Adjust
@[expose] public section


/-! A continuous random choice of a nearby cell. Every cell is
charged by the limiting law. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Weak ThreeSat.Tree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Transport


structure Grid (ε : ℝ) where
  pos : 0 < ε
  centers : Finset Rate
  cover : ∀ x : Rate, ∃ y ∈ centers, |x.val-y.val| < ε

variable {ε : ℝ}

theorem grid_exists (hε : 0 < ε) : Nonempty (Grid ε) := by
  let U (y : Rate) := Metric.ball y.val ε
  have hh : Set.Icc (0:ℝ) 1 ⊆ ⋃ y : Rate, U y := by
    intro x hx
    apply Set.mem_iUnion.mpr
    rcases hx.2.eq_or_lt with h|h
    · subst x
      obtain ⟨z,hz,hz'⟩ := exists_between (show max (1-ε) 0 < (1:ℝ) by
        exact max_lt (by linarith) zero_lt_one)
      refine ⟨⟨z,(le_max_right _ _).trans hz.le,hz'⟩,?_⟩
      change dist (1:ℝ) z < ε
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz')]
      linarith only [(le_max_left _ _).trans_lt hz]
    exact ⟨⟨x,hx.1,h⟩,Metric.mem_ball_self hε⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hh
  refine ⟨hε,s,fun x => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (rate_valid x))
  obtain ⟨hy,h⟩ := Set.mem_iUnion.mp hy
  exact ⟨y,hy,by rw [← Real.dist_eq]; exact h⟩

namespace Grid
variable (G : Grid ε)

def tent (ε : ℝ) (x y : Rate) := max 0 (ε - |x.val-y.val|)
def total (x : Rate) := ∑ y ∈ G.centers, tent ε x y

theorem positive (x : Rate) : 0 < G.total x := by
  obtain ⟨y,hy,hh⟩ := G.cover x
  exact sum_pos' (fun _ _ => le_max_left _ _)
    ⟨y,hy,lt_of_lt_of_le (sub_pos.mpr hh) (le_max_right _ _)⟩

def bin (x : Rate) := Law.weighted G.centers (fun y => tent ε x y / G.total x)
  (fun _ => div_nonneg (le_max_left _ _) (G.positive x).le)
  (by rw [← sum_div]; exact div_self (G.positive x).ne')

theorem which (x y : Rate) :
    (G.bin x).atom y = if y ∈ G.centers then tent ε x y / G.total x else 0 := by
  simp [bin,Law.atom,Law.mass,Law.weighted,ind]

theorem near {x y : Rate} (h : 0 < (G.bin x).atom y) :
    y ∈ G.centers ∧ |x.val-y.val| < ε := by
  rw [G.which] at h
  split at h
  · rename_i hy
    refine ⟨hy,sub_pos.mp ?_⟩
    exact (lt_max_iff.mp (by by_contra! h'; exact h.not_ge (div_nonpos_of_nonpos_of_nonneg h' (G.positive x).le) : 0 < max 0 (ε - |x.val-y.val|))).resolve_left (lt_irrefl _)
  · exact (lt_irrefl _ h).elim

theorem cont (y : Rate) (hy : y ∈ G.centers) :
    Continuous (fun x => (G.bin x).atom y) := by
  simp_rw [which,if_pos hy]
  refine Continuous.div ?_ ?_ (fun _ => (G.positive _).ne')
  · unfold tent; fun_prop
  · unfold total tent; fun_prop

def limit (μ : Measure Rate) (y : Rate) := ∫ x, (G.bin x).atom y ∂μ

theorem limit_pos {μ : Measure Rate} [IsProbabilityMeasure μ]
    (hμ : ∀ x, x ∈ μ.support) {y : Rate} (hy : y ∈ G.centers) :
    0 < G.limit μ y := by
  have hm := G.cont y hy
  have hh : 0 < (G.bin y).atom y := by
    rw [which,if_pos hy]
    exact div_pos (by simp [tent,G.pos]) (G.positive _)
  refine (integral_pos_iff_support_of_nonneg
    (f := fun x => (G.bin x).atom y) (fun x => Law.atom_nn _ _)
    (bounded' hm.measurable (fun x => ⟨Law.atom_nn _ _,Law.atom_le _ _⟩))).2 ?_
  exact (Measure.mem_support_iff_forall y).mp (hμ y) _
    (((hm.tendsto y).eventually (lt_mem_nhds hh)).mono fun _ h => ne_of_gt h)

theorem tending {P : ℕ → Law Rate} {μ : Measure Rate} [IsProbabilityMeasure μ]
    (h : Limit P μ) {y : Rate} (hy : y ∈ G.centers) :
    Tendsto (fun n => ((P n).bind G.bin).atom y) atTop (𝓝 (G.limit μ y)) := by
  exact h.integral (G.cont _ hy)
    (fun x => (abs_of_nonneg (Law.atom_nn _ _)).trans_le (Law.atom_le _ _))

end Grid
end ThreeSat.Transport
