module
public import ThreeSat.Model.Tame
import all ThreeSat.Model.Tame
@[expose] public section


/-!
Select a deterministic profile in the final window and a single
intermediate window. The estimate holds for arbitrary pins at each size.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template

variable (T : Template)

def terminal (ε : ℝ) (he : ε ∈ Set.Ioo (0:ℝ) 1) : Window T.C :=
  ⟨T.goal ε,T.active he,1,zero_lt_one,fun _ => 1,fun _ => ⟨le_rfl,le_rfl⟩⟩

theorem terminal_runs {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    T.Runs (T.terminal ε he) ε := ⟨he,rfl⟩

theorem terminal_weights {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (b : ℕ) :
    (T.terminal ε he).weights b = profile (b^8) (T.goal ε) := by
  simp [Window.weights,Window.p,terminal,show along (T.goal ε) 1 = T.goal ε by ext; simp [along]]

theorem select_one {W : Window T.C} {b : ℕ} (h : W.bad b < 1)
    (hg : ∀ x, W.keep b x → T.fitsBox b x ∧ T.room x) (I : T.Indices) :
    ∃ x, W.keep b x ∧ (1-W.bad b) * T.loss x ≤ (W.weights b).E (T.H I b) + T.budget I := by
  let P := W.weights b
  let G := W.keep b
  let D := P.support.filter G
  have hp : P.mass G = 1 - W.bad b := by
    have H : P.mass G + W.bad b = 1 := by
      change P.E _ + P.E _ = _
      rw [← Law.E_add,← P.E_const 1]
      apply P.E_congr
      intro x
      by_cases hx : G x <;> simp only [show W.keep b x = G x by rfl,hx] <;> simp
    linarith only [H]
  have hn : D.Nonempty := by
    obtain ⟨x,hx,hg⟩ := (P.mass_pos_iff G).mp (hp.symm ▸ sub_pos.mpr h)
    exact ⟨x,mem_filter.mpr ⟨(P.mem _).mpr hx,hg⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image D T.loss hn
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  rw [← hp,Law.mass,← Law.E_mul,← P.E_const (T.budget I),← Law.E_add]
  apply Law.E_mono_pos
  intro y hy
  by_cases hw : G y
  · rw [ind_true hw,one_mul,T.H_eq (hg y hw).1 (hg y hw).2]
    exact (hmin _ (mem_filter.mpr ⟨(P.mem _).mpr hy,hw⟩)).trans
      (sub_le_iff_le_add.mp (T.cost_bounds I y).1)
  · rw [ind_false hw,zero_mul]
    linarith only [T.low I b y]

def derivative (W : Window T.C) (I : ℕ → T.Indices) (b : ℕ) :=
  (W.weights b).E (generator (T.H (I b) b)) / W.N b

theorem slope {ε a : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (I : ℕ → T.Indices) :
    ∃ W : Window T.C, T.Runs W ε ∧ W.base = a ∧ ∀ b : ℕ,
      (profile (b^8) (T.goal ε)).E (T.H (I b) b) / (b:ℝ)^8 ≤
        a * T.income + (1-a) * T.derivative W I b := by
  have hv : valid (T.goal ε) := fun i => Set.Ioo_subset_Icc_self (T.active he i)
  choose t ht H using fun b : ℕ => Scale.slope hv ha (b^8) (T.H (I b) b)
  let W : Window T.C := ⟨T.goal ε,T.active he,a,ha.1,t,
    fun b => Set.Ioo_subset_Icc_self (ht b)⟩
  refine ⟨W,⟨he,rfl⟩,rfl,fun b => ?_⟩
  have hs := T.H_mean (valid_along hv (Set.Ioo_subset_Icc_self ha)) (I b) b
    (a := a) (by simp [along]) (by simp [along])
  rw [H,add_div]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
    have hp : 0 ≤ T.income := by
      have hv : 0 ≤ T.L.massVolume := sum_nonneg fun x _ =>
        mul_nonneg (T.L.active x).1.le (Nat.cast_nonneg _)
      have hw : 0 ≤ T.R.massVolume := sum_nonneg fun x _ =>
        mul_nonneg (T.R.active x).1.le (Nat.cast_nonneg _)
      exact mul_nonneg (add_nonneg hv hw)
        (log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.P.I)))
    rcases Nat.eq_zero_or_pos b with h|h
    · simp [h,mul_nonneg ha.1.le hp]
    · rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  · unfold derivative
    change _ = (1-a) * ((profile (b^8) (along (T.goal ε) (t b))).E
        (generator (T.H (I b) b)) / ((b:ℝ)^8 * t b))
    ring

theorem selection {ε a : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (I : ℕ → T.Indices) :
    ∃ (W : Window T.C) (x : ℕ → T.Profile), T.Runs W ε ∧ W.base = a ∧
      T.Scales ε atTop amp (fun b : ℕ => (b:ℝ)^8) x ∧
      ∀ᶠ b in atTop, (1-(T.terminal ε he).bad b) * (T.loss (x b)/(b:ℝ)^8) ≤
        a*T.income + (1-a)*T.derivative W I b + T.budget (I b)/(b:ℝ)^8 := by
  obtain ⟨W,hW,hb,hD⟩ := T.slope he ha I
  let Q := T.terminal ε he
  have H : ∀ᶠ b in atTop, ∃ x, Q.keep b x ∧ (1-Q.bad b) * T.loss x ≤
      (Q.weights b).E (T.H (I b) b) + T.budget (I b) := by
    filter_upwards [Q.rare.lim.eventually (gt_mem_nhds zero_lt_one),
      eventually_across.mp (Runs.inside Q),
      eventually_across.mp (T.terminal_runs he).scales.slack] with b h h₁ h₂
    exact T.select_one h (fun x hx => ⟨h₁ x hx,(h₂ x hx).2.1⟩) _
  let x (b : ℕ) := if h : ∃ x, Q.keep b x ∧ (1-Q.bad b) * T.loss x ≤
      (Q.weights b).E (T.H (I b) b) + T.budget (I b) then h.choose else 0
  have hx : ∀ᶠ b in atTop, Q.keep b (x b) ∧ (1-Q.bad b)*T.loss (x b) ≤
      (Q.weights b).E (T.H (I b) b) + T.budget (I b) := by
    filter_upwards [H] with b h
    simpa only [x,dif_pos h] using h.choose_spec
  refine ⟨W,x,hW,hb,?_,?_⟩
  · have ht : Tendsto (fun b => (b,x b)) atTop Q.region := by
      apply tendsto_iff_forall_eventually_mem.mpr
      intro s hs
      filter_upwards [eventually_across.mp (show ∀ᶠ z in Q.region, z ∈ s from hs),hx] with b h h'
      exact h (x b) h'.1
    have ht' : Q.N = fun b : ℕ => (b:ℝ)^8 := by ext; simp [Q,Window.N,terminal]
    refine ⟨he,by rw [← ht']; exact Q.size,fun i => ?_⟩
    have hi := (Q.fast i).comp ht
    simpa only [Function.comp_def,ht'] using! hi
  · filter_upwards [hx] with b h
    have h' := div_le_div_of_nonneg_right h.2 (show 0 ≤ (b:ℝ)^8 by positivity)
    rw [add_div,mul_div_assoc,show Q.weights b = _ from T.terminal_weights he b] at h'
    exact h'.trans (add_le_add (hD _) le_rfl)

end Template
end ThreeSat.Model
