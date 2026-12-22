module
public import ThreeSat.Model.Slots
import all ThreeSat.Model.Slots
@[expose] public section


/-! Every public pool has linear size when the opening fraction is fixed.
Thus the pinning estimate applies to one uniformly sampled socket of
each prescribed kind, including repeated kinds. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity
variable {T} {W : Window T.C} {ε : ℝ} {J : Type} [Fintype J]

theorem Runs.largePool (h : T.Runs W ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop, ∀ g, 0 < (T.seen W b).atom g →
      ∀ k, c*((b:ℝ)^8+1) ≤ (T.leftPool k g).card ∧
        c*((b:ℝ)^8+1) ≤ (T.rightPool k g).card := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ T.P.mass univ_nonempty
  let a := ε*T.P.mass j/2
  have ha : 0 < a := half_pos (mul_pos h.range.1 (T.P.pos j))
  have hl (k : T.P.K) : a < ε*T.P.mass k :=
    (half_lt_self (mul_pos h.range.1 (T.P.pos j))).trans_le
      (mul_le_mul_of_nonneg_left (hj k (mem_univ k)) h.range.1.le)
  have hc : ∀ᶠ z in W.region, ∀ k, a < (collect T.P.f (T.openings z.2) k:ℝ) / W.N z.1 ∧
      a < (collect T.P.f (T.flip.openings z.2) k:ℝ) / W.N z.1 :=
    eventually_all.mpr fun k =>
      ((h.scales.publicOpen k).lim.eventually (lt_mem_nhds (hl k))).and
      ((h.flip.scales.publicOpen k).lim.eventually (lt_mem_nhds (hl k)))
  refine ⟨a*W.base/2,half_pos (mul_pos ha W.hbase),?_⟩
  filter_upwards [h.ordinary,W.cut_pos,eventually_across.mp hc,
    W.size.top.eventually (eventually_gt_atTop 0),(power_top (by decide : 8 ≠ 0)).eventually
      (eventually_ge_atTop 1)] with b ho hb hc' ht hh g hg k
  obtain ⟨z,hz,rfl⟩ := seen_cases hg
  have hv := (ho z hz).2.2
  rw [left_count hv,right_count hv]
  obtain ⟨hl,hr⟩ := hc' _ (hb _ (sample_cases hz).1) k
  have he : a*W.base/2*((b:ℝ)^8+1) ≤ a*W.N b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.Nlo b) ha.le)
    nlinarith only [mul_nonneg (mul_pos ha W.hbase).le (sub_nonneg.mpr hh)]
  exact ⟨he.trans ((lt_div_iff₀ ht).mp hl).le,he.trans ((lt_div_iff₀ ht).mp hr).le⟩

theorem Runs.query_cap (h : T.Runs W ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ b in atTop, ∀ g, 0 < (T.seen W b).atom g →
      ∀ u, Cap ((T.query u g).map Prod.fst) (T.indices b) B := by
  obtain ⟨c,hc,hb⟩ := h.largePool
  let B := (T.factor:ℝ)*T.Vmax/c
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [h.ordinary,hb] with b ho hl g hg u
  obtain ⟨z,hz,rfl⟩ := seen_cases hg
  have hx := (ho z hz).1
  obtain ⟨h₁,h₂⟩ := hl _ hg u.2
  have hv {n : ℕ} (hn : c*((b:ℝ)^8+1) ≤ n) :
      0 < n ∧ ((T.universeAt b).card:ℝ)*T.Vmax ≤ B*n := by
    refine ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn),?_⟩
    rw [T.universe_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hB)
    unfold B
    field_simp
    exact le_rfl
  rw [query]
  split
  · have hs := T.open_left u.2 z
    apply Cap.draw_map (card_pos.mp (hv h₁).1) (c := T.Vmax) _ _ (hv h₁).2 hB
    · intro p hp
      have hh := ((T.L.S.mem_slots Prod.fst).mp (hs hp)).1
      simpa [universeAt,leftSlot] using (T.L.range_of (fun i => hx (T.l i)) p.1 hh)
    · intro v
      exact (T.L.fiber_size hs Sum.inl Sum.inl_injective v).trans (Nat.le_add_right _ _)
  · have hs := T.open_right u.2 z
    apply Cap.draw_map (card_pos.mp (hv h₂).1) (c := T.Vmax) _ _ (hv h₂).2 hB
    · intro p hp
      have hh := ((T.R.S.mem_slots Prod.fst).mp (hs hp)).1
      simpa [universeAt,rightSlot] using (T.R.range_of (fun i => hx (T.r i)) p.1 hh)
    · intro v
      exact (T.R.fiber_size hs Sum.inr Sum.inr_injective v).trans (Nat.le_add_left _ _)

def decorrelation (T : Template) {J : Type} [Fintype J]
    (W : Window T.C) (b : ℕ) (g : T.Public) (s : J → T.Slot) :=
  (T.posterior W b g).dependence (fun j => T.colour (s j))

theorem Runs.independence (h : T.Runs W ε) (d : J → T.Kind) :
    Tendsto (fun b => (T.seen W b).E fun g =>
      (T.queries d g).E (T.decorrelation W b g)) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := h.query_cap
  have hl := (T.uniform_limit W J).const_mul (B^Fintype.card J)
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [hb] with b hb
  have hn : 0 ≤ (T.seen W b).E fun g => (T.queries d g).E (T.decorrelation W b g) :=
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1
  rw [Real.norm_eq_abs,abs_of_nonneg hn,uniformError,← Law.E_scale]
  apply Law.E_mono_pos
  intro g hg
  exact Cap.dependence (T.posterior W b g) T.label (T.indices b)
    (fun j => T.query (d j) g) Prod.fst T.paint (fun _ => hb _ hg _)


end Template
end ThreeSat.Model
