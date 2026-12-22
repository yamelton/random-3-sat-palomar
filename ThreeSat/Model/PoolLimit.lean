module
public import ThreeSat.Model.PoolEdit
import all ThreeSat.Model.PoolEdit
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def poolShift (a : T.L.A) (u : T.Kind) (z : T.Record) :=
  (T.query u (T.oldAt a z)).tv (T.query u (T.showAll z))

variable {T} {a : T.L.A} {z : T.Record} {W : Window T.C} {ε : ℝ} {b : ℕ}

theorem large_old {k : T.P.K} (h : T.slack z.1) (hv : T.Valid z.1 z.2.2)
    (hl : T.L.S.width a < (T.leftPool k (T.showAll z)).card)
    (hr : 0 < (T.rightPool k (T.showAll z)).card) :
    (T.leftPool k (T.oldAt a z)).Nonempty ∧ (T.rightPool k (T.oldAt a z)).Nonempty := by
  have he := (left_edit h a k).2
  exact ⟨card_pos.mp (by omega),(card_pos.mp hr).mono (right_edit hv a k).1⟩

theorem pool_change {u : T.Kind} (h : T.slack z.1) (hv : T.Valid z.1 z.2.2)
    {c : ℝ} (hc : (T.L.S.width a:ℝ) < c)
    (hl : c ≤ (T.leftPool u.2 (T.showAll z)).card)
    (hr : c ≤ (T.rightPool u.2 (T.showAll z)).card) :
    T.poolShift a u z ≤ (T.L.S.width a:ℝ) / c := by
  have hp := (Nat.cast_nonneg _).trans_lt hc
  have he := large_old (a := a) h hv (Nat.cast_lt.mp (hc.trans_le hl))
    (Nat.cast_pos.mp (hp.trans_le hr))
  rw [poolShift,query,query]
  split
  · have H := left_edit h a u.2
    exact (Law.tv_map _ _ _).trans ((edit_cost he.1 H.1 H.2).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hl))
  · have H := right_edit hv a u.2
    rw [Law.tv_comm]
    exact (Law.tv_map _ _ _).trans ((edit_cost (card_pos.mp (Nat.cast_pos.mp (hp.trans_le hr)))
      H.1 H.2).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp
        (hr.trans (Nat.cast_le.mpr (card_le_card H.1)))))

theorem old_avoids (h : T.slack z.1) {u : T.Kind}
    (hp : (T.leftPool u.2 (T.oldAt a z)).Nonempty) {p : T.Slot}
    (hz : 0 < (T.query u (T.oldAt a z)).atom p) : p.1 ≠ .inl (T.last a z.1) := by
  rw [query] at hz
  split at hz
  · obtain ⟨s,hs,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
    have hu := T.open_left _ (T.old a z) ((Law.draw_pos hp _).mp hs)
    have hm := ((T.L.S.mem_slots Prod.fst).mp hu).1
    intro he
    have he' : s.1 = T.last a z.1 := Sum.inl.inj he
    rw [he'] at hm
    exact T.last_new h (T.picked a z.1 z.2.2) hm
  · obtain ⟨s,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
    exact Sum.inr_ne_inl

namespace Runs
variable (h : T.Runs W ε)
include h

theorem pool_limits (a : T.L.A) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ b in atTop,
    ∀ z, 0 < (T.sample W b).atom z → ∀ u, T.poolShift a u z ≤ r b ∧
      (T.leftPool u.2 (T.oldAt a z)).Nonempty := by
  obtain ⟨c,hc,hb⟩ := h.largePool
  have ht := (tendsto_atTop_mono (fun b : ℕ =>
    le_add_of_nonneg_right (a := (b:ℝ)^8) zero_le_one) (power_top (by decide : 8 ≠ 0))).const_mul_atTop hc
  refine ⟨_,ht.const_div_atTop (T.L.S.width a:ℝ),?_⟩
  filter_upwards [hb,h.ordinary,ht.eventually (eventually_gt_atTop (T.L.S.width a:ℝ))] with
    b hl ho hc' z hz u
  obtain ⟨_,hs,hv⟩ := ho z hz
  obtain ⟨h₁,h₂⟩ := hl _ (hz.trans_le ((T.sample W b).atom_le_map T.showAll z)) u.2
  exact ⟨pool_change hs hv hc' h₁ h₂,(large_old hs hv (Nat.cast_lt.mp (hc'.trans_le h₁))
    (Nat.cast_pos.mp (((Nat.cast_nonneg _).trans_lt hc').trans_le h₂))).1⟩

theorem pool_shift (a : T.L.A) (u : T.Kind) :
    Tendsto (fun b => (T.sample W b).E (T.poolShift a u)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := h.pool_limits a
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [hg] with b hb
  have hn : 0 ≤ (T.sample W b).E (T.poolShift a u) :=
    Law.E_nonneg _ (fun _ => (Law.tv_range _ _).1)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact Law.E_le _ fun z hz => (hb z hz u).1

end Runs

end Template
end ThreeSat.Model
