module
public import ThreeSat.Model.Readings
import all ThreeSat.Model.Readings
public import ThreeSat.Model.PoolLimit
import all ThreeSat.Model.PoolLimit
public import ThreeSat.Model.Smooth
import all ThreeSat.Model.Smooth
@[expose] public section


/-! The empirical posterior array changes negligibly in a deletion. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def movement (W : Window T.C) (b : ℕ) (a : T.L.A) (u : T.Kind) (z : T.Record) :=
  (T.query u (T.oldAt a z)).E fun p =>
    (T.message W b (T.oldAt a z) p).tv (T.message W b (T.showAll z) p)

def displacement (W : Window T.C) (b : ℕ) (a : T.L.A) (z : T.Record) :=
  T.samplingCost (fun u => T.query u (T.oldAt a z)) (fun u => T.query u (T.showAll z))
    (T.message W b (T.oldAt a z)) (T.message W b (T.showAll z))

variable {T} {W : Window T.C} {b : ℕ} {a : T.L.A} {z : T.Record} {ε : ℝ} {u : T.Kind}

theorem Ordinary.movement (h : T.Ordinary W b) (hz : 0 < (T.sample W b).atom z)
    (hp : (T.leftPool u.2 (T.oldAt a z)).Nonempty) :
    T.movement W b a u z ≤ (ind (T.touched a z) + T.readingError W b a (T.readings a z)) +
      T.remoteShift W b a u (T.readings a z) := by
  by_cases ht : T.touched a z
  · rw [ind_true ht]
    exact (Law.E_le _ fun _ _ => (Law.tv_range _ _).2).trans
      ((le_add_of_nonneg_right (Law.tv_range _ _).1).trans
        (le_add_of_nonneg_right (T.remote_range W b a u _).1))
  rw [ind_false ht,zero_add]
  let R := T.query u (T.oldAt a z)
  have he : T.remoteShift W b a u (T.readings a z) =
      R.E fun p => (T.remoteAt W b a p (T.readings a z)).tv (T.message W b (T.oldAt a z) p) := rfl
  rw [he,← R.E_const (T.readingError W b a (T.readings a z)),← Law.E_add]
  apply Law.E_mono_pos
  intro p hq
  have hn := old_avoids (a := a) (u := u) (h.ok _ hz) hp hq
  rw [Law.tv_comm]
  exact (Law.tv_triangle _ _ _).trans (add_le_add_right (h.remote hz ht p hn) _)

namespace Runs
variable (h : T.Runs W ε)
include h

theorem movement (a : T.L.A) (u : T.Kind) :
    Tendsto (fun b => (T.sample W b).E (T.movement W b a u)) atTop (𝓝 0) := by
  have H := ((T.untouched W a).add (h.reading_error a)).add (h.remote_shift a u)
  simp only [zero_add] at H
  refine squeeze_zero_norm' ?_ H
  obtain ⟨_,_,hp⟩ := h.pool_limits a
  filter_upwards [h.ordinary',hp] with b hb hh
  have hn : 0 ≤ (T.sample W b).E (T.movement W b a u) :=
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Law.mass,← Law.E_add,← Law.E_add]
  exact Law.E_mono_pos _ fun z hz => hb.movement (a := a) (u := u) hz (hh z hz u).2

set_option maxHeartbeats 600000 in
theorem displacement (a : T.L.A) :
    Tendsto (fun b => (T.sample W b).E (T.displacement W b a)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum univ fun u _ => (h.pool_shift a u).add (h.movement a u)
  simp only [zero_add,sum_const_zero] at H
  unfold poolShift Template.movement at H
  unfold Template.displacement samplingCost
  simp only [Law.E_sum,Law.E_add]
  exact H

theorem change_test (a : T.L.A) {F : T.Array → ℝ} (hf : T.Smooth F) :
    Tendsto (fun b => (T.sample W b).E (fun z =>
      |F (T.empirical W b (T.oldAt a z)) - F (T.empirical W b (T.showAll z))|)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf
  have H := (h.displacement a).const_mul C
  rw [mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards with b
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.E_nonneg _ fun _ => abs_nonneg _),← Law.E_scale]
  exact Law.E_mono _ fun _ => hC.diff _ _ _ _

theorem forecast (a : T.L.A) (i : ℕ) :
    Tendsto (fun b => (T.sample W b).E fun z =>
      (T.actualAt W b a i z).tv (T.forecastAt W b a i (T.readings a z))) atTop (𝓝 0) := by
  have H := (T.untouched W a).add (h.reading_error a)
  rw [zero_add] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [h.ordinary'] with b hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.E_nonneg _ fun _ => (Law.tv_range _ _).1),
    Law.mass,← Law.E_add]
  apply Law.E_mono_pos
  intro z hz
  by_cases ht : T.touched a z
  · rw [ind_true ht]
    exact (Law.tv_range _ _).2.trans (le_add_of_nonneg_right (Law.tv_range _ _).1)
  · rw [ind_false ht,zero_add]
    exact hb.forecast hz ht i

end Runs

end Template
end ThreeSat.Model
