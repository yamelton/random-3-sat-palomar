module
public import ThreeSat.Path.Halves
import all ThreeSat.Path.Halves
@[expose] public section


/-! All four parities of the expected path sums. -/

open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

variable (P : Process) {f : Test} {c : ℝ}

theorem op_int (h : Growth f c) (s : Couple) :
    Integrable (terms f s) P.data.joint := by
  have hm := (mean_pull message_measurable P.data.fixed (gap_mean P)).snd P.data.ν
  refine (mean_le (terms_at h.meas s) (terms_n h.nonneg s) (hm.scale (2*c*envelope s)) ?_).1
  intro z
  have he := mul_le_mul_of_nonneg_right (slot_env z.1 s) (ip (message z.2)).le
  have hr := (h.le (up z s)).trans (mul_le_mul_of_nonneg_left
    ((raise_env z.2 (slot z.1 s)).trans he) h.pos)
  have hl := (h.le (down z s)).trans (mul_le_mul_of_nonneg_left
    ((lower_env z.2 (slot z.1 s)).trans he) h.pos)
  unfold terms
  linarith only [hr,hl]

theorem compose (h : Growth f c) : clause P (site P f) = op P f := by
  funext s
  rw [op,integral_prod _ (op_int P h s),clause]
  change 2*(∫ v, (P.rate:ℝ)*(∫ p, terms f s (v,p) ∂P.data.law) ∂P.data.ν) = _
  rw [integral_const_mul,mul_assoc]

/-- The subscript denotes the type of the input message at the bottom of the path. -/
def paths : Bool → ℕ → Test
  | _, 0 => distance
  | true, n+1 => clause P (paths false n)
  | false, n+1 => site P (paths true n)

theorem paths_growth (k : Bool) (n : ℕ) : ∃ c, Growth (paths P k n) c := by
  induction n generalizing k with
  | zero => cases k <;> exact ⟨2,dist_growth⟩
  | succ n ih =>
    cases k
    · obtain ⟨c,hc⟩ := ih true
      exact ⟨_,site_growth P hc⟩
    · obtain ⟨c,hc⟩ := ih false
      exact ⟨_,clause_growth P hc⟩

theorem pair_steps (n : ℕ) :
    paths P true (n+2) = op P (paths P true n) := by
  obtain ⟨c,hc⟩ := paths_growth P true n
  exact compose P hc

theorem pairs_even (n : ℕ) : paths P true (2*n) = (op P)^[n] distance := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,pair_steps,ih,Function.iterate_succ_apply']

theorem pairs_odd (n : ℕ) : paths P true (2*n+1) = (op P)^[n] (clause P distance) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pair_steps,ih,Function.iterate_succ_apply']

theorem top_clause {δ : ℝ} (hδ : 0 < δ) (s : Couple) :
    clause P distance s ≤ 2*control P δ s := by
  have hm := (Mean.of_int (clause_int P dist_growth s).1).mono
    (Mean.const _ (control P δ s)) (fun v => product_le P hδ v s)
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

theorem variable_path {δ : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40) (d : ℕ) :
    Growth (paths P true d) (2*(factor P δ + 2)*speed P^(d/2)) := by
  have hd : d = 2*(d/2) ∨ d = 2*(d/2)+1 := by omega
  rcases hd with hd|hd
  · have he := path_bound P hδ hw (c := 2) (by norm_num) distance_meas distance_nonneg
      (fun s => (distance_le P hδ s).trans (le_mul_of_one_le_left
        (control_nonneg P hδ s) (by norm_num))) (d/2)
    rwa [← pairs_even,← hd] at he
  · have hh := clause_growth P dist_growth
    have he := path_bound P hδ hw (by norm_num : (0:ℝ) ≤ 2) hh.meas hh.nonneg
      (top_clause P hδ) (d/2)
    rwa [← pairs_odd,← hd] at he

theorem depth {δ : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40) (k : Bool) (d : ℕ) :
    Growth (paths P k d) (280*(factor P δ + 2)*speed P^(d/2)) := by
  have hp := factor_pos P hδ
  have hq := speed_pos P
  cases k
  · cases d with
    | zero =>
      apply Growth.mono dist_growth
      norm_num
      linarith
    | succ n =>
      apply (site_growth P (variable_path P hδ hw n)).mono
      have he := pow_le_pow_of_le_one (speed_pos P).le (speed_lt P).le
        (show (n+1)/2 ≤ n/2 + 1 by omega)
      rw [pow_succ] at he
      have hi : speed P^(n/2) ≤ 2*speed P^((n+1)/2) := by
        have hn := pow_nonneg (speed_pos P).le (n/2)
        linarith only [he,mul_le_mul_of_nonneg_left (speed_half P) hn]
      linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ factor P δ+2 by positivity)]
  · apply (variable_path P hδ hw d).mono
    gcongr
    norm_num

end ThreeSat.Path
