module
public import ThreeSat.Survey.Wave
import all ThreeSat.Survey.Wave
@[expose] public section


/-! A uniformly resampled subtree can be read in either direction. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function
variable (F : Frame)
def swapCost (b : Bool) (n d : ℕ) (g : Hist → Hist → ℝ) :=
  (F.history b n).E fun x => F.renew b n d x (g x)

def replaceAt (g : Hist → Hist → ℝ) (v : Focus) (i : ℕ) (u : Row Hist) (x y : Hist) :=
   g (.node v (update u i x)) (.node v (update u i y))

theorem swapCost_succ (b : Bool) (n d : ℕ) (g : Hist → Hist → ℝ) :
    swapCost F b (n+1) (d+1) g =
      (F.tip b).E fun v => ∑ i ∈ v.rest,
        (Network.iid (v.rest.erase i) (F.history (!b) n)).E fun u =>
          swapCost F (!b) n d (replaceAt g v i u) := by
  simp only [swapCost,Frame.history,Law.E_bind,Law.E_map,Frame.renew,Nat.add_sub_cancel,
    Law.E_sum]
  apply Law.E_congr
  intro v
  apply sum_congr rfl
  intro i hi
  rw [Network.iid,Law.E_isolate _ hi]
  simp only [update_self,update_idem,Network.iid]
  rfl

theorem swapCost_flip (b : Bool) {n d : ℕ} (hd : d ≤ n) (g : Hist → Hist → ℝ) :
    swapCost F b n d g = swapCost F b n d (fun x y => g y x) := by
  induction d generalizing b n g with
  | zero =>
    simp only [swapCost,Frame.renew]
    exact Law.E_comm _ _ _
  | succ d ih =>
    cases n
    · omega
    rw [swapCost_succ,swapCost_succ]
    exact Law.E_congr _ fun v => sum_congr rfl fun i _ =>
      Law.E_congr _ fun u => ih _ (Nat.le_of_succ_le_succ hd) (replaceAt g v i u)

theorem swapCost_mono (b : Bool) (n d : ℕ) {g h : Hist → Hist → ℝ}
    (hu : ∀ x y, g x y ≤ h x y) : swapCost F b n d g ≤ swapCost F b n d h :=
  Law.E_mono _ fun _ => F.renew_mono (hu _)

theorem swapCost_scale (b : Bool) (n d : ℕ) (c : ℝ) (g : Hist → Hist → ℝ) :
    swapCost F b n d (fun x y => c*g x y) = c*swapCost F b n d g := by
  simp only [swapCost,Frame.renew_scale,Law.E_scale]

theorem swapCost_add (b : Bool) (n d : ℕ) (g h : Hist → Hist → ℝ) :
    swapCost F b n d (fun x y => g x y + h x y) = swapCost F b n d g + swapCost F b n d h := by
  simp only [swapCost,Frame.renew_add,Law.E_add]

theorem swapCost_E (b : Bool) (n d : ℕ) {Ω : Type} (P : Law Ω) (g : Ω → Hist → Hist → ℝ) :
    swapCost F b n d (fun x y => P.E fun u => g u x y) =
      P.E (fun u => swapCost F b n d (g u)) := by
  simp only [swapCost,Frame.renew_E]
  exact Law.E_comm _ _ _

theorem swapCost_loss {B : ℝ} (h : F.Children B) (b : Bool) {n d : ℕ} (hd : d ≤ n)
    (f : Hist → ℝ) (hf : ∀ x, Valid (f x)) {t : ℝ} (ht : 0 < t) :
    swapCost F b n d (fun x y => f x + f y) ≤
      2 * (t*(F.history b n).E f+B^d/t) := by
  rw [swapCost_add,swapCost_flip F b hd (fun _ y => f y),← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right (F.population_sq h b hd) ht.le))
  simp only [swapCost,Frame.renew_const,← Law.E_div,← Law.E_scale,← Law.E_add]
  apply Law.E_mono
  intro x
  have hc := population_nn d x
  rcases le_total (population d x) t with he|he
  · exact (mul_le_mul_of_nonneg_right he (hf x).1).trans
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ht.le))
  exact (mul_le_of_le_one_right hc (hf x).2).trans
    ((show population d x ≤ population d x ^2 / t from (le_div_iff₀ ht).mpr (by nlinarith)).trans
    (le_add_of_nonneg_left (mul_nonneg ht.le (hf x).1)))

end ThreeSat.Survey
