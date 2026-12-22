module
public import ThreeSat.Cut.Exterior
import all ThreeSat.Cut.Exterior
@[expose] public section


/-! The second moment of the number of sites at a fixed depth.
This is used only at fixed depths, before summing the geometric tail. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

def population : ℕ → Hist → ℝ
  | 0, _ => 1
  | _+1, .empty => 0
  | d+1, .node v t => ∑ i ∈ v.rest, population d (t i)

theorem population_nn (d : ℕ) (u : Hist) : 0 ≤ population d u := by
  induction d generalizing u with
  | zero => exact zero_le_one
  | succ d ih =>
    cases u
    · exact le_rfl
    · exact sum_nonneg fun _ _ => ih _

namespace Frame
variable (F : Frame)

theorem renew_const (b : Bool) (n d : ℕ) (u : Hist) (a : ℝ) :
    F.renew b n d u (fun _ => a) = population d u * a := by
  induction d generalizing b n u with
  | zero => simp [renew,population]
  | succ d ih => cases u <;> simp only [renew,ih,population,sum_mul,zero_mul]

def Children (M : ℝ) := 0 ≤ M ∧ ∀ b, (F.tip b).E (fun v => (v.rest.card:ℝ)^2) ≤ M

theorem population_sq {M : ℝ} (h : F.Children M) (b : Bool) {n d : ℕ} (hd : d ≤ n) :
    (F.history b n).E (fun u => population d u^2) ≤ M^d := by
  induction d generalizing b n with
  | zero => simp [population]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [history,Law.E_bind,pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.2 b) (pow_nonneg h.1 d))
      rw [← Law.E_mul]
      apply Law.E_mono
      intro v
      rw [Law.E_map]
      have he := (iid v.rest (F.history (!b) n)).E_mono fun x =>
        sq_sum_le_card_mul_sum_sq (s := v.rest) (f := fun i => population d (x i))
      simp only [iid,Law.E_scale,Law.E_sum] at he
      refine he.trans ?_
      simp_rw [sq (v.rest.card:ℝ),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => (Law.batch_choose _ hi (fun x => population d x^2)).le.trans
        (ih (!b) (Nat.le_of_succ_le_succ hd))

end Frame

namespace Plant
variable (G : Plant)

theorem tags_E (b : Bool) (f : Tag → ℝ) :
    G.tags.E f = (G.history b G.depth).E (fun t =>
      (G.history (!b) G.depth).E fun u =>
       (G.state (orient b t u)).E fun s => f (orient b t u,s)) := by
  rw [tags,keys,← G.view b]
  rfl

theorem beyond_E (b : Bool) (f : Hist → ℝ) :
    G.tags.E (fun i => f (beyond b i)) = (G.history (!b) G.depth).E f := by
  rw [G.tags_E b]
  simp only [beyond,outside,Law.E_const]

def localError (H : Advice) (b : Bool) :=
  G.tags.E fun i => (G.silent b i).tv (localGuess H b i)

theorem near {M : ℝ} (h : G.Children M) (H : Advice) (b : Bool) {d : ℕ}
    (hd : d ≤ G.depth) {t : ℝ} (ht : 0 < t) :
    G.term H b d ≤ 2 * t * G.localError H b + 2 * M^d / t := by
  rw [term_min]
  refine (min_le_left _ _).trans ?_
  have he := G.population_sq h (!b) hd
  rw [← G.beyond_E b] at he
  refine le_trans ?_ (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) ht.le))
  rw [charge,spread,localError,← Law.E_scale,← Law.E_scale,← Law.E_div,← Law.E_add]
  apply Law.E_mono
  intro i
  unfold error
  simp only [localGuess,substitute,inside,Frame.renew_const]
  let a := (G.silent b i).tv (H b (atSide b i.1) i.2)
  let c := population d (beyond b i)
  have hc : 0 ≤ c := population_nn _ _
  refine (mul_le_mul_of_nonneg_left (Law.hel_range _ _).2 hc).trans ?_
  have ha : a ∈ Set.Icc (0:ℝ) 1 := Law.tv_range _ _
  change c * (2*a) ≤ 2*t*a + 2*c^2/t
  rcases le_total c t with he|he
  · exact (show c * (2*a) ≤ 2*t*a from by nlinarith only [he,ha.1]).trans
      (le_add_of_nonneg_right (by positivity))
  · have hb : c ≤ c^2/t := (le_div_iff₀ ht).mpr (by nlinarith only [he,hc])
    nlinarith only [mul_le_of_le_one_right hc ha.2, hb, mul_nonneg ht.le ha.1,
      show 2*c^2/t = 2*(c^2/t) by ring]

end Plant

end ThreeSat.Network
