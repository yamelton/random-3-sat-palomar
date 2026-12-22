module
public import ThreeSat.Scale.Rate
import all ThreeSat.Scale.Rate
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale

variable {α β ι : Type*} {l : Filter α} {L S : α → ℝ} {a b : ℝ} {u v : α → ℕ}

structure Size (l : Filter α) (L S : α → ℝ) : Prop where
  top : Tendsto S l atTop
  rate : Tendsto (fun n => L n / S n) l (𝓝 0)

def Fast (l : Filter α) (L S : α → ℝ) (s : α → Vec ι) (V : ι → ℝ) :=
  ∀ i, Near l L (fun n => (s n i:ℝ) / S n) (V i)

theorem Size.const (h : Size l L S) (c : ℝ) :
    Near l L (fun n => c / S n) 0 :=
  ⟨h.top.const_div_atTop _,by
    have H := h.rate.mul_const c
    rw [zero_mul] at H
    exact H.congr fun n => by ring⟩

theorem Near.large (h : Near l L (fun n => (u n:ℝ)/S n) a)
    (hs : Tendsto S l atTop) (ha : 0 < a) : Tendsto u l atTop := by
  have H := hs.atTop_mul_pos ha h.lim
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
  refine H.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  change S n * (u n / S n) = _
  rw [mul_div_cancel₀ _ hn.ne']

theorem Near.tsub (h : Near l L (fun n => (u n:ℝ)/S n) a)
    (g : Near l L (fun n => (v n:ℝ)/S n) b)
    (he : ∀ᶠ n in l, v n ≤ u n) :
    Near l L (fun n => ((u n - v n:ℕ):ℝ)/S n) (a-b) :=
  (h.sub g).cong (by filter_upwards [he] with n hn; simp only [Nat.cast_sub hn,sub_div])

theorem Near.desc (h : Near l L (fun n => (u n:ℝ)/S n) a)
    (hs : Size l L S) (ha : 0 < a) (k : ℕ) :
    Near l L (fun n => ((u n).descFactorial k:ℝ)/S n ^ k) (a^k) := by
  induction k with
  | zero => simpa using Near.const (l := l) (L := L) 1
  | succ k ih =>
    have H := h.tsub (v := fun _ => k) (hs.const k)
      ((h.large hs.top ha).eventually (eventually_ge_atTop k))
    simpa only [sub_zero,Nat.descFactorial_succ,Nat.cast_mul,pow_succ',← div_mul_div_comm] using H.mul ih

variable {s m : α → Vec ι} {V : ι → ℝ}

theorem Fast.scaled (h : Fast l L S s V) : Scaled l S s V :=
  fun i => (h i).lim

theorem Fast.large [Fintype ι] (h : Fast l L S s V) (hs : Size l L S)
    (hv : ∀ i, 0 < V i) (k : Vec ι) :
    ∀ᶠ n in l, k ≤ s n := by
  rw [show (fun n => k ≤ s n) = (fun n => ∀ i, k i ≤ s n i) by rfl,eventually_all]
  exact fun i => ((h i).large hs.top (hv i)).eventually (eventually_ge_atTop _)

theorem Fast.ways [Fintype ι] (h : Fast l L S s V) (hs : Size l L S)
    (hv : ∀ i, 0 < V i) (k : Vec ι) :
    Near l L (fun n => (Matching.ways (s n) k:ℝ) / S n ^ (∑ i, k i)) (∏ i, V i ^ k i) := by
  simpa only [Matching.ways,Nat.cast_prod,prod_div_distrib,prod_pow_eq_pow_sum] using
    Near.prod univ (fun i _ => (h i).desc hs (hv i) (k i))

theorem Fast.chance [Fintype ι] {ε : ℝ} {a' : β → ι} {j d : Finset β}
    (h : Fast l L S s V) (hm : Fast l L S m (fun i => (1-ε)*V i))
    (hs : Size l L S) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (hv : ∀ i, 0 < V i) (hj : j ⊆ d) :
    Near l L (fun n => Matching.chance (s n) (m n) (hist a' d) (hist a' j))
      ((1-ε)^j.card * ε^(d.card-j.card)) := by
  have hb : Fast l L S (fun n => s n - m n) (fun i => ε*V i) := by
    intro i
    have H := (hm i).lim.eventually_lt (h i).lim
      (mul_lt_of_lt_one_left (hv i) (sub_lt_self _ he.1))
    have E : ∀ᶠ n in l, m n i ≤ s n i := by
      filter_upwards [H,hs.top.eventually (eventually_gt_atTop 0)] with n hn hn'
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hn).le
    dsimp only
    rw [show ε*V i = V i - (1-ε)*V i by ring]
    exact (h i).tsub (hm i) E
  have hp : 0 < ∏ x ∈ d, V (a' x) := prod_pos fun _ _ => hv _
  have hL := hm.ways hs (fun i => mul_pos (sub_pos.mpr he.2) (hv i)) (hist a' j)
  have hR := hb.ways hs (fun i => mul_pos he.1 (hv i)) (hist a' (d \ j))
  have hD := h.ways hs hv (hist a' d)
  rw [total_hist,hist_power] at hL hR hD
  have H := (hL.mul hR).div hD hp.ne'
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hj] at H
  have HC := prod_sdiff hj (f := fun x => V (a' x))
  have H' (x y : ℝ) :
      (x * (∏ i ∈ j, V (a' i))) * (y * (∏ i ∈ d\j, V (a' i))) / (∏ i ∈ d, V (a' i)) = x*y := by
    rw [div_eq_iff hp.ne',← HC]
    ring
  rw [H'] at H
  refine H.cong ?_
  filter_upwards [hs.top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Matching.chance,hist_sdiff _ hj,div_mul_div_comm,← pow_add,
    Nat.add_sub_of_le (card_le_card hj),div_div_div_cancel_right₀ (pow_pos hn _).ne']

end ThreeSat.Scale
