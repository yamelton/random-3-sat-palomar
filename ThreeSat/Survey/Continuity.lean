module
public import ThreeSat.Survey.Far
import all ThreeSat.Survey.Far
@[expose] public section


/-! Continuity estimates uniform in the decision channel and public
history depth. Charges close to zero can be handled by truncation. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

variable {Ω Γ : Type}

def discrepancy (s : Finset ℕ) (p q : Rates) := ∑ i ∈ s, |val p i - val q i|
def inverse (s : Finset ℕ) (p : Rates) := ∏ i ∈ s, invGap (p i)

theorem coin_tv {p q : ℝ} (hp : Valid p) (hq : Valid q) :
    (Scale.coin p).tv (Scale.coin q) ≤ |p-q| := by
  let f := (Scale.coin p).chooseTest (Scale.coin q)
  have he : |f true - f false| ≤ 1 :=
    (ok_dist (Law.test_range _ _ _) (Law.test_range _ _ _)).2
  change (Scale.coin p).E f - (Scale.coin q).E f ≤ _
  rw [Scale.coin_E hp,Scale.coin_E hq]
  refine le_trans (b := (p-q)*(f true-f false)) (le_of_eq (by ring)) ?_
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he)

theorem bits_tv (s : Finset ℕ) (p q : Rates) :
    (bits s (val p)).tv (bits s (val q)) ≤ discrepancy s p q :=
  (Law.batch_tv _ _).trans (sum_le_sum fun i _ => coin_tv (rate_valid (p i)) (rate_valid (q i)))

theorem mass_tv (P Q : Law Ω) (E : Ω → Prop) : |P.mass E - Q.mass E| ≤ P.tv Q :=
  P.test_abs Q (fun x => ind (E x)) (fun _ => ⟨ind_nonneg _,ind_le _⟩)

theorem given_tv (P Q : Law Ω) (E : Ω → Prop) :
    P.mass E * (P.given E).tv (Q.given E) ≤ 2*P.tv Q := by
  let f := (P.given E).chooseTest (Q.given E)
  have hf (x : Ω) : Valid (f x) := Law.test_range _ _ _
  have he := P.test_le Q (fun x => ind (E x)*f x) (fun x =>
    ⟨mul_nonneg (ind_nonneg _) (hf x).1,mul_le_one₀ (ind_le _) (hf x).1 (hf x).2⟩)
  rw [← Law.mass_E_given,← Law.mass_E_given] at he
  have hh : (Q.mass E - P.mass E)*(Q.given E).E f ≤ P.tv Q := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (mass_tv Q P E)) (ok_mean _ hf).1) ?_
    rw [Law.tv_comm Q P]
    exact mul_le_of_le_one_right (Law.tv_range _ _).1 (ok_mean _ hf).2
  change P.mass E * ((P.given E).E f-(Q.given E).E f) ≤ _
  linarith only [he,hh]

theorem zero_bits (s : Finset ℕ) (p : Rates) :
    (bits s (val p)).mass (empty s) = (inverse s p)⁻¹ := by
  simp only [bits,Law.mass,empty,ind_all,inverse,invGap,← prod_inv_distrib,inv_inv]
  rw [Law.batch_prod s _ (fun _ x => ind (x = false))]
  simp [Scale.coin_E (rate_valid _),val]

theorem inverse_pos (s : Finset ℕ) (p : Rates) : 0 < inverse s p :=
  prod_pos fun _ _ => ip _

theorem charge_le {b : Bool} {a : Board} (ha : Good b a) (p : Rates) :
    (inverse a.ports p)⁻¹ ≤ charge b a (val p) := by
  rw [← prob_clean (val_valid p),← zero_bits]
  apply Law.mass_mono
  intro x hx
  cases b
  · have hi : 0 ∈ a.ports := by simp [Board.ports,ha rfl]
    intro h
    have hc := h _ hi
    rw [hx _ hi] at hc
    contradiction
  · exact Or.inl (fun i hi _ => hx i hi)

theorem scale_le {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) :
    (inverse v.rest p)⁻¹ ≤ scale b v p := by
  rw [← zero_bits]
  have he := prob_event hv p false
  have hh : (bits v.rest (val p)).mass (empty v.rest) ≤
      (bits v.rest (val p)).mass (event b v false) := by
    apply Law.mass_mono
    intro x hx
    cases b
    · obtain ⟨i,hi⟩ := hv.rest
      intro h
      have hc := h i hi
      rw [hx i hi] at hc
      contradiction
    · exact fun i hi _ => hx i hi
  refine hh.trans (he.le.trans (mul_le_of_le_one_right (scale_pos _ _ _).le ?_))
  exact sub_le_self _ (send b v p).2.1

theorem clipped {A a d z t : ℝ} (ht : 0 < t) (ha : Valid a) (hA : 0 < A)
    (hz : A⁻¹ ≤ z) (hd : z*a ≤ d) : a ≤ t*d + A/t := by
  have hn := mul_nonneg ((inv_pos.mpr hA).le.trans hz) ha.1
  rcases le_total A t with he|he
  · have hu : a ≤ A*d := by
      have hh := (mul_le_mul_of_nonneg_right hz ha.1).trans hd
      exact (inv_mul_le_iff₀ hA).mp hh
    exact (hu.trans (mul_le_mul_of_nonneg_right he (hn.trans hd))).trans
      (le_add_of_nonneg_right (div_nonneg hA.le ht.le))
  exact ha.2.trans ((one_le_div ht).mpr he |>.trans
    (le_add_of_nonneg_left (mul_nonneg ht.le (hn.trans hd))))

theorem tuple_error {b : Bool} {a : Board} (ha : Good b a) (p q : Rates)
    {t : ℝ} (ht : 0 < t) :
    (tuple b a p).tv (tuple b a q) ≤ t*(2*discrepancy a.ports p q)+inverse a.ports p/t := by
  refine (Law.tv_map _ _ _).trans (clipped ht (Law.tv_range _ _)
    (inverse_pos _ _) (charge_le ha p) ?_)
  rw [← prob_clean (val_valid p)]
  exact (given_tv _ _ _).trans (mul_le_mul_of_nonneg_left (bits_tv _ _ _) (by norm_num))

theorem send_error {b : Bool} {v : Focus} (hv : Ready b v) (p q : Rates)
    {t : ℝ} (ht : 0 < t) :
    |(send b v p).val-(send b v q).val| ≤
      t*(3*discrepancy v.rest p q)+inverse v.rest p/t := by
  have he (y : Bool) :=
    (mass_tv (bits v.rest (val p)) (bits v.rest (val q)) (event b v y)).trans
      (bits_tv v.rest p q)
  simp only [prob_event hv] at he
  have hu := abs_le.mp (he true)
  have hw := abs_le.mp (he false)
  simp only [if_true,Bool.false_eq_true,if_false] at hu hw
  have hs : |scale b v p-scale b v q| ≤ 2*discrepancy v.rest p q :=
    abs_le.mpr ⟨by linarith only [hu.1,hw.1],by linarith only [hu.2,hw.2]⟩
  have hh := abs_le.mp ((show |(scale b v p-scale b v q)*(send b v q).val| ≤
      |scale b v p-scale b v q| from by
    rw [abs_mul,abs_of_nonneg (send b v q).2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (send b v q).2.2.le).trans hs)
  refine clipped ht (ok_dist (rate_valid _) (rate_valid _)) (inverse_pos _ _) (scale_le hv p) ?_
  rw [← abs_of_pos (scale_pos b v p),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hu.1,hh.2],by linarith only [hu.2,hh.1]⟩

end ThreeSat.Survey
