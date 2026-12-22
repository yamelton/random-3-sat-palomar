module
public import ThreeSat.Model.Pins
import all ThreeSat.Model.Pins
public import ThreeSat.Cavity.Cap
import all ThreeSat.Cavity.Cap
public import ThreeSat.Law.Array
import all ThreeSat.Law.Array
@[expose] public section


/-!
Sample an ordinary configuration from the good part of a binomial
window and expose random, public pins. This will also be the reference
distribution for comparing all the insertion experiments.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω : Type*}

theorem mass_neg (P : Law Ω) (E : Ω → Prop) :
    P.mass (fun x => ¬ E x) = 1 - P.mass E := by
  rw [eq_sub_iff_add_eq,mass,mass,← E_add,← P.E_const 1]
  apply E_congr
  intro x
  by_cases h : E x <;> simp [h]

theorem given_tv (P : Law Ω) (E : Ω → Prop) :
    P.tv (P.given E) ≤ P.mass (fun x => ¬E x) := by
  by_cases h : 0 < P.mass E
  · let f := P.chooseTest (P.given E)
    have he : P.mass E * (P.given E).E f + P.mass (fun x => ¬E x) ≥ P.E f := by
      rw [mass_E_given,mass,← E_add]
      apply E_mono
      intro x
      by_cases hx : E x
      · simp [hx]
      · simp only [ind_false hx,ind_true hx,zero_mul,zero_add]
        exact (test_range P (P.given E) x).2
    exact sub_le_iff_le_add'.mpr <| he.trans
      (add_le_add_right (mul_le_of_le_one_left
        ((P.given E).E_nonneg (fun x => (test_range P (P.given E) x).1)) (P.mass_le E)) _)
  · rw [given,dif_neg h,tv_self]; exact mass_nn _ _

end ThreeSat.Discrete.Law

namespace ThreeSat.Scale.Window
variable {ι : Type*} [Fintype ι] (W : Window ι)

def cut (b : ℕ) := (W.weights b).given (W.keep b)
theorem cut_tv : Near atTop amp (fun b => (W.weights b).tv (W.cut b)) 0 :=
  W.rare.zero_dom (Eventually.of_forall fun b =>
    (abs_of_nonneg (Law.tv_range _ _).1).le.trans ((W.weights b).given_tv _))

theorem cut_pos : ∀ᶠ b in atTop, ∀ x, 0 < (W.cut b).atom x → W.keep b x := by
  filter_upwards [W.rare.lim.eventually (gt_mem_nhds zero_lt_one)] with b hb x hx
  have hp : 0 < (W.weights b).mass (W.keep b) := by
    rwa [bad,Law.mass_neg,sub_lt_self_iff] at hb
  by_contra hn
  rw [cut,Law.atom_given _ hp,ind_false hn,mul_zero,zero_div] at hx
  exact lt_irrefl _ hx

end ThreeSat.Scale.Window

namespace ThreeSat.Model
namespace Template
variable (T : Template)

def sample (W : Window T.C) (b : ℕ) := (W.cut b).bind (T.record (T.pins b))
def seen (W : Window T.C) (b : ℕ) := (T.sample W b).map T.showAll
def posterior (W : Window T.C) (b : ℕ) := (T.sample W b).fiber T.showAll
def label (v : T.V) (z : T.Record) := T.mark v z.2.2.1
def rejoin (p : List T.V × T.Profile × T.Config) : T.Record := (p.2.1,p.1,p.2.2)
def hiddenView (z : T.Profile × T.Config) := (T.summary z.1,z.2.2)

theorem rejoin_law (W : Window T.C) (b : ℕ) :
    ((T.pins b).prod ((W.cut b).joint T.law)).map T.rejoin = T.sample W b := by
  apply Law.ext
  intro k
  simp only [sample,record,hidden,Law.E_map,Law.E_prod,Law.E_joint,Law.E_bind,rejoin]
  exact (T.pins b).E_comm (W.cut b) (fun u x => (T.law x).E fun y => k (x,u,y))

def uniformError (W : Window T.C) (b : ℕ) (J : Type) [Fintype J] :=
  (T.seen W b).E fun g => (Law.tensor (fun _ : J => T.indices b)).E fun s =>
    (T.posterior W b g).dependence (fun j => T.label (s j))

theorem uniform_bound (W : Window T.C) (b : ℕ) (J : Type) [Fintype J] :
    T.uniformError W b J ^ 2 ≤
        (Fintype.card J:ℝ)^2*log (Fintype.card T.X)/(b+1:ℕ) := by
  let X (v : T.V) (y : T.Profile × T.Config) := T.mark v y.2.1
  have h := Pin.tensor_bound (J := J) ((W.cut b).joint T.law) T.hiddenView X
    (T.indices b) (b+1) T.rejoin T.showAll T.label (by
      intro y x
      simp only [showAll,showPins,hiddenView,rejoin,Pin.observe,Prod.mk.injEq,Pin.read,X]
      tauto) (fun _ _ => rfl)
  rw [uniformError,seen,posterior,Law.E_map,← T.rejoin_law]
  unfold pins
  unfold Law.post at h
  exact h

theorem uniform_limit (W : Window T.C) (J : Type) [Fintype J] :
    Tendsto (fun b => T.uniformError W b J) atTop (𝓝 0) := by
  have h := ((clock_top.comp (tendsto_add_atTop_nat 1)).const_div_atTop
    ((Fintype.card J:ℝ)^2*log (Fintype.card T.X))).sqrt
  rw [sqrt_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards with b
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (T.uniform_bound W b J)

variable {T} {W : Window T.C} {ε : ℝ} {b : ℕ}

theorem sample_cases {z : T.Record} (hz : 0 < (T.sample W b).atom z) :
    0 < (W.cut b).atom z.1 ∧ 0 < (T.pins b).atom z.2.1 ∧ 0 < (T.law z.1).atom z.2.2 := by
  obtain ⟨x,hx,h⟩ := (Law.atom_bind_pos _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (Law.atom_map_pos _ _ _).mp h
  exact ⟨hx,(Law.prod_pos _ _ _).mp hy⟩

theorem sample_region {Q : ℕ → T.Profile → Prop} (hq : ∀ᶠ z in W.region, Q z.1 z.2) :
    ∀ᶠ b in atTop, ∀ z, 0 < (T.sample W b).atom z → Q b z.1 := by
  filter_upwards [W.cut_pos,eventually_across.mp hq] with b hb h z hz
  exact h _ (hb _ (sample_cases hz).1)

theorem posterior_cases {g : T.Public} (hg : 0 < (T.seen W b).atom g)
    {z : T.Record} (hz : 0 < (T.posterior W b g).atom z) :
    0 < (T.sample W b).atom z ∧ T.showAll z = g :=
  ((T.sample W b).fiber_pos T.showAll hg z).mp hz

theorem seen_cases {g : T.Public} (hg : 0 < (T.seen W b).atom g) :
    ∃ z, 0 < (T.sample W b).atom z ∧ T.showAll z = g :=
  (Law.atom_map_pos _ _ _).mp hg

theorem Runs.ordinary (h : T.Runs W ε) :
    ∀ᶠ b in atTop, ∀ z, 0 < (T.sample W b).atom z →
      T.fitsBox b z.1 ∧ T.slack z.1 ∧ T.Valid z.1 z.2.2 := by
  filter_upwards [sample_region (T := T) (W := W) (Q := fun b x => T.fitsBox b x ∧ T.slack x)
    ((Runs.inside W).and h.scales.slack)] with b hb z hz
  obtain ⟨hf,hs⟩ := hb z hz
  exact ⟨hf,hs,(T.support hs.2.1 _).mp (sample_cases hz).2.2⟩


end Template
end ThreeSat.Model
