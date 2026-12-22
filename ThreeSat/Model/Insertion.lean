module
public import ThreeSat.Model.Request
import all ThreeSat.Model.Request
public import ThreeSat.Matching.Density
import all ThreeSat.Matching.Density
public import ThreeSat.Matching.Collision
import all ThreeSat.Matching.Collision
@[expose] public section


/-! A local insertion supplies three finite objects. The actual partner
kernel depends on the hidden configuration and the requested tuple.
The reference kernel and the list of sockets can be read publicly. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity

structure Insertion (J Y I : Type) extends T.Request J Y where
  kernel : Y → T.Record → Law I
  uniform : T.Public → Law I
  pick : T.Public → I → J → T.Slot

namespace Insertion
variable {T} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)

def mismatch (g : T.Public) :=
  ((D.uniform g).map (D.pick g)).tv (T.queries D.kind g)
def lab (g : T.Public) (i : I) (w : Y × T.Record) :=
  (w.1,T.marksAt (D.pick g i) w.2)
def kernelAt (w : Y × T.Record) := D.kernel w.1 w.2
def product (W : Window T.C) (b : ℕ) (g : T.Public) := D.prior.prod (T.posterior W b g)
def actual (W : Window T.C) (b : ℕ) (g : T.Public) := (D.product W b g).bind D.kernelAt
def msgs (W : Window T.C) (b : ℕ) (g : T.Public) (i : I) :=
  fun j => T.message W b g (D.pick g i j)
def compare (W : Window T.C) (b : ℕ) (g : T.Public) (i : I) :=
  D.prior.prod (Law.tensor (D.msgs W b g i))
def increment (W : Window T.C) (b : ℕ) :=
  average (T.seen W b) (D.actual W b) D.uniform

structure Accurate (x : T.Profile) (δ : ℝ) : Prop where
  cap : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → ∀ y,
    Cap (D.kernel y z) (D.uniform (T.showAll z)) D.bound
  density : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → ∀ y i,
    0 < (D.uniform (T.showAll z)).atom i →
    |ratio (D.kernel y z) (D.uniform (T.showAll z)) i -
      D.check (D.lab (T.showAll z) i (y,z))| ≤ δ
  distinct : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → D.mismatch (T.showAll z) ≤ δ

def AccurateLimit :=
  ∀ {ε : ℝ} {W : Window T.C}, T.Runs W ε → ∀ d : T.Profile, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ z in W.region, D.Accurate (move d z.2) δ

structure Formula (price : Y → T.Profile → ℝ) (collision : T.Profile → ℝ)
    (x : T.Profile) : Prop where
  cap : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → ∀ y,
    Cap (D.kernel y z) (D.uniform (T.showAll z)) (price y x)
  density : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → ∀ y i,
    0 < (D.uniform (T.showAll z)).atom i →
    ratio (D.kernel y z) (D.uniform (T.showAll z)) i =
      ind ((D.lab (T.showAll z) i (y,z)).2 = D.ask y) * price y x
  distinct : ∀ z : T.Record, z.1 = x → T.Valid x z.2.2 → D.mismatch (T.showAll z) ≤ collision x

variable {D}

theorem Formula.accurate {price : Y → T.Profile → ℝ} {collision : T.Profile → ℝ}
    {x : T.Profile} (h : D.Formula price collision x)
    {δ : ℝ} (hd : ∀ y, |price y x - D.weight y| ≤ min δ 1)
    (hc : collision x ≤ δ) : D.Accurate x δ := by
  constructor
  · intro z hz hv y
    apply (h.cap z hz hv y).mono
    have H := (abs_le.mp (hd y)).2.trans (min_le_right _ _)
    exact (sub_le_iff_le_add'.mp H).trans (D.toRequest.weight_le y)
  · intro z hz hv y i hi
    rw [h.density z hz hv y i hi,Request.check]
    simp only [lab]
    rw [← mul_sub,abs_mul,abs_of_nonneg (ind_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ind_le _)).trans
      ((hd y).trans (min_le_left _ _))
  · exact fun z hz hv => (h.distinct z hz hv).trans hc

theorem limit_of_formula {price : Y → T.Profile → ℝ} {collision : T.Profile → ℝ}
    (h : ∀ {ε : ℝ} {W : Window T.C}, T.Runs W ε → ∀ d : T.Profile,
      (∀ᶠ z in W.region, D.Formula price collision (move d z.2)) ∧
      (∀ y, Tendsto (fun z => price y (move d z.2)) W.region (𝓝 (D.weight y))) ∧
      Tendsto (fun z => collision (move d z.2)) W.region (𝓝 0)) :
    D.AccurateLimit := by
  intro ε W hw d δ hd
  obtain ⟨he,hp,hc⟩ := h hw d
  filter_upwards [he,eventually_all.mpr fun y =>
    (Metric.tendsto_nhds.mp (hp y) (min δ 1) (lt_min hd zero_lt_one)),
    hc.eventually (gt_mem_nhds hd)] with z hz h' h''
  exact hz.accurate (fun y => by simpa only [Real.dist_eq] using (h' y).le) h''.le

end Insertion

end Template
end ThreeSat.Model
