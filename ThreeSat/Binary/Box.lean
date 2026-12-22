module
public import ThreeSat.Family.Diagonal
import all ThreeSat.Family.Diagonal
public import ThreeSat.Info.Functional
import all ThreeSat.Info.Functional
@[expose] public section


/-! A binary observation with a fixed reference prior. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

structure Box (Ω : Type) where
  x : Rate
  K : Bool → Law Ω

instance [Inhabited Ω] : Inhabited (Box Ω) :=
  ⟨⟨default,fun _ => Law.pure default⟩⟩

theorem coin_atom {x : ℝ} (h : Valid x) (b : Bool) :
    (Scale.coin x).atom b = if b then x else 1-x := by
  cases b <;> simp [Law.atom,Law.mass,Scale.coin_E h]

namespace Box
variable (A : Box Ω)

def prior := Scale.coin A.x
def ref := A.prior.bind A.K
def post (y : Ω) : ℝ := A.x.val * (A.K true).atom y / A.ref.atom y

theorem prior_E (f : Bool → ℝ) :
    A.prior.E f = A.x.val * f true + (1-A.x.val) * f false :=
  Scale.coin_E (rate_valid _) _

theorem ref_atom (y : Ω) :
    A.ref.atom y = A.x.val*(A.K true).atom y + (1-A.x.val)*(A.K false).atom y :=
  A.prior_E (fun b => (A.K b).atom y)

theorem ref_bound (b : Bool) (y : Ω) :
    A.prior.atom b * (A.K b).atom y ≤ A.ref.atom y := by
  rw [prior,coin_atom (rate_valid _),A.ref_atom]
  cases b
  · exact le_add_of_nonneg_left (mul_nonneg A.x.2.1 (Law.atom_nn _ _))
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr A.x.2.2.le) (Law.atom_nn _ _))

theorem post_ok (y : Ω) : Valid (A.post y) := by
  rcases (A.ref.atom_nn y).eq_or_lt with h|h
  · rw [post,← h,div_zero]; exact zero_ok
  refine ⟨div_nonneg (mul_nonneg A.x.2.1 (Law.atom_nn _ _)) h.le,(div_le_one h).mpr ?_⟩
  simpa only [prior,coin_atom (rate_valid _),if_true] using A.ref_bound true y

theorem bayes (y : Ω) : A.ref.atom y * A.post y = A.x.val * (A.K true).atom y := by
  rcases (A.ref.atom_nn y).eq_or_lt with h|h
  · rw [← h,zero_mul]
    refine le_antisymm (mul_nonneg A.x.2.1 (Law.atom_nn _ _)) ?_
    have he := (A.ref_bound true y).trans h.ge
    simpa only [prior,coin_atom (rate_valid _),if_true] using he
  rw [post,mul_div_cancel₀ _ h.ne']

theorem calibrated : A.ref.E A.post = A.x.val := by
  rw [A.ref.E_eq_on (A.ref.support ∪ (A.K true).support) subset_union_left]
  simp_rw [A.bayes]
  rw [← mul_sum,Law.total_on _ subset_union_right,mul_one]

def reading (y : Ω) : Info.Point := (A.x,⟨A.post y,A.post_ok y⟩)
def law := A.ref.map A.reading

theorem law_post (f : Rate → ℝ) :
    A.law.E (fun z => Info.X z * f z.1) = A.law.E (fun z => Info.x z * f z.1) := by
  change A.ref.E (fun y => A.post y * f A.x) = A.ref.E (fun _ => A.x.val*f A.x)
  rw [Law.E_mul,Law.E_const,A.calibrated]

theorem reverse :
    A.prior.joint A.K =
    (A.ref.joint fun y => Scale.coin (A.post y)).map Prod.swap := by
  apply Law.atom_ext
  rintro ⟨b,y⟩
  have he := Law.atom_onto (A.ref.joint fun z => Scale.coin (A.post z))
    (show Function.Injective (Prod.swap : Ω × Bool → Bool × Ω) from Prod.swap_injective) (y,b)
  rw [Law.joint_atom,show (b,y) = Prod.swap (y,b) from rfl,he,Law.joint_atom,
    coin_atom (A.post_ok _),prior,coin_atom (rate_valid _)]
  cases b
  · simp only [Bool.false_eq_true,if_false,mul_one_sub]
    rw [A.bayes,A.ref_atom]
    ring
  · exact (A.bayes _).symm

def price (p : Rate) :=
  (edge true A.x p).E fun s => (A.K (incoming false s)).KL A.ref

theorem charge (b : Bool) (p : Rate) :
    (edge (!b) A.x p).E (fun s => (A.K (incoming b s)).KL A.ref) = A.price p := by
  cases b
  · rfl
  · simp [price,edge_E,incoming,into,out]

theorem ac {b : Bool} (h : 0 < A.prior.atom b) : (A.K b).AC A.ref :=
  fun y hy => (mul_pos h hy).trans_le (A.ref_bound b y)

theorem kl_bounds {b : Bool} (h : 0 < A.prior.atom b) :
    (A.K b).KL A.ref ∈ Set.Icc (0:ℝ) (-log (A.prior.atom b)) := by
  refine ⟨Law.KL_nn _ _ (A.ac h),Law.E_le _ fun y hy => ?_⟩
  rw [← Real.log_inv]
  refine Real.log_le_log (div_pos hy (A.ac h y hy)) ?_
  rw [div_le_iff₀ (A.ac h y hy),le_inv_mul_iff₀ h]
  exact A.ref_bound b y

end Box
end ThreeSat.Binary
