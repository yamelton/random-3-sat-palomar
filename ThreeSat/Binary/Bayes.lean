module
public import ThreeSat.Binary.Box
import all ThreeSat.Binary.Box
@[expose] public section


/-! Bayes's identity on the whole array, with no division by the
probability of a hidden event. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

instance : Inhabited Info.Posterior := ⟨⟨0,zero_ok⟩⟩

variable [Inhabited Ω]
def rate (B : Row (Box Ω)) : Rates := fun i => (B i).x
def updated (B : Row (Box Ω)) (z : Row Ω) : Row ℝ := fun i => (B i).post (z i)
def base (s : Finset ℕ) (B : Row (Box Ω)) := bits s (val (rate B))
def reference (s : Finset ℕ) (B : Row (Box Ω)) := Law.batch s fun i => (B i).ref
def output (s : Finset ℕ) (B : Row (Box Ω)) (x : Bits) :=
  Law.batch s fun i => (B i).K (x i)

variable (s : Finset ℕ) (B : Row (Box Ω))

omit [Inhabited Ω] in
theorem valid_updated (B : Row (Box Ω)) (z : Row Ω) : Survey.valid (updated B z) :=
  fun i => (B i).post_ok (z i)

theorem flow :
    (base s B).joint (output s B) = ((reference s B).joint
      (fun z => bits s (updated B z))).map Prod.swap := by
  let P (i : ℕ) := (B i).ref.joint (fun y => Scale.coin ((B i).post y))
  have he := Law.batch_joint s (fun i => (B i).prior) (fun i => (B i).K)
  have hh := Law.batch_joint s (fun i => (B i).ref) (fun i y => Scale.coin ((B i).post y))
  simp only [Box.reverse] at he
  refine he.trans (Eq.trans ?_ (congrArg (fun Q => Law.map Q Prod.swap) hh.symm))
  rw [← Law.batch_map s P (fun _ => Prod.swap)]
  apply Law.ext
  intro f
  simp only [Law.E_map]
  apply Law.E_congr_pos
  intro z hz
  have hp : Law.Padded s (fun i => Prod.swap (z i)) := fun i hi => by
    dsimp only
    rw [Law.padded hz i hi]; rfl
  rw [hp.trim_eq]; rfl

theorem flow_E (f : Bits → Row Ω → ℝ) :
    (base s B).E (fun x => (output s B x).E (f x)) =
    (reference s B).E (fun z => (bits s (updated B z)).E fun x => f x z) :=
  congrArg (fun P => Law.E P (Function.uncurry f)) (flow s B)

def selected (E : Bits → Prop) := ((base s B).given E).bind (output s B)
def like (E : Bits → Prop) (z : Row Ω) := (bits s (updated B z)).mass E

theorem select (E : Bits → Prop) (f : Row Ω → ℝ) :
    (base s B).mass E * (selected s B E).E f =
    (reference s B).E (fun z => like s B E z*f z) := by
  rw [selected,Law.E_bind,Law.mass_E_given]
  simpa only [Law.E_scale,Law.E_mul,like,Law.mass] using flow_E s B (fun x z => ind (E x)*f z)

theorem select_atom (E : Bits → Prop) (z : Row Ω) :
    (base s B).mass E * (selected s B E).atom z =
    (reference s B).atom z * like s B E z := by
  refine (select s B E (fun y => ind (y = z))).trans ?_
  rw [← Law.indicator _ _ (like s B E)]
  exact Law.E_congr _ fun _ => mul_comm _ _

def part (E : Bits → Prop) (z : Row Ω) :=
  like s B E z / (base s B).mass E

theorem density {E : Bits → Prop} (h : 0 < (base s B).mass E) (z : Row Ω) :
    (selected s B E).atom z = (reference s B).atom z * part s B E z := by
  rw [part,mul_div_assoc',← select_atom,mul_div_cancel_left₀ _ h.ne']

theorem distribution :
    (reference s B).map (fun z => Law.trim s (fun i => (B i).reading (z i))) =
      Law.batch s (fun i => (B i).law) :=
  Law.batch_map _ _ _

end ThreeSat.Binary
