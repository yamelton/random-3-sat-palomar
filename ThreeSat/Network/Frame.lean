module
public import ThreeSat.Network.Board
import all ThreeSat.Network.Board
@[expose] public section


/-! The uncoloured branching process. The only assumption relating the
vertex and distinguished-edge laws is a size-bias identity. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

def intensity (β : ℝ) (b : Bool) := if b then β else 3

structure Frame where
  beta : ℝ
  pos : 0 < beta
  vertex : Bool → Law Board
  tip : Bool → Law Focus
  palm : ∀ b (g : Focus → ℝ),
    (vertex b).E (fun a => ∑ i ∈ a.ports, g ⟨a,i⟩) = intensity beta b * (tip b).E g
  three : ∀ a, 0 < (vertex false).atom a → a.n = 3

namespace Frame
variable (F : Frame)

def ratio := F.beta / 3
def mass (b : Bool) := if b then (1:ℝ) else F.ratio

theorem intensity_pos (b : Bool) : 0 < intensity F.beta b := by
  cases b
  · exact (by norm_num : (0:ℝ) < 3)
  · exact F.pos
theorem mass_pos (b : Bool) : 0 < F.mass b := by
  cases b
  · exact div_pos F.pos (by norm_num)
  · exact zero_lt_one
theorem socket_mass (b : Bool) : F.mass b * intensity F.beta b = F.beta := by
  cases b <;> simp [mass,intensity,ratio]

theorem width (b : Bool) : (F.vertex b).E (fun a => a.n) = intensity F.beta b := by
  simpa only [Board.ports,sum_const,nsmul_eq_mul,mul_one,card_range,Law.E_const] using
    F.palm b (fun _ => 1)

theorem pointed (b : Bool) (v : Focus) :
    intensity F.beta b * (F.tip b).atom v = (F.vertex b).atom v.board * ind v.fits := by
  have he := (F.palm b (fun w => ind (w = v))).symm
  rw [Focus.fits,← Law.indicator (F.vertex b) v.board
    (fun a => ind (v.root ∈ a.ports))]
  refine he.trans (Law.E_congr _ fun a => ?_)
  rcases v with ⟨a',i⟩
  by_cases h : a = a'
  · subst a'
    simp [ind]
  · simp [ind,h]

theorem tip_pos {b : Bool} {v : Focus} (h : 0 < (F.tip b).atom v) :
    0 < (F.vertex b).atom v.board ∧ v.fits := by
  have hh := mul_pos (F.intensity_pos b) h
  rw [F.pointed] at hh
  exact ⟨pos_of_mul_pos_left hh (ind_nonneg _),by
    by_contra hn; rw [ind_false hn,mul_zero] at hh; exact lt_irrefl _ hh⟩

theorem reverse (b : Bool) (g : Focus → ℕ → ℝ) :
    (F.tip b).E (fun v => ∑ j ∈ v.rest, g v j) =
    (F.tip b).E (fun v => ∑ j ∈ v.rest, g (v.turn j) v.root) := by
  apply mul_left_cancel₀ (F.intensity_pos b).ne'
  rw [← F.palm,← F.palm]
  apply Law.E_congr
  intro a
  change (∑ i ∈ a.ports, ∑ j ∈ a.ports.erase i, g ⟨a,i⟩ j) =
    ∑ i ∈ a.ports, ∑ j ∈ a.ports.erase i, g ⟨a,j⟩ i
  simp_rw [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]

def history : Bool → ℕ → Law Hist
  | _, 0 => Law.pure Hist.empty
  | b, n+1 => (F.tip b).bind fun v =>
      (iid v.rest (history (!b) n)).map (.node v)

def classes (b : Bool) (n : ℕ) :=
  (F.vertex b).joint (fun a => iid a.ports (F.history (!b) n))

def pairs (n : ℕ) := (F.history true n).prod (F.history false n)

theorem view (b : Bool) (n : ℕ) :
    (F.history b n).bind (fun x => (F.history (!b) n).map (orient b x)) = F.pairs n := by
  cases b
  · apply Law.ext
    intro g
    exact Law.E_comm _ _ fun y x => g (x,y)
  · rfl

theorem history_cut (b : Bool) (n : ℕ) :
    (F.history b (n+1)).map (Hist.cut n) = F.history b n := by
  induction n generalizing b with
  | zero =>
    apply Law.ext
    intro f
    simp [history]
  | succ n ih =>
    conv_lhs => arg 1; rw [history]
    conv_rhs => rw [history]
    apply Law.ext
    intro f
    simp only [Law.E_map,Law.E_bind,Hist.cut]
    apply Law.E_congr
    intro v
    have hh := Law.batch_map v.rest (fun _ => F.history (!b) (n+1)) (fun _ => Hist.cut n)
    simp only [ih] at hh
    refine Eq.trans ?_ (congrArg (fun Q => Law.E Q (fun t => f (.node v t))) hh)
    simp only [iid,Law.E_map]
    apply Law.E_congr_pos
    intro x hx
    apply congrArg f
    apply congrArg (Hist.node v)
    exact (Law.Padded.trim_eq (x := fun i => Hist.cut n (x i)) (s := v.rest)
      (fun i hi => by dsimp only; rw [Law.padded hx i hi,Hist.cut_default])).symm

theorem branch_law (b : Bool) (n : ℕ) :
    (F.tip b).bind (fun v => (iid v.rest (F.history (!b) n)).map (branch n v)) =
      F.history b n := by
  rw [← F.history_cut b n,history]
  apply Law.ext
  intro f
  simp only [Law.E_map,Law.E_bind]
  apply Law.E_congr
  intro v
  exact Law.E_congr_pos _ fun x hx => by rw [branch,(Law.padded hx).trim_eq]

end Frame

end ThreeSat.Network
