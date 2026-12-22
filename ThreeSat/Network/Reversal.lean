module
public import ThreeSat.Network.Frame
import all ThreeSat.Network.Frame
@[expose] public section


/-! Orienting and reorienting sockets before adding colours. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Frame
variable (F : Frame)

theorem spoke (b : Bool) (n : ℕ) (g : Focus → Row Hist → ℝ) :
    (F.classes b n).E (fun a => ∑ j ∈ a.1.ports, g ⟨a.1,j⟩ a.2) =
     intensity F.beta b * (F.tip b).E (fun v =>
      (iid v.board.ports (F.history (!b) n)).E (g v)) := by
  rw [← F.palm,classes,Law.E_joint]
  simp only [Law.E_sum]

theorem attached (b : Bool) (n : ℕ) (g : Focus → Row Hist → Hist → ℝ) :
    (F.classes b n).E (fun a => ∑ i ∈ a.1.ports,
      g ⟨a.1,i⟩ (Law.trim (a.1.ports.erase i) a.2) (a.2 i)) =
    intensity F.beta b * (F.tip b).E (fun v =>
      (iid v.rest (F.history (!b) n)).E fun t => (F.history (!b) n).E (g v t)) := by
  refine (F.spoke b n (fun v u => g v (Law.trim v.rest u) (u v.root))).trans ?_
  apply congrArg (intensity F.beta b * ·)
  exact Law.E_congr_pos _ fun v hv => Law.E_drop (fun _ => F.history (!b) n)
    (F.tip_pos hv).2 (g v)

theorem measure (b : Bool) (n : ℕ) (f : Key → ℝ) :
    (F.classes b n).E (fun a => ∑ i ∈ a.1.ports, f (key n b a i)) =
      intensity F.beta b * (F.pairs n).E f := by
  rw [← F.view b n,← F.branch_law b n]
  let g (v : Focus) (u : Row Hist) (x : Hist) := f (orient b (branch n v u) x)
  refine Eq.trans ?_ (F.attached b n g)
  apply Law.E_congr
  intro a
  exact sum_congr rfl fun i _ => by
    unfold key g branch
    simp only [Focus.rest,Law.trim_trim _ (Subset.refl _)]

theorem class_pos {b : Bool} {n : ℕ} {a : Star} (h : 0 < (F.classes b n).atom a) :
    0 < (F.vertex b).atom a.1 ∧ Law.Padded a.1.ports a.2 ∧
      ∀ i ∈ a.1.ports, 0 < (F.history (!b) n).atom (a.2 i) := by
  change 0 < ((F.vertex b).joint _).atom a at h
  obtain ⟨ha,hb⟩ := (Law.joint_pos _ _ _).mp h
  exact ⟨ha,Law.batch_iff.mp hb⟩

theorem valid_hist {b : Bool} {n : ℕ} {x : Hist} (h : 0 < (F.history b n).atom x) :
    x.cut n = x := by
  cases n with
  | zero =>
    have he : Hist.empty = x := by
      by_contra hn
      simp [history,Law.atom,Law.mass,hn] at h
    rw [Hist.cut_zero,he]
  | succ n =>
    rw [← F.history_cut] at h
    obtain ⟨y,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp h
    exact Hist.cut_cut le_rfl _

theorem key_pos {b : Bool} {n : ℕ} {a : Star} (ha : 0 < (F.classes b n).atom a)
    {i : ℕ} (hi : i ∈ a.1.ports) : 0 < (F.pairs n).atom (key n b a i) := by
  have he := F.measure b n (fun k => ind (k = key n b a i))
  change _ = _ * (F.pairs n).atom (key n b a i) at he
  apply pos_of_mul_pos_right _ (F.intensity_pos b).le
  rw [← he,Law.E_eq]
  refine sum_pos' (fun y _ => mul_nonneg (Law.atom_nn _ _) (sum_nonneg fun _ _ => ind_nonneg _))
    ⟨a,(Law.mem _ _).mpr ha,mul_pos ha ?_⟩
  exact sum_pos' (fun _ _ => ind_nonneg _) ⟨i,hi,by simp⟩

end Frame

end ThreeSat.Network
