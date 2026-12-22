module
public import ThreeSat.Local.Gate
import all ThreeSat.Local.Gate
@[expose] public section


/-! Compare the actual peel test with any transition rule that
does not inspect the exterior history. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Plant
variable (G : Plant)


def liftAt (b : Bool) (p : Response) (i : Tag) := p (atSide b i.1) i.2
def errorAt (b : Bool) (a : Tag → ℝ) (p : Response) :=
  G.tags.E fun i => |a i - liftAt b p i|

def sendTest (H : Advice) (b : Bool) (f : Point → ℝ) : Response :=
  fun x s => (H b x s).E f

def chain (H : Advice) (w : Decision) : ℕ → Point → ℝ
  | 0 => init w
  | k+1 => run w true (sendTest H false (run w false (sendTest H true (chain H w k))))

def demand (H : Advice) (w : Decision) (k : ℕ) :=
  sendTest H true (fun z => report w z (chain H w k z))

def avg (b : Bool) (p : Response) := G.tags.E (liftAt b p)

def hitRate (b : Bool) (w : Decision) (a : Tag → ℝ) (z : Point) :=
  gate w b z fun i => a (tag G.depth b z.1 i)

def slack (f g : Point → ℝ) (b : Bool) :=
  (G.visit b).E fun z => |f z - g z|

theorem send_cost {g : Point → ℝ} (H : Advice) (b : Bool) (f : Point → ℝ)
    (hg : ∀ z, Valid (g z)) (he : ∀ z, g (mask z) = g z) :
    G.errorAt b (G.cross b f) (sendTest H b g) ≤ G.slack f g b + G.localError H b := by
  rw [slack,← G.move_E b (fun _ z => |f z - g z|),localError,← Law.E_add]
  apply Law.E_mono_pos
  intro i _
  have hh := (G.silent b i).test_abs (localGuess H b i) g hg
  rw [silent,Law.E_map] at hh
  simp only [he] at hh
  change |(G.move b i).E f - (localGuess H b i).E g| ≤ _
  refine (abs_sub_le _ ((G.move b i).E g) _).trans (add_le_add ?_ hh)
  rw [← Law.E_sub]
  exact Law.E_abs _ _

theorem hit_cost {M : ℝ} (hm : G.Children M) (b : Bool) (w : Decision)
    {a : Tag → ℝ} {p : Response} (ha : ∀ i, Valid (a i)) (hp : ∀ x s, Valid (p x s))
    {t : ℝ} (ht : 0 < t) :
    G.slack (G.hitRate b w a) (run w b p) b ≤ t * G.errorAt (!b) a p + M/t := by
  refine le_trans ?_ (G.max_loss hm b (fun i => |a i - liftAt (!b) p i|)
    (fun i => ok_dist (ha i) (hp _ _)) ht)
  apply Law.E_mono
  intro z
  simp only [liftAt,tag,key,outside]
  exact gate_diff w b z (fun _ _ => ha _) (fun _ _ => hp _ _)

theorem cross_ok (b : Bool) {f : Point → ℝ} (hf : ∀ z, Valid (f z)) (i : Tag) :
    Valid (G.cross b f i) := ok_mean _ hf

theorem sent_ok (H : Advice) (b : Bool) {g : Point → ℝ} (hg : ∀ z, Valid (g z)) (x s) :
    Valid (sendTest H b g x s) := ok_mean _ hg

theorem hit_ok (w : Decision) (b : Bool) {a : Tag → ℝ} (ha : ∀ i, Valid (a i)) (z) :
    Valid (G.hitRate b w a z) := gate_valid w b z fun _ _ => ha _

theorem run_ok (w : Decision) (b : Bool) {p : Response} (hp : ∀ x s, Valid (p x s)) (z) :
    Valid (run w b p z) := gate_valid w b z fun _ _ => hp _ _

theorem test_succ (w : Decision) (k : ℕ) :
    G.test w (k+1) =
      G.hitRate true w (G.cross false (G.hitRate false w (G.cross true (G.test w k)))) := rfl

theorem test_ok (w : Decision) (k : ℕ) (z) : Valid (G.test w k z) := by
  induction k generalizing z with
  | zero => exact init_valid _ _
  | succ k ih => exact G.hit_ok w true (G.cross_ok false (G.hit_ok w false
      (G.cross_ok true ih))) z

theorem chain_ok (H : Advice) (w : Decision) (k : ℕ) (z) : Valid (chain H w k z) := by
  induction k generalizing z with
  | zero => exact init_valid _ _
  | succ k ih => exact run_ok w true (sent_ok H false (run_ok w false
      (sent_ok H true ih))) z

theorem chain_mask (H : Advice) {w : Decision} (h : Blind w) (k : ℕ) (z) :
    chain H w k (mask z) = chain H w k z := by
  cases k
  · exact init_mask h _
  · exact gate_mask h _ _ _

theorem loss_le (H : Advice) {w : Decision} (h : Blind w) (k : ℕ) :
    G.loss w k ≤ G.beta * (G.avg true (demand H w k) +
      (G.slack (G.test w k) (chain H w k) true + G.localError H true)) := by
  let g := fun z => report w z (chain H w k z)
  have hg (z) : Valid (g z) := by
    unfold g report
    split
    · exact chain_ok _ _ _ _
    · exact zero_ok
  have he (z) : g (mask z) = g z := by
    unfold g
    rw [report_mask h,chain_mask H h]
  have hw := G.send_cost H true (G.alarm w k) hg he
  have ha : G.slack (G.alarm w k) g true ≤ G.slack (G.test w k) (chain H w k) true :=
    Law.E_mono _ fun z => report_diff _ _ _ _
  rw [loss,← G.move_E true (fun _ z => G.alarm w k z)]
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  rw [add_comm,← sub_le_iff_le_add,avg,← Law.E_sub]
  exact le_trans (Law.E_mono _ fun i => le_abs_self _) (hw.trans (add_le_add ha le_rfl))

end Plant

end ThreeSat.Network

