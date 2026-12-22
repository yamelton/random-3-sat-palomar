module
public import ThreeSat.Cut.Spread
import all ThreeSat.Cut.Spread
public import ThreeSat.Network.Signals
import all ThreeSat.Network.Signals
@[expose] public section


/-! Mask the incoming parent history. Its descendants are restored
by using whichever completion is being compared. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

def restore (z : Point) (y : Hist) : Point :=
  (((z.1.1.1,Function.update z.1.1.2 z.2 y),z.1.2),z.2)

def mask (z : Point) := restore z default

def substitute (b : Bool) (i : Tag) (y : Hist) : Tag :=
  (orient b (atSide b i.1) y,i.2)

@[simp] theorem beyond_substitute (b : Bool) (i : Tag) (y : Hist) :
    beyond b (substitute b i y) = y := outside _ _ _

@[simp] theorem original (b : Bool) (i : Tag) : substitute b i (beyond b i) = i := by
  simp only [substitute,beyond,reorient]

theorem restore_mask (z : Point) (y : Hist) : restore (mask z) y = restore z y := by
  simp [mask,restore]

theorem restore_original (z : Point) : restore z (z.1.1.2 z.2) = z := by
  simp [restore]

theorem away_restore (z : Point) (y : Hist) : away (restore z y) = away z :=
  Law.trim_erase_update _ _ _ _

theorem child_key (b : Bool) (n : ℕ) {z : Point} {j : ℕ} (hj : j ∈ (focus z).rest)
    (y : Hist) :
    tag n b (restore z y).1 j = substitute (!b) (tag n b z.1 j) (propagate n z j y) := by
  simp only [tag,key,restore,substitute,outside,orient_flip,Function.update_of_ne (show j ≠ z.2 from Focus.other hj)]
  rfl

def discrepancy (b : Bool) (K J : Kernel M) : Probe :=
  fun i y => (K i).drift (J (substitute b i y))

theorem record_cost (n : ℕ) (b : Bool) (K J : Kernel M) (z : Point) (y : Hist) :
    (record n b K z).drift (record n b J (restore z y)) ≤
      ∑ j ∈ (focus z).rest, discrepancy (!b) K J (tag n b z.1 j) (propagate n z j y) := by
  rw [record,record,away_restore]
  apply le_trans (Law.drift_map _ _ _)
  apply le_trans (Law.drift_batch _ _ _)
  exact le_of_eq (sum_congr rfl fun j hj => by rw [child_key b n hj]; rfl)

namespace Plant
variable (G : Plant)

def silent (b : Bool) (i : Tag) := (G.move b i).map mask
def shoot (b : Bool) (R : Tag → Law Point) (K : Kernel M) : Kernel M :=
  fun i => (R i).bind (fun z => record G.depth b K (restore z (beyond b i)))

def error (b : Bool) (R : Tag → Law Point) : Probe :=
  fun i y => (G.silent b i).hellinger (R (substitute b i y))

theorem original_fire (b : Bool) (K : Kernel M) (i : Tag) (hi : 0 < G.tags.atom i) :
    G.fire b K i = G.shoot b (G.silent b) K i := by
  apply Law.ext
  intro f
  simp only [fire,shoot,silent,Law.E_bind,Law.E_map,restore_mask]
  exact Law.E_congr_pos _ fun z hz => by
    have hh := congrArg (beyond b) (G.move_pos hi hz).2
    rw [← hh,beyond_center,restore_original]

theorem one_step (b : Bool) (R : Tag → Law Point) (K J : Kernel M) (i : Tag) (hi : 0 < G.tags.atom i) (y : Hist) :
    discrepancy b (G.fire b K) (G.shoot b R J) i y ≤
      2 * G.error b R i y + G.rise b (discrepancy (!b) K J) i y := by
  rw [discrepancy,G.original_fire b K i hi,shoot,shoot,beyond_substitute]
  apply le_trans (Law.drift_bind _ _ _ _)
  refine add_le_add (Law.drift_hel _ _) ?_
  rw [silent,Law.E_map,rise]
  apply Law.E_mono_pos
  intro z hz
  have hh := congrArg (beyond b) (G.move_pos hi hz).2
  rw [restore_mask,restore_mask,← hh,beyond_center,restore_original]
  exact record_cost _ _ _ _ _ _

end Plant

end ThreeSat.Network
