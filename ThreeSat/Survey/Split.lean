module
public import ThreeSat.Survey.Edge
import all ThreeSat.Survey.Edge
@[expose] public section


/-! Deleting the distinguished request splits the consistency test
into a sending event and a non-sending event. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function
def plug (v : Focus) (y : Bool) (x : Bits) := update x v.root y

theorem quiet_plug {v : Focus} (hv : v.fits) (x : Bits) (y d : Bool) :
    silent v.board.ports v.board d (plug v y x) ↔
      (same v = d → y = false) ∧ silent v.rest v.board d x := by
  constructor
  · intro h
    refine ⟨fun he => by simpa [plug] using h _ hv he, fun i hi e => ?_⟩
    simpa only [plug,update_of_ne (Focus.other hi)] using h i (mem_of_mem_erase hi) e
  · rintro ⟨h,h'⟩ i hi e
    by_cases he : i = v.root
    · subst i; rw [plug,update_self]; exact h e
    rw [plug,update_of_ne he]
    exact h' i (mem_erase.mpr ⟨he,hi⟩) e

theorem full_rest (v : Focus) (x : Bits) (y : Bool) :
    full v.rest (plug v y x) ↔ full v.rest x := by
  unfold full
  exact forall_congr' fun i => forall_congr' fun hi =>
    by rw [plug,update_of_ne (Focus.other hi)]

theorem full_plug {v : Focus} (hv : v.fits) (x : Bits) (y : Bool) :
    full v.board.ports (plug v y x) ↔ y = true ∧ full v.rest x := by
  rw [← full_rest v x y]
  constructor
  · intro h
    exact ⟨by simpa [plug] using h _ hv, fun i hi => h i (mem_of_mem_erase hi)⟩
  · rintro ⟨h,h'⟩ i hi
    by_cases he : i = v.root
    · subst i; rw [plug,update_self,h]
    exact h' i (mem_erase.mpr ⟨he,hi⟩)

theorem clean_var (v : Focus) (x : Bits) :
    clean true v.board x ↔ silent v.board.ports v.board (same v) x ∨
      silent v.board.ports v.board (!same v) x := by
  cases same v <;> simp [clean,or_comm]

theorem clean_in {b : Bool} {v : Focus} (hv : v.fits) (x : Bits) :
    clean b v.board (plug v true x) ↔ event b v false x := by
  cases b
  · simp [clean,full_plug hv,event]
  · rw [clean_var,quiet_plug hv,quiet_plug hv]
    simp [event]

theorem clean_else {b : Bool} {v : Focus} (hv : v.fits) (x : Bits) :
    ind (clean b v.board (plug v false x)) = ind (event b v true x) + ind (event b v false x) := by
  cases b
  · simp [clean,full_plug hv,event,ind_not]
  · rw [clean_var,quiet_plug hv,quiet_plug hv]
    by_cases he : silent v.rest v.board (!same v) x <;> simp [event,he]

theorem split {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) (f : Bits → ℝ) :
    (bits v.board.ports (val p)).E (fun y => ind (clean b v.board y)*f y) =
      let t := (send b v p).val
      let z := val p v.root
      scale b v p * (t*(1-z)*(trials b v p true).E (fun x => f (plug v false x)) +
        (1-t)*z*(trials b v p false).E (fun x => f (plug v true x)) +
        (1-t)*(1-z)*(trials b v p false).E (fun x => f (plug v false x))) := by
  have he (h y : Bool) := Law.mass_E_given (bits v.rest (val p)) (event b v h)
    (fun x => f (plug v y x))
  simp only [prob_event hv] at he
  simp only [bits,Law.E_isolate _ hv.fits,Scale.coin_E (val_valid p _)]
  change (bits v.rest (val p)).E (fun x =>
    val p v.root * (ind (clean b v.board (plug v true x))*f (plug v true x)) +
    (1-val p v.root)*(ind (clean b v.board (plug v false x))*f (plug v false x))) = _
  simp only [clean_in hv.fits,clean_else hv.fits,add_mul,Law.E_add,Law.E_scale,← he,trials]
  simp only [Bool.false_eq_true,if_false,if_true]
  ring

theorem factor {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) :
    charge b v.board (val p) = scale b v p * gap (send b v p) (p v.root) := by
  rw [← prob_clean (val_valid p)]
  have he := split hv p (fun _ => 1)
  simp only [mul_one,Law.E_const] at he
  refine he.trans ?_
  unfold gap val
  ring

def source (b : Bool) (a : Board) (p : Rates) :=
  (bits a.ports (val p)).given (clean b a)

theorem source_pos {b : Bool} {a : Board} (ha : Good b a) (p : Rates) {x : Bits}
    (hx : 0 < (source b a p).atom x) :
    0 < (bits a.ports (val p)).atom x ∧ clean b a x := by
  have h : 0 < (bits a.ports (val p)).mass (clean b a) := by
    rw [prob_clean (val_valid p)]; exact charge_pos ha p
  rw [source,Law.atom_given _ h,lt_div_iff₀ h,zero_mul] at hx
  exact ⟨pos_of_mul_pos_left hx (ind_nonneg _),Classical.byContradiction (by
    intro hn; rw [ind_false hn,mul_zero] at hx; exact lt_irrefl _ hx)⟩

theorem source_E {b : Bool} {a : Board} (ha : Good b a) (p : Rates) (f : Bits → ℝ) :
    (source b a p).E f =
      (bits a.ports (val p)).E (fun x => ind (clean b a x)*f x)/charge b a (val p) := by
  have h : 0 < (bits a.ports (val p)).mass (clean b a) := by
    rw [prob_clean (val_valid p)]; exact charge_pos ha p
  rw [source,Law.E_given _ h,prob_clean (val_valid p)]

def incoming (b : Bool) (s : State) := decide (s = into b)
def outgoing (b : Bool) (s : State) := decide (s = out b)

theorem integrate {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) (f : Bits → ℝ) :
    (source b v.board p).E f =
    (edge b (send b v p) (p v.root)).E (fun s =>
      (trials b v p (outgoing b s)).E fun x => f (plug v (incoming b s) x)) := by
  rw [source_E hv.good,split hv,edge_E,factor hv]
  dsimp only
  rw [mul_div_mul_left _ _ (scale_pos _ _ _).ne']
  cases b <;> simp [val,outgoing,incoming,out,into]

end ThreeSat.Survey

