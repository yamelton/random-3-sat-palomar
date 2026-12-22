module
public import ThreeSat.Survey.Split
import all ThreeSat.Survey.Split
@[expose] public section


/-! Exterior independence conditional on the edge state holds for the
exact star. The response is defined even for states of zero prior mass. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function

def trigger (b : Bool) (a : Board) (x : Bits) (i : ℕ) : Prop :=
  if b then ¬silent a.ports a (!(a.sign i)) x else full (a.ports.erase i) x

def emit (b : Bool) (a : Board) (x : Bits) : Configuration :=
  Law.trim a.ports fun i => if x i then into b else if trigger b a x i then out b else .C

def forced (v : Focus) (x : Bits) : Configuration :=
  Law.trim v.board.ports fun i =>
    if v.board.sign i = same v then .A else if x i then .B else .C

def patch (b : Bool) (v : Focus) (s : State) (x : Bits) : Configuration :=
  if b = true ∧ s = .A then forced v x
  else emit b v.board (plug v (incoming b s) x)

def response (b : Bool) (v : Focus) (p : Rates) (s : State) : Law Configuration :=
  (trials b v p (outgoing b s)).map (patch b v s)

def tuple (b : Bool) (a : Board) (p : Rates) : Law Configuration :=
  (source b a p).map (emit b a)

theorem emit_at {a : Board} {i : ℕ} (hi : i ∈ a.ports) (b : Bool) (x : Bits) :
    emit b a x i = if x i then into b else if trigger b a x i then out b else .C :=
  Law.trim_val _ hi

theorem emit_into {a : Board} {i : ℕ} (hi : i ∈ a.ports) (b : Bool) (x : Bits) :
    incoming b (emit b a x i) = x i := by
  rw [emit_at hi]
  cases b <;> cases x i <;> simp [into,out,incoming] <;> split <;> simp

theorem emit_forced {v : Focus} (hv : v.fits) {x : Bits} (hx : event true v true x) :
    forced v x = emit true v.board (plug v false x) := by
  have hh : silent v.rest v.board (same v) x ∧ ¬silent v.rest v.board (!same v) x := hx
  have hs : silent v.board.ports v.board (same v) (plug v false x) :=
    (quiet_plug hv x _ _).mpr ⟨fun _ => rfl,hh.1⟩
  have ho : ¬silent v.board.ports v.board (!same v) (plug v false x) :=
    fun h => hh.2 ((quiet_plug hv x _ _).mp h).2
  refine Law.trim_congr fun i hi => ?_
  by_cases he : v.board.sign i = same v
  · have hf := hs i hi he
    simp [he,hf,trigger,ho,out]
  · have hne : i ≠ v.root := by rintro rfl; exact he rfl
    have hh' : (!v.board.sign i) = same v := by
      cases h : v.board.sign i <;> cases h' : same v <;> simp_all only [Bool.not_true,
        Bool.not_false,not_true_eq_false]
    rw [if_neg he,show plug v false x i = x i from update_of_ne hne _ _]
    simp [trigger,hh',hs,into,out]

theorem event_pos {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) {s : State}
    (hs : 0 < (edge b (send b v p) (p v.root)).atom s) :
    0 < (bits v.rest (val p)).mass (event b v (outgoing b s)) := by
  by_cases h : s = out b
  · subst s
    rw [out_atom] at hs
    rw [lt_div_iff₀ (gap_pos _ _),zero_mul] at hs
    have ht := pos_of_mul_pos_left hs
      (sub_nonneg.mpr (p v.root).2.2.le)
    simp only [prob_event hv,outgoing,decide_true,if_true]
    exact mul_pos (scale_pos _ _ _) ht
  simp only [outgoing,decide_eq_false h]
  exact cool_pos hv p

theorem trials_event {b hot : Bool} {v : Focus} {p : Rates}
    (h : 0 < (bits v.rest (val p)).mass (event b v hot)) {x : Bits}
    (hx : 0 < (trials b v p hot).atom x) :
    event b v hot x := by
  rw [trials,Law.atom_given _ h] at hx
  by_contra hn
  rw [ind_false hn,mul_zero,zero_div] at hx
  exact lt_irrefl _ hx

theorem trial_eq {b : Bool} {v : Focus} {s : State} {x : Bits} (hv : v.fits)
    (hx : event b v (outgoing b s) x) :
    patch b v s x = emit b v.board (plug v (incoming b s) x) := by
  rw [patch]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact emit_forced hv hx
  · rfl

theorem self {b : Bool} {v : Focus} {s : State} {x : Bits} (hv : v.fits)
    (hx : event b v (outgoing b s) x) :
    patch b v s x v.root = s := by
  rw [trial_eq hv hx,emit_at hv]
  have hu (y : Bool) : plug v y x v.root = y := update_self _ _ _
  have hn : v.board.sign v.root = same v := rfl
  cases b
  · have hh (y : Bool) : trigger false v.board (plug v y x) v.root ↔ full v.rest x :=
      full_rest v x y
    cases s <;> simp [event,outgoing,out] at hx <;>
      simp [hu,incoming,into,out,hh,hx]
  · have hh (y : Bool) : trigger true v.board (plug v y x) v.root ↔
        ¬silent v.rest v.board (!same v) x := by simp [trigger,hn,quiet_plug hv]
    cases s <;> simp [event,outgoing,out] at hx <;>
      simp [hu,incoming,into,out,hh] <;> tauto

theorem tuple_edge {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates)
    (f : State → Configuration → ℝ) :
    (tuple b v.board p).E (fun c => f (c v.root) c) =
    (edge b (send b v p) (p v.root)).E (fun s => (response b v p s).E (f s)) := by
  rw [tuple,Law.E_map,integrate hv]
  refine Law.E_congr_pos _ fun s hs => Law.E_congr_pos _ fun x hx => ?_
  have he := trials_event (event_pos hv p hs) hx
  rw [← trial_eq hv.fits he,self hv.fits he]

theorem tuple_at {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) :
    (tuple b v.board p).map (fun c => c v.root) = edge b (send b v p) (p v.root) := by
  apply Law.ext
  intro f
  simpa only [Law.E_const] using! tuple_edge hv p (fun s _ => f s)

theorem response_congr {b : Bool} {v : Focus} {p q : Rates}
    (h : ∀ j ∈ v.rest, p j = q j) (s : State) :
    response b v p s = response b v q s := by
  have he : bits v.rest (val p) = bits v.rest (val q) := Law.batch_congr fun j hj => by
    simp only [val,h j hj]
  rw [response,trials,he]
  rfl

theorem tuple_safe {a : Board} (ha : Good false a) (p : Rates)
    {c : Configuration} (hc : 0 < (tuple false a p).atom c) : ∃ i ∈ a.ports, c i ≠ .A := by
  obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
  have hh : ¬full a.ports x := (source_pos ha p hx).2
  by_contra! h
  exact hh (fun i hi => by rw [← emit_into hi false x,h i hi]; rfl)

end ThreeSat.Survey
