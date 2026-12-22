module
public import ThreeSat.Survey.Bits
import all ThreeSat.Survey.Bits
@[expose] public section


/-! The two directions give one prior on the three edge states. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

def out (b : Bool) : State := if b then .A else .B
def into (b : Bool) := out (!b)

def gap (t p : Rate) : ℝ := 1-t.val*p.val
theorem gap_pos (t p : Rate) : 0 < gap t p :=
  sub_pos.mpr ((mul_le_of_le_one_right t.2.1 p.2.2.le).trans_lt t.2.2)

def edge (b : Bool) (t p : Rate) : Law State :=
  let g : Bool → Bool → State := fun x y =>
    if x then out b else if y then into b else .C
  ((Scale.coin t).prod (Scale.coin p)).restrict
    (fun z => ind (¬(z.1 = true ∧ z.2 = true))) (fun _ => ind_nonneg _) (by
      simp only [Law.E_prod,Scale.coin_E (rate_valid _)]
      convert gap_pos t p using 1
      simp [gap]
      ring) |>.map (fun z => g z.1 z.2)

theorem edge_E (b : Bool) (t p : Rate) (f : State → ℝ) :
    (edge b t p).E f =
    (t.val*(1-p.val)*f (out b) + (1-t.val)*p.val*f (into b) +
      (1-t.val)*(1-p.val)*f .C)/gap t p := by
  simp [edge,Law.restrict,Scale.coin_E (rate_valid _),gap]
  congr 1 <;> ring

theorem edge_flip (b : Bool) (t p : Rate) : edge (!b) t p = edge b p t := by
  apply Law.ext
  intro f
  simp only [edge_E,into,Bool.not_not,gap]
  congr 1 <;> ring

theorem out_atom (b : Bool) (t p : Rate) :
    (edge b t p).atom (out b) = t.val*(1-p.val)/gap t p := by
  cases b <;> simp [Law.atom,Law.mass,edge_E,out,into]

theorem into_atom (b : Bool) (t p : Rate) :
    (edge b t p).atom (into b) = (1-t.val)*p.val/gap t p := by
  cases b <;> simp [Law.atom,Law.mass,edge_E,out,into]

theorem free_atom (b : Bool) (t p : Rate) :
    (edge b t p).atom .C = (1-t.val)*(1-p.val)/gap t p := by
  cases b <;> simp [Law.atom,Law.mass,edge_E,out,into]

theorem gap_flip (p t : Rate) : gap p t = gap t p := by unfold gap; rw [mul_comm]

def same (v : Focus) := v.board.sign v.root

def field (v : Focus) (p : Rates) (d : Bool) : Stability.Factor :=
  ⟨absent v.rest v.board d (val p),absent_range _ _ _ _⟩

def factors (v : Focus) (p : Rates) : Stability.Pair :=
  (field v p (same v),field v p (!same v))

def product (s : Finset ℕ) (p : Rates) : Rate :=
  if h : s.Nonempty then ⟨∏ i ∈ s, val p i,prod_range h _⟩ else default

def send (b : Bool) (v : Focus) (p : Rates) : Rate :=
  if b then Stability.message (factors v p) else product v.rest p

def scale (b : Bool) (v : Focus) (p : Rates) : ℝ :=
  if b then Stability.norm (field v p (same v)) (field v p (!same v)) else 1

structure Ready (b : Bool) (v : Focus) : Prop where
  fits : v.fits
  good : Good b v.board

theorem Ready.rest {v : Focus} (hv : Ready false v) : v.rest.Nonempty := by
  rw [← card_pos,Focus.rest,card_erase_of_mem hv.fits,Board.ports,card_range,hv.good rfl]
  decide

theorem Ready.of_tip {F : Frame} {b : Bool} {v : Focus} (h : 0 < (F.tip b).atom v) :
    Ready b v :=
  ⟨(F.tip_pos h).2,fun e => F.three _ (e ▸ (F.tip_pos h).1)⟩

theorem send_false {v : Focus} (hv : Ready false v) (p : Rates) :
    (send false v p).val = ∏ i ∈ v.rest, val p i := by
  simp [send,product,hv.rest]

theorem send_true (v : Focus) (p : Rates) :
    (send true v p).val = Stability.root (field v p (same v)) (field v p (!same v)) := rfl

theorem scale_pos (b : Bool) (v : Focus) (p : Rates) : 0 < scale b v p := by
  cases b
  · exact zero_lt_one
  · exact Stability.norm_pos (field v p _).2 (field v p _).2

theorem field_congr {v : Focus} {p q : Rates} (h : ∀ j ∈ v.rest, p j = q j) (d : Bool) :
    field v p d = field v q d :=
  by
    apply Subtype.ext
    dsimp only [field,absent]
    exact prod_congr rfl fun j hj => by simp only [val,h j hj]

theorem send_congr {v : Focus} {p q : Rates} (h : ∀ j ∈ v.rest, p j = q j) (b : Bool) :
    send b v p = send b v q := by
  cases b
  · simp only [send,Bool.false_eq_true,if_false,product]
    split
    · apply Subtype.ext
      dsimp only
      exact prod_congr rfl fun j hj => by simp only [val,h j hj]
    · rfl
  · simp only [send,factors,field_congr h,if_true]

theorem send_update (b : Bool) (v : Focus) (p : Rates) (x : Rate) :
    send b v (Function.update p v.root x) = send b v p :=
  send_congr (fun _ h => Function.update_of_ne (Focus.other h) _ _) _

def event (b : Bool) (v : Focus) (hot : Bool) (x : Bits) : Prop :=
  if b then
    if hot then silent v.rest v.board (same v) x ∧ ¬ silent v.rest v.board (!same v) x
    else silent v.rest v.board (!same v) x
  else if hot then full v.rest x else ¬full v.rest x

def trials (b : Bool) (v : Focus) (p : Rates) (hot : Bool) :=
  (bits v.rest (val p)).given (event b v hot)

theorem prob_event {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) (hot : Bool) :
    (bits v.rest (val p)).mass (event b v hot) = scale b v p *
      (if hot then (send b v p).val else 1-(send b v p).val) := by
  cases b
  · cases hot
    · simp only [Law.mass,event,Bool.false_eq_true,if_false,ind_not,Law.E_sub,Law.E_const,
        scale,one_mul,send_false hv]
      exact congrArg ((1:ℝ)-·) (prob_full (val_valid p) _)
    · simp only [if_true,Bool.false_eq_true,if_false,scale,one_mul,send_false hv]
      exact prob_full (val_valid p) _
  · let U := field v p (same v)
    let V := field v p (!same v)
    have he := Stability.norm_pos U.2 V.2
    cases hot
    · change _ = Stability.norm U V * (1-Stability.root U V)
      rw [Stability.one_sub_root U.2 V.2,mul_div_cancel₀ _ he.ne']
      exact prob_silent (val_valid p) v.rest v.board (!same v)
    · have hnot (E F : Prop) : ind (E ∧ ¬F) = ind E - ind (E ∧ F) := by
        by_cases e : E <;> by_cases f : F <;> simp [e,f]
      change _ = Stability.norm U V * Stability.root U V
      rw [Stability.root,mul_div_cancel₀ _ he.ne',mul_one_sub]
      simp only [Law.mass,event,if_true,hnot,Law.E_sub]
      exact congrArg₂ (·-·) (prob_silent (val_valid p) v.rest v.board (same v))
        (prob_both (val_valid p) v.rest v.board (same v))

theorem cool_pos {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) :
    0 < (bits v.rest (val p)).mass (event b v false) := by
  rw [prob_event hv]
  exact mul_pos (scale_pos _ _ _) (sub_pos.mpr (send b v p).2.2)

end ThreeSat.Survey
