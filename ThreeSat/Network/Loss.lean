module
public import ThreeSat.Network.Heads
import all ThreeSat.Network.Heads
@[expose] public section


/-! The peel test in the original alphabet. A variable may decline to
act on a defective tuple. Only variables that set a literal false are
required to carry the corresponding warning there. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network


abbrev Decision := Label → Option Bool

def Focus.otherSign (v : Focus) :=
  v.board.ports.filter (fun j => v.board.sign j = !(v.board.sign v.root))

theorem Focus.other_subset (v : Focus) : v.otherSign ⊆ v.rest := by
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_erase.mpr ⟨?_,hi⟩
  rintro rfl
  cases h : v.board.sign v.root <;> simp [h] at he

def falseAt (w : Decision) (z : Point) :=
  w z.1 = some (!(z.1.1.1.sign z.2))

structure Responsible (G : Plant) (w : Decision) : Prop where
  var : ∀ a, 0 < (G.labels true).atom a → ∀ i ∈ a.1.1.ports,
    falseAt w (a,i) → a.2 i = .A
  cl : ∀ c, 0 < (G.labels false).atom c → ∃ j ∈ c.1.1.ports, c.2 j ≠ .A

namespace Plant
variable (G : Plant) (w : Decision)

def held (p : Tag → ℝ) (z : Point) :=
  ∏ i ∈ (focus z).rest, p (tag G.depth false z.1 i)

def cross (b : Bool) (f : Point → ℝ) (i : Tag) :=
  (G.move b i).E f

def any (p : Tag → ℝ) (z : Point) :=
  1 - ∏ i ∈ (focus z).otherSign, (1 - p (tag G.depth true z.1 i))

def need (p : Tag → ℝ) (z : Point) :=
  if falseAt w z then 1 else if w z.1 = none then G.any p z else 0

def test : ℕ → Point → ℝ
  | 0, z => if falseAt w z then 1 else if w z.1 = none then 1 else 0
  | n+1, z => G.need w (G.cross false (G.held (G.cross true (test n)))) z

def alarm (n : ℕ) (z : Point) := if w z.1 = none then G.test w n z else 0

def loss (n : ℕ) := G.beta * (G.visit true).E (G.alarm w n)

def actions (x : G.X true) := w x.val

open ThreeSat.Explore
theorem protected_w {w : Decision} (h : Responsible G w) :
    Protected G.format (G.actions w) := by
  intro y
  obtain ⟨j,hj,hc⟩ := h.cl y.val y.2
  have hh : y.val.1.1.n = 3 := G.three_at (G.visible y)
  refine ⟨⟨j,(mem_range.mp hj).trans_eq hh⟩,?_⟩
  intro a i hi he _ hn
  change G.port a i = G.port y j at he
  have hs := congrArg Subtype.val he
  rw [G.val_port a hi,G.val_port y hj] at hs
  exact hc ((congrArg Prod.snd hs).symm.trans (h.var _ a.2 i hi hn))

theorem crossing {b : Bool} (f : (G.face b).X → ℕ → ℝ) (g : Point → ℝ)
    (h : ∀ (x : G.X b) (i : ℕ), f x i = g (x.val,i)) (i : G.I) :
    mix (G.face b) f i = G.cross b g i := by
  erw [mix_E,cross,← G.drawn b i,Law.E_map]
  exact Law.E_congr _ fun x => h x.1 x.2

theorem crossing_valid {b : Bool} (f : (G.face b).X → ℕ → ℝ) (g : Point → ℝ)
    (h : ∀ (x : G.X b) (i : ℕ), i ∈ x.val.1.1.ports → f x i = g (x.val,i)) (i : G.I) :
    mix (G.face b) f i = G.cross b g i := by
  erw [mix_E,cross,← G.drawn b i,Law.E_map]
  exact Law.E_congr_pos _ fun x hx => h x.1 x.2 (G.draw_pos hx).1

theorem test_eq (n : ℕ) (x : G.X true) (j : ℕ) :
    rate G.format (G.actions w) n x j = G.test w n (x.val,j) := by
  induction n generalizing x j with
  | zero => rfl
  | succ n ih =>
    let f := rate G.format (G.actions w) n
    let g := G.test w n
    have hf := G.crossing (b := true) f g ih
    have hh (y : G.X false) (i : ℕ) :
        allRate (G.face false) (mix (G.face true) f) y i =
          G.held (G.cross true g) (y.val,i) := by
      refine prod_congr rfl fun k hk => ?_
      exact (hf (G.port y k)).trans (congrArg (G.cross true g)
        (G.val_port y (mem_of_mem_erase hk)))
    have hr := G.crossing (b := false) _ _ hh
    have he : starRate G.format f x j =
        G.any (G.cross false (G.held (G.cross true g))) (x.val,j) := by
      refine congrArg ((1:ℝ) - ·) (prod_congr rfl fun k hk => ?_)
      exact congrArg ((1:ℝ) - ·) ((hr (G.port x k)).trans
        (congrArg (G.cross false (G.held (G.cross true g)))
          (G.val_port x (mem_filter.mp hk).1)))
    simp only [rate]
    unfold f at he
    rw [he]
    rfl

theorem score_eq (n : ℕ) :
    risk G.format (G.actions w) n = G.unit * G.loss w n := by
  have he : terminalSum G.format = 0 := by
    exact sum_eq_zero fun _ _ => by simp [terminalWidth,format]
  erw [risk,he,zero_add,loss,← mul_assoc,← volume,← G.stock_intensity true,mul_assoc,
    ← G.visit_E,Law.E_live,mul_sum,score]
  refine sum_congr rfl fun (x : G.X true) _ => ?_
  change G.stock true * (G.labels true).atom x.val * _ = _
  rw [mul_assoc]
  refine congrArg (G.stock true * ·) (congrArg ((G.labels true).atom x.val * ·)
    (sum_congr rfl fun j _ => ?_))
  erw [supportRate,G.test_eq]
  rfl

end Plant

end ThreeSat.Network
