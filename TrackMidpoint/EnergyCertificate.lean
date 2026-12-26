module
public import TrackMidpoint.EnergyRows
import all TrackMidpoint.EnergyRows
@[expose] public section

/-!
For each original block certify a program for the retained rows and one
for the columns of the quadratic form. Both are checked as functions
before they see any sample. Add the blocks, then check every column once.
-/
namespace TrackMidpoint.Energy
open TrackBatch Radix Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Charge

abbrev Program := (Nat → Nat → Nat) → (Nat → Nat) → Nat

def program (ws : List Nat) : Program := fun add term =>
  ws.foldr (fun w z => add (term w) z) 0

def unpack (c : Program) (i : Nat) :=
  c Nat.add (fun w => Nat.mul (Lanes.lane 320 w i) w)

theorem unpack_eq (ws : List Nat) : unpack (program ws) = column ws := rfl

def merge (f g : Vec) : Vec := fun i => Nat.add (f i) (g i)
theorem column_append (xs ys : List Nat) : column (xs++ys) = merge (column xs) (column ys) := by
  funext i
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change Lanes.lane 320 x i * x + column (xs++ys) i =
      (Lanes.lane 320 x i * x + column xs i) + column ys i
    rw [ih,add_assoc]
    rfl

def Stored (n cut : Nat) (both : Bool) (ts : List (List PackedBeam))
    (size : Nat) (near : Fast.Cost) (m : Vec) : Prop :=
  ∃ vs, Space (n+3) vs ∧ vs.length = size ∧ m = column (packed (n+3) vs) ∧
    ∀ y h u v b, guard n cut y h u v b = true →
      (Fast.original both n ts.flatten y h u v b : Int) ≤
      (factor both : Int) * ((near y h u v b : Int) + payment n y b vs)

def empty : Vec := fun _ => 0
theorem start (n cut : Nat) (both : Bool) : Stored n cut both [] 0 Fast.zero empty := by
  refine ⟨[],fun _ h => False.elim (List.not_mem_nil h),rfl,rfl,?_⟩
  intro y h u v b _
  rw [List.flatten_nil,Fast.start]
  simp [Fast.zero,payment]

noncomputable def kept (both : Bool) (cut : Nat) (xs : List PackedBeam) :=
  Fast.code false (keep cut (used both xs))

def planesIn (both : Bool) (n cut : Nat) (xs : List PackedBeam) := rows n cut (used both xs)

def build (both : Bool) (n cut : Nat) (xs : List PackedBeam) :=
  program (packed (n+3) (planesIn both n cut xs))

theorem local_bound {n cut b : Nat} {both : Bool} {xs : List PackedBeam}
    {y : Data} {h u v : Vec} {c : Fast.Code}
    (hp : 0 < n) (hn : n ≤ 166) (hc : kept both cut xs = c)
    (hr : RowsOK n cut (used both xs) = true) (hg : guard n cut y h u v b = true) :
    (Fast.original both n xs y h u v b : Int) ≤
      (factor both : Int) * ((Fast.execute false n c y h u v b : Int) +
        payment n y b (planesIn both n cut xs)) := by
  rw [← hc,kept,Fast.execute_eq]
  unfold Fast.original
  rw [charge_sum,charge_sum false,split cut (used both xs),Int.natCast_mul,Int.natCast_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  rw [show factor false = 1 by rfl,one_mul]
  exact add_le_add (le_refl _) (omitted_bound hp hn hr hg)

theorem step (n cut : Nat) (both : Bool) (xs : List PackedBeam)
    (ts : List (List PackedBeam)) (k size : Nat) (c : Fast.Code) (p : Program)
    (near : Fast.Cost) (m : Vec)
    (hp : Nat.blt 0 n = true) (hn : Nat.ble n 166 = true)
    (he : xs.length % 2 = 0)
    (hr : RowsOK n cut (used both xs) = true)
    (hl : (planesIn both n cut xs).length = k)
    (hc : kept both cut xs = c) (hw : build both n cut xs = p)
    (ht : Stored n cut both ts size near m) :
    Stored n cut both (xs::ts) (k+size) (Fast.join (Fast.execute false n c) near)
      (merge (unpack p) m) := by
  obtain ⟨vs,hv,hs,hm,ho⟩ := ht
  refine ⟨planesIn both n cut xs ++ vs,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact space hr x hx
    · exact hv x hx
  · rw [List.length_append,hl,hs]
  · rw [← hw,hm,build,unpack_eq]
    unfold packed
    rw [List.map_append,column_append]
  · intro y h u v b hg
    have a := local_bound (Nat.blt_eq.mp hp) (Nat.ble_eq.mp hn) hc hr hg
    have d := ho y h u v b hg
    unfold Fast.original at a d ⊢
    rw [List.flatten_cons,bound_append both _ xs ts.flatten (fun _ => he),Int.natCast_add]
    refine le_trans (add_le_add a d) (le_of_eq ?_)
    rw [payment_add,Fast.join,show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,Int.natCast_add]
    ring

def ColumnOK (f : Vec) (i w : Nat) := w = f i

def bill (n size : Nat) (both : Bool) (near : Fast.Cost) (m : Vec) : Fast.Cost :=
  fun y h u v b =>
    let e := energy (n+3) m (plus n y b) (minus n y)
    Nat.mul (factor both) (Nat.add (near y h u v b)
      (Nat.add (Nat.shiftLeft e 327) (Nat.shiftLeft size 433)))

/-- Use the full calculation if any check fails or the new bound is too loose. -/
def screen (n cut limit : Nat) (old fast : Fast.Cost) : Fast.Cost :=
  fun y h u v b =>
    bif guard n cut y h u v b then
      let z := fast y h u v b
      bif Nat.ble z limit then z else old y h u v b
    else old y h u v b

def Majorizes (old new : Fast.Cost) : Prop :=
  ∀ y h u v b, old y h u v b ≤ new y h u v b

theorem finish (n cut limit : Nat) (both : Bool) (ts : List (List PackedBeam))
    (size : Nat) (near : Fast.Cost) (m mat : Vec) (old : Fast.Cost)
    (hn : Nat.ble n 166 = true) (hl : Nat.ble size 11200 = true)
    (ho : Fast.original both n ts.flatten = old)
    (hs : Stored n cut both ts size near m)
    (hm : Index.Segment (ColumnOK m) 0 (n+3) mat) :
    Majorizes old (screen n cut limit old (bill n size both near mat)) := by
  intro y h u v b
  unfold screen
  cases hg : guard n cut y h u v b with
  | false => exact le_refl _
  | true =>
    rw [Bool.cond_true]
    dsimp only
    cases Nat.ble (bill n size both near mat y h u v b) limit with
    | false => exact le_refl _
    | true =>
      rw [Bool.cond_true]
      obtain ⟨xs,hx,he,hcol,hok⟩ := hs
      have ha := Nat.ble_eq.mp hn
      have hb := input_valid ha (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).2
      have hc : Correct (n+3) xs mat := by rw [hcol] at hm; exact hm
      have hd := energy_eq hc (by omega) (by omega) hx (he.trans_le (Nat.ble_eq.mp hl)) hb.1 hb.2
      apply Int.ofNat_le.mp
      rw [← ho]
      refine le_trans (hok y h u v b hg) (le_of_eq ?_)
      unfold bill payment
      simp only [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,
        show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl,
        show ∀ x y, Nat.shiftLeft x y = x*2^y from Nat.shiftLeft_eq,
        Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int,he,hd]
      ring

#print axioms finish
end TrackMidpoint.Energy
