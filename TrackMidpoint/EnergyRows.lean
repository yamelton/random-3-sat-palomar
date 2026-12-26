module
public import TrackMidpoint.EnergyError
import all TrackMidpoint.EnergyError
@[expose] public section

/-!
Each block still pays the original cost on the retained rows. On the other
rows the bound on the phase is uniform, so just two fixed vectors per
beam are needed. The input guards are independent of the number of rows.
-/
namespace TrackMidpoint.Energy
open TrackBatch Radix Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Charge

def check (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i z => z && p i) n

theorem check_at {n i : Nat} {p : Nat → Bool} (h : check n p = true)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (check n p && p n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ hr
    · exact ih hl (by omega)

def guard (n cut : Nat) (y : Data) (h u v : Vec) (b : Nat) :=
  check 41 (fun j => Nat.blt j cut || Nat.ble (h j) (2^208)) &&
  inputOK n y b &&
  check 183 (fun k => Nat.ble (u k) (2^262) && Nat.ble (v k) (2^262))

def eligible (n cut : Nat) (q : PackedBeam) :=
  Nat.ble cut q.key.1 && Nat.blt q.key.1 41 && Nat.blt (index q.key.2) 183 &&
  Nat.ble q.wt.toNat (2^46) && rowOK n q.re && rowOK n q.im

def planes (n : Nat) (q : PackedBeam) := [row n q.re q.wt.toNat, row n q.im 0]

theorem safe {n cut : Nat} {q : PackedBeam} (he : eligible n cut q = true) :
    Space (n+3) (planes n q) := by
  simp only [eligible,Bool.and_eq_true,Nat.ble_eq] at he
  intro x hx
  simp only [planes,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact row_valid he.1.1.2 he.1.2
  · exact row_valid (by decide) he.2

def payment (n : Nat) (y : Data) (b : Nat) (xs : List Vec) : Int :=
  2^327*(xs.map (square (n+3) (plus n y b) (minus n y))).sum + xs.length*2^433

theorem payment_add (n : Nat) (y : Data) (b : Nat) (xs ys : List Vec) :
    payment n y b (xs++ys) = payment n y b xs + payment n y b ys := by
  simp only [payment,List.map_append,List.sum_append,List.length_append,Int.natCast_add]
  ring

theorem one {n cut b : Nat} {q : PackedBeam} {y : Data} {h u v : Vec}
    (hp : 0 < n) (hn : n ≤ 166) (he : eligible n cut q = true)
    (hg : guard n cut y h u v b = true) :
    (estimate n y h u v b q : Int) ≤ payment n y b (planes n q) := by
  simp only [eligible,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at he
  obtain ⟨⟨⟨⟨⟨hc,hj⟩,hk⟩,hw⟩,hr⟩,hi⟩ := he
  simp only [guard,Bool.and_eq_true] at hg
  obtain ⟨⟨hh,hy⟩,hv⟩ := hg
  have ht := check_at hh hj
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at ht
  have hh := ht.resolve_left (Nat.not_lt_of_ge hc)
  have hz := check_at hv hk
  simp only [Bool.and_eq_true,Nat.ble_eq] at hz
  have hs : sign q.key.2 (v (index q.key.2)) ≤ 2^262 := by
    unfold sign
    split
    · exact hz.2
    · exact Nat.sub_le _ _
  have re := component_bound (U:=b) hp hn hr hy hh hz.1 hw hw rfl
  have im := component_bound (U:=0) (v:=0) hp hn hi hy hh hs hw (by decide) (by simp)
  unfold estimate pairCost
  rw [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,Int.natCast_add]
  refine le_trans (add_le_add re im) (le_of_eq ?_)
  simp only [payment,planes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil]
  push_cast
  ring

def pairs : List PackedBeam → List PackedBeam
  | [] => []
  | [x] => [x]
  | x::_::xs => x :: pairs xs

def used (both : Bool) (qs : List PackedBeam) := bif both then pairs qs else qs
def factor (both : Bool) : Nat := bif both then 2 else 1

theorem charge_sum (both : Bool) (f : PackedBeam → Nat) (qs : List PackedBeam) :
    bound both f qs = factor both * ((used both qs).map f).sum := by
  cases both with
  | false =>
    change bound false f qs = 1 * (qs.map f).sum
    rw [one_mul]
    induction qs with
    | nil => rfl
    | cons q qs ih => rw [bound_single,ih,List.map_cons,List.sum_cons]
  | true =>
    change bound true f qs = 2 * ((pairs qs).map f).sum
    induction qs using List.twoStepInduction with
    | nil => rfl
    | singleton x =>
      change f x+0+(f x+0) = 2*(f x+0)
      omega
    | cons_cons x z xs ih =>
      rw [bound_pair,ih,pairs,List.map_cons,List.sum_cons]
      omega

def keep (cut : Nat) (qs : List PackedBeam) := qs.filter fun q => Nat.blt q.key.1 cut
def skipped (cut : Nat) (qs : List PackedBeam) := qs.filter fun q => !(Nat.blt q.key.1 cut)

theorem split (cut : Nat) (qs : List PackedBeam) (f : PackedBeam → Nat) :
    (qs.map f).sum = ((keep cut qs).map f).sum + ((skipped cut qs).map f).sum := by
  unfold keep skipped
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : Nat.blt q.key.1 cut <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ite_false,ite_true,List.map_cons,List.sum_cons,ih] <;> omega

def RowsOK (n cut : Nat) (qs : List PackedBeam) := (skipped cut qs).all (eligible n cut)
def rows (n cut : Nat) (qs : List PackedBeam) := (skipped cut qs).flatMap (planes n)

theorem space {n cut : Nat} {qs : List PackedBeam} (hr : RowsOK n cut qs = true) :
    Space (n+3) (rows n cut qs) := by
  intro x hx
  obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hx
  exact safe (List.all_eq_true.mp hr q hq) x hx

theorem omitted_bound {n cut b : Nat} {qs : List PackedBeam} {y : Data} {h u v : Vec}
    (hp : 0 < n) (hn : n ≤ 166) (hr : RowsOK n cut qs = true)
    (hg : guard n cut y h u v b = true) :
    ((((skipped cut qs).map (estimate n y h u v b)).sum : Nat) : Int) ≤
      payment n y b (rows n cut qs) := by
  unfold RowsOK at hr
  unfold rows
  generalize skipped cut qs = t at *
  induction t with
  | nil => simp [payment]
  | cons q t ih =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    rw [List.map_cons,List.sum_cons,Int.natCast_add,List.flatMap_cons,payment_add]
    exact add_le_add (one hp hn hr.1 hg) (ih hr.2)

#print axioms omitted_bound
end TrackMidpoint.Energy
