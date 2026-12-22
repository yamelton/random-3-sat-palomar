module
public import TrackMidpoint.Project
import all TrackMidpoint.Project
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import Mathlib.Data.List.Forall2
@[expose] public section


/-! The exact proposed matrix in radix 2^128. Digits are biased by 2^47.
The imaginary entries of reflected rows are complemented before packing.
The extra digit bound is checked on every original word. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Weights ThreeSat.Radar TrackBatch
set_option maxRecDepth 8192

structure PackedBeam where
  key : Key
  wt : Int
  re : Radix.Data
  im : Radix.Data

namespace Vector

def digit (neg : Bool) (x : Nat) := bif neg then Nat.sub 281474976710656 x else x

noncomputable def bounded : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => Nat.ble x 281474976710656 && ih)

noncomputable def word (neg : Bool) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (digit neg x) (Nat.shiftLeft ih 128))

noncomputable def sum (neg : Bool) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (digit neg x) ih)

noncomputable def lane (neg : Bool) (xs : List Nat) : Radix.Data :=
  ⟨word neg xs, sum neg xs⟩

noncomputable def checked (r : Row) := bounded r.re && bounded r.im
noncomputable def compressed (neg : Bool) (r : Row) : PackedBeam :=
  ⟨if neg then reflect r.key else r.key,r.wt,lane false r.re,lane neg r.im⟩

noncomputable def compact (both : Bool) (rs : List Row) : List PackedBeam :=
  rs.flatMap fun r =>
    if both then [compressed false r, compressed true r] else [compressed false r]

theorem bounded_get {xs : List Nat} (h : bounded xs = true) (i : Nat)
    (hi : i < xs.length) : xs[i] ≤ 281474976710656 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change (Nat.ble x 281474976710656 && bounded xs) = true at h
    rw [Bool.and_eq_true,Nat.ble_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem lane_packed (neg : Bool) (xs : List Nat) :
    lane neg xs = Radix.packed false 128 xs.length (fun i => digit neg (xs.getD i 0)) := by
  induction xs with
  | nil => simp [Radix.packed,Radix.forward]; rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm,Radix.packed_add,Radix.packed_one]
    have he : (fun i => digit neg ((x::xs).getD (1+i) 0)) =
        (fun i => digit neg (xs.getD i 0)) := by
      funext i
      simp [List.getD_eq_getElem?_getD,Nat.add_comm]
    rw [he,← ih]
    simp only [Radix.join,cond_false,show Nat.mul 128 1 = 128 by rfl,
      List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some]
    rfl

def vector (neg : Bool) (xs : List Nat) :=
  if neg then (signed xs).map (- ·) else signed xs

theorem lane_rep (neg : Bool) {xs : List Nat} {n : Nat}
    (hn : xs.length = n) (hb : bounded xs = true) :
    Radix.Represents false 128 n (2^47) (2^48) (lane neg xs) (Linear.val (vector neg xs)) := by
  subst n
  refine ⟨_,lane_packed neg xs,?_⟩
  intro i hi
  have hc := bounded_get hb i hi
  have he : Linear.val (signed xs) i = (xs[i]:Int)-S := by
    rw [Linear.val,signed,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
      List.getElem?_map,List.getElem?_eq_getElem hi]
    rfl
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have hs : S = 140737488355328 := by decide
  cases neg with
  | false =>
    change xs[i] ≤ 281474976710656 ∧ (xs[i]:Int) = Linear.val (signed xs) i + 140737488355328
    rw [he,hs]
    exact ⟨hc,by omega⟩
  | true =>
    have hneg : Linear.val ((signed xs).map (- ·)) i = -Linear.val (signed xs) i := by
      exact Linear.get_map (signed xs) (- ·) i 0 0 (by decide)
    change 281474976710656-xs[i] ≤ 281474976710656 ∧
      ((281474976710656-xs[i] : Nat):Int) = Linear.val ((signed xs).map (- ·)) i + 140737488355328
    rw [hneg,he,hs]
    omega

end Vector

structure Agreement (n : Nat) (p : Beam) (q : PackedBeam) : Prop where
  key : p.key = q.key
  wt : p.wt = q.wt
  re : Radix.Represents false 128 n (2^47) (2^48) q.re (Linear.val p.re)
  im : Radix.Represents false 128 n (2^47) (2^48) q.im (Linear.val p.im)

structure Representation (n : Nat) (A : Chart) (xs : List PackedBeam) : Prop where
  rows : List.Forall₂ (Agreement n) A.toList xs

theorem Representation.size {n : Nat} {A : Chart} {xs : List PackedBeam}
    (h : Representation n A xs) : A.size = xs.length := by simpa using h.rows.length_eq

theorem Representation.get {n : Nat} {A : Chart} {xs : List PackedBeam}
    (h : Representation n A xs) (i : Nat) (hi : i < xs.length) :
    Agreement n (beam A i) xs[i] := by
  have ha : i < A.size := h.size ▸ hi
  rw [beam,Array.getD,dif_pos ha]
  exact h.rows.get (by simpa using ha) hi

namespace Vector

theorem agrees {r : Row} {n : Nat} (hv : Row.valid n r = true) (hc : checked r = true) :
    Agreement n r.decode (compressed false r) ∧ Agreement n (mirror r.decode) (compressed true r) := by
  rw [checked,Bool.and_eq_true] at hc
  obtain ⟨hr,hi⟩ := lengths hv
  exact ⟨⟨rfl,rfl,lane_rep false hr hc.1,lane_rep false hi hc.2⟩,
    ⟨rfl,rfl,lane_rep false hr hc.1,lane_rep true hi hc.2⟩⟩

theorem all_agree (both : Bool) {rs : List Row} {n : Nat}
    (hv : rs.all (Row.valid n) = true) (hc : rs.all checked = true) :
    List.Forall₂ (Agreement n) (beams both rs) (compact both rs) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv hc
    obtain ⟨ha,hb⟩ := agrees hv.1 hc.1
    have ht := ih hv.2 hc.2
    cases both with
    | false => exact .cons ha ht
    | true => exact .cons ha (.cons hb ht)

def Checked (both : Bool) (rs : List Row) (zs : List PackedBeam) :=
  rs.all checked = true ∧ compact both rs = zs

theorem verify (both : Bool) (rs : List Row) (zs : List PackedBeam)
    (hb : rs.all checked = true) (he : compact both rs = zs) : Checked both rs zs := ⟨hb,he⟩

theorem none (both : Bool) : Checked both [] [] := ⟨rfl,rfl⟩

theorem combine (both : Bool) (rs : List Row) (zs : List PackedBeam)
    (rr : List (List Row)) (zz : List (List PackedBeam))
    (h : Checked both rs zs) (tail : Checked both rr.flatten zz.flatten) :
    Checked both (rs::rr).flatten (zs::zz).flatten := by
  rw [Checked,List.flatten_cons,List.flatten_cons,List.all_append,h.1,tail.1]
  constructor
  · rfl
  · rw [← h.2,← tail.2,compact,List.flatMap_append]
    rfl

theorem finished {n : Nat} {A : Chart} {both : Bool} {rs : List Row} {zs : List PackedBeam}
    (h : A = chart both rs) (hv : rs.all (Row.valid n) = true) (hc : Checked both rs zs) :
    Representation n A zs := by
  constructor
  rw [h,chart,List.toList_toArray,← hc.2]
  exact all_agree both hv hc.1

end Vector
end TrackMidpoint
