module
public import TrackBatch.ColumnProof
import all TrackBatch.ColumnProof
public import Mathlib.Data.List.Forall2
@[expose] public section


/-! Address rows by increasing frequency within one mode. -/
namespace TrackBatch.Columns
open ThreeSat ThreeSat.Weights

def indexed (j start len : Nat) :=
  (List.range' start len).map fun (i : Nat) => (j,(i:Int)-180)

def Line (a : Bool) (j start len : Nat) (r : List Row) :=
  List.Forall₂ (Stored a) (indexed j start len) r

theorem emptyLine (a : Bool) (j start : Nat) : Line a j start 0 [] := by
  simp [Line,indexed]

theorem consLine (a : Bool) (j start len : Nat) (r : Row) (t : List Row)
    (h : Stored a (j,(start:Int)-180) r) (ht : Line a j (start+1) len t) :
    Line a j start (len+1) (r::t) := by
  rw [Line,indexed,List.range'_succ,List.map_cons]
  exact List.Forall₂.cons h ht

theorem append_matching {α β : Type} {R : α → β → Prop}
    {A B : List α} {U V : List β} (h : List.Forall₂ R A U) (k : List.Forall₂ R B V) :
    List.Forall₂ R (A ++ B) (U ++ V) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem appendLine {a : Bool} {j start m n : Nat} {r s : List Row}
    (h : Line a j start m r) (k : Line a j (start+m) n s) :
    Line a j start (m+n) (r ++ s) := by
  rw [Line,indexed,← List.range'_append_1,List.map_append]
  exact append_matching h k

def group {α : Type} (j : Nat) (x : List α) : List (List α) :=
  if j < 8 then x.map (fun p => [p]) else [x]

def Chunks (a : Bool) (start n : Nat) (x : List (List Row)) :=
  List.Forall₂ (List.Forall₂ (Stored a))
    ((List.range' start n).flatMap (fun j => group j (indexed j 0 360))) x

theorem consChunks {a : Bool} {j n : Nat} {r : List Row} {t : List (List Row)}
    (h : Line a j 0 360 r) (k : Chunks a (j+1) n t) :
    Chunks a j (n+1) (group j r ++ t) := by
  rw [Chunks,List.range'_succ,List.flatMap_cons]
  refine append_matching ?_ k
  have hh : List.Forall₂ (Stored a) (indexed j 0 360) r := h
  unfold group
  split
  · clear h
    generalize indexed j 0 360 = xs at hh ⊢
    induction hh with
    | nil => exact .nil
    | cons h _ ih => exact .cons (.cons h .nil) ih
  · exact .cons hh .nil

theorem emptyChunks (a : Bool) (j : Nat) : Chunks a j 0 [] := by
  simp [Chunks]

def Indexed (a : Bool) (x : List (List Row)) :=
  List.Forall₂ (List.Forall₂ (Stored a)) ((List.range Discount.G).map Discount.block) x

end TrackBatch.Columns

namespace TrackBatch.Columns
open ThreeSat ThreeSat.Discount

def groupIds (j : Nat) :=
  if j < 8 then List.range' (360*j) 360 else [2880 + (j-8)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ids : List.range G = (List.range' 0 21).flatMap groupIds := by decide +kernel

theorem groupIds_eq (j : Nat) :
    (groupIds j).map block = group j (indexed j 0 360) := by
  simp only [groupIds, group, indexed, List.range'_eq_map_range]
  split
  · rw [List.map_map,List.map_map,List.map_map]
    refine List.map_congr_left ?_
    intro i hi
    have := List.mem_range.mp hi
    simp only [Function.comp_apply,block,coord,mode,index,
      if_pos (show 360*j+i < 2880 by omega),Nat.zero_add]
    rw [show (360*j+i)/360 = j by omega, show (360*j+i)%360 = i by omega]
  · have hl : ¬2880+(j-8) < 2880 := by omega
    simp only [List.map_cons,List.map_nil,block,if_neg hl,mode,
      show 2880+(j-8)-2880+8 = j by omega,Nat.zero_add, List.map_map,Function.comp_def]

theorem indexed_of_chunks {a : Bool} {x : List (List Row)} (h : Chunks a 0 21 x) :
    Indexed a x := by
  rw [Indexed, ids, List.map_flatMap]
  simp only [groupIds_eq]
  exact h

end TrackBatch.Columns
