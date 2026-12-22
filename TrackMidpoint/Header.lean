module
public import TrackMidpoint.Rows
import all TrackMidpoint.Rows
public import SatOmit
import all SatOmit
@[expose] public section


/-! The midpoint tests use only the key and integer weight of each row. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Weights ThreeSat.Radar ThreeSat.Midpoint

structure Item where
  key : Key
  wt : Int

def item (p : Beam) : Item := ⟨p.key,p.wt⟩
def items (A : Chart) := A.toList.map item

theorem list_beams (A : Chart) : (List.range A.size).map (beam A) = A.toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map,List.getElem_range,Array.getElem_toList]
  have h : i < A.size := by simpa using hi
  rw [beam,Array.getD,dif_pos h]
  rfl

theorem list_items (A : Chart) :
    (List.range A.size).map (fun i => item (beam A i)) = items A := by
  rw [items,← list_beams,List.map_map]
  rfl

theorem size_items (A : Chart) : (items A).length = A.size := by simp [items]

theorem keys (A : Chart) : (List.range A.size).map (pick A) = (items A).map Item.key := by
  rw [← list_items,List.map_map]
  rfl

theorem distinct_of_items {A : Chart} {xs : List Item} (h : items A = xs)
    (hu : (xs.map Item.key).Nodup) : distinct A := by
  unfold distinct
  rw [keys,h]
  exact hu

def positive (e : Item) := decide (0 ≤ e.key.2)

theorem order_of_items {A : Chart} {xs : List Item} (h : items A = xs)
    (hp : xs.all positive = true) : arranged true A = true := by
  rw [← h, ← list_items,List.all_map] at hp
  exact hp

private def pickAt (xs : List Beam) (i : Nat) := (xs[i]?.getD default).key

private theorem mate_step (i : Nat) : mate (i+2) = mate i + 2 := by
  unfold mate
  split <;> split <;> omega

private theorem pair_order (rs : List Row) (i : Nat) (hi : i < (beams true rs).length) :
    pickAt (beams true rs) (mate i) = reflect (pickAt (beams true rs) i) := by
  induction rs generalizing i with
  | nil => simp [beams] at hi
  | cons r rs ih =>
    have he : beams true (r::rs) = r.decode :: mirror r.decode :: beams true rs := by
      simp [beams,pair]
    rw [he] at hi ⊢
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero =>
        change r.decode.key = reflect (reflect r.decode.key)
        exact Prod.ext rfl (by simp only [reflect]; omega)
      | succ i =>
        rw [mate_step]
        exact ih i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))

theorem order_pairs (rs : List Row) : arranged false (chart true rs) = true := by
  simp only [arranged,Packet.rangeAll,List.all_eq_true,List.mem_range,Bool.false_eq_true,
    if_false,decide_eq_true_eq]
  intro i hi
  simp only [pick,chart,beam,Array.getD_eq_getD_getElem?,List.getElem?_toArray]
  exact pair_order rs i (by simpa [chart] using hi)

theorem total_list (n : Nat) (f : Nat → Int) :
    total n f = ((List.range n).map f).sum := by
  rw [total,← Array.foldl_toList,Array.toList_range]
  suffices ∀ (l : List Nat) (x : Int),
      l.foldl (fun (t : Int) i => t+f i) x = x + (l.map f).sum by
    simpa using this (List.range n) 0
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro x
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Int.add_assoc]

def square (e : Item) : Int := e.wt^2

theorem square_sum (A : Chart) :
    total A.size (fun i => (beam A i).wt^2) = ((items A).map square).sum := by
  rw [total_list,← list_items,List.map_map]
  rfl

def paid (a : Bool) (x : Item) :=
  decide ((weight a x.key).hi*W^2 ≤ x.wt^2 * Enclosure.D)

theorem upper_of_items {A : Chart} {a : Bool} {xs : List Item}
    (h : items A = xs) (hp : xs.all (paid a) = true) : upper a A = true := by
  rw [← h,← list_items,List.all_map] at hp
  exact hp

theorem subtotal_items (A : Chart) (a : Bool) (n : Nat) (hn : n ≤ A.size) :
    subtotal a A n = (((items A).map (fun e => lower a e.key)).take n).sum := by
  rw [subtotal,total_list,← list_items,List.map_map,← List.map_take,List.take_range,
    Nat.min_eq_left hn]
  rfl

end TrackMidpoint
