module
public import TrackReference.WindowData
import all TrackReference.WindowData
@[expose] public section


/-!
The two sums in Limit.base depend only on the row degree. We first
charge each source node once. Selecting the terms below a degree
cutoff then uses only additions. A rejected term has weight zero,
but multiplying that zero interval by the prior still adds two
units of error.
-/

namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Moment
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def positive (v : ℕ × ℕ) : Q := ⟨v.1,v.2⟩
theorem as_positive (v : ℕ × ℕ) : asBox (positive v) = interval v := rfl

def Node.weight (x : Node) := (x.scale.mul x.scale false).mul x.factor false
theorem weight_eq (x : Node) : asBox x.weight = Prior.weight x.val := by
  rw [Node.weight,as_mul,as_mul,scale_eq,factor_eq]
  rfl

structure Amount where
  v : Q
  z : Q

def Amount.nil : Amount := ⟨⟨0,0⟩,⟨0,0⟩⟩
def Amount.rejected : Amount := ⟨⟨0,0⟩,⟨0,2⟩⟩
def Amount.add (a b : Amount) : Amount := ⟨uadd a.v b.v,uadd a.z b.z⟩

structure Charge where
  degree : ℕ
  part : Amount

def Charge.select (a : Charge) (e : ℕ) : Amount :=
  if a.degree ≤ e then a.part else Amount.rejected

def charge (x y : Node) (u : ℕ × ℕ) : Charge :=
  let v := x.weight.mul y.weight false
  ⟨x.degree,⟨v,v.mul (positive u) false⟩⟩

noncomputable def piece (k : ℕ) := charge (n k) (m 0) (p false k 0)
noncomputable def charges := (List.range 166).map piece

def accumulate (e : ℕ) (u : Amount) (t : Charge) := u.add (t.select e)
def sums (L : List Charge) (e : ℕ) := L.foldl (accumulate e) Amount.nil

noncomputable def ledgers :=
  (List.range 166).map (fun i => sums charges (n i).degree)

def scalar (r : ℕ) (a : Amount) :=
  let v := asBox a.v
  let z := asBox a.z
  if 1 ≤ v.lo then ((Box.rat r Limit.span + z).quot v).hi else D

noncomputable def faces (r : ℕ) := ledgers.map (scalar r)
def safe (V : List ℤ) := V.all (fun v => decide (0 ≤ v))

theorem zero_times (y : Box) : (⟨0,2⟩ : Box) = (0:Box)*y := by
  change (⟨0,2⟩ : Box) = ⟨0*y.mid/D,(mag 0*y.err + 0*y.size)/D + 2⟩
  simp [mag]

theorem piece_eq (i k : ℕ) (hk : k < 166) :
    asBox ((piece k).select (n i).degree).v = Limit.tax right i k left ∧
    asBox ((piece k).select (n i).degree).z =
      Limit.tax right i k left * Prior.readAt ThreeSat.Window.Seed.initial false k 0 := by
  simp only [piece,charge,Charge.select,Limit.tax,readN,readM,
    prior_eq false k 0 hk (by decide),Node.val]
  by_cases he : (n k).degree ≤ (n i).degree
  · erw [if_pos he,if_pos he]
    rw [as_mul,as_mul,as_mul,weight_eq,weight_eq]
    exact ⟨rfl,rfl⟩
  · erw [if_neg he,if_neg he]
    refine ⟨rfl,?_⟩
    exact zero_times _

theorem accumulate_eq (a : Amount) (i k : ℕ) (hk : k < 166) :
    asBox (accumulate (n i).degree a (piece k)).v =
      asBox a.v + Limit.tax right i k left ∧
    asBox (accumulate (n i).degree a (piece k)).z = asBox a.z +
      Limit.tax right i k left * Prior.readAt ThreeSat.Window.Seed.initial false k 0 := by
  simp only [accumulate,Amount.add,as_uadd,(piece_eq i k hk).1,(piece_eq i k hk).2]
  simp

theorem fold_eq (a : Amount) (i : ℕ) (L : List ℕ)
    (hl : ∀ k ∈ L, k < 166) :
    asBox ((L.map piece).foldl (accumulate (n i).degree) a).v =
      L.foldl (fun x k => x+Limit.tax right i k left) (asBox a.v) ∧
    asBox ((L.map piece).foldl (accumulate (n i).degree) a).z =
      L.foldl (fun x k => x+Limit.tax right i k left *
        Prior.readAt ThreeSat.Window.Seed.initial false k 0) (asBox a.z) := by
  induction L generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons k L ih =>
    have hk := hl k (List.mem_cons_self ..)
    have h := ih (accumulate (n i).degree a (piece k))
      (fun q hq => hl q (List.mem_cons_of_mem k hq))
    rw [(accumulate_eq a i k hk).1,(accumulate_eq a i k hk).2] at h
    exact h

theorem sums_eq (i : ℕ) :
    asBox (sums charges (n i).degree).v =
      collect left.size (fun k => Limit.tax right i k left) ∧
    asBox (sums charges (n i).degree).z =
      collect left.size (fun k => Limit.tax right i k left *
        Prior.readAt ThreeSat.Window.Seed.initial false k 0) := by
  have hh := fold_eq Amount.nil i (List.range 166) (fun _ hk => List.mem_range.mp hk)
  simp only [collect,← Array.foldl_toList,Array.toList_range]
  exact hh

theorem kth_range {α : Type} [Inhabited α] (f : ℕ → α) (l i : ℕ) (hi : i < l) :
    kth ((List.range l).map f) i = f i := by
  have h : i < (List.range l).length := by rwa [List.length_range]
  rw [kth,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
  rfl

theorem face_eq {h : ℤ} {r : ℕ} (hr : (r:ℤ) = Limit.loss h)
    (V : List ℤ) (hv : V = faces r) (hs : safe V = true) (i : ℕ) (hi : i < 166) :
    ((kth V i).toNat : ℤ) = Limit.base ThreeSat.Window.Seed.initial left right h i := by
  have hl : V.length = 166 := by simp [hv,faces,ledgers]
  have hi' : i < V.length := by rwa [hl]
  have hh : 0 ≤ kth V i := by
    rw [kth,List.getElem?_eq_getElem hi',Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp hs _ (List.getElem_mem hi'))
  rw [Int.toNat_of_nonneg hh,hv,faces,ledgers,List.map_map,kth_range _ _ _ hi,
    Function.comp_apply,scalar,hr,(sums_eq i).1,(sums_eq i).2]
  rfl

end TrackReference.Windows
