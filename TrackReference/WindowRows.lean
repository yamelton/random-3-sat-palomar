module
public import TrackReference.WindowCodec
import all TrackReference.WindowCodec
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import TrackMidpoint.Header
import all TrackMidpoint.Header
@[expose] public section


/-!
Pack the three outputs of a window row in their original order.
A checked row carries the exact sum of its squared error charges.
Column packing reverses only the shifted digit stream, as required
by the backward radix representation used in the matrix product.
-/

namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Window TrackBatch
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

structure Stamp where
  v : ℕ
  d : ℕ
  u : ℕ
  fee : ℕ
  ok : Bool
  deriving Inhabited

def Stamp.empty : Stamp := ⟨0,0,0,0,true⟩
def Stamp.next (x y : Stamp) : Stamp :=
  ⟨Dense.push 48 x.v y.v,Dense.push 48 x.d y.d,Dense.push 56 x.u y.u,
   Nat.add x.fee y.fee,x.ok && Dense.fits 48 x.v && Dense.fits 48 x.d &&
    Nat.ble x.u (2^55) && y.ok⟩

def rowCode (f : ℕ → Stamp) : ℕ → ℕ → Stamp :=
  Nat.rec (fun _ => Stamp.empty) (fun _ ih j => Stamp.next (f j) (ih (Nat.succ j)))

def Stamp.atV (s : Stamp) (j : ℕ) := Dense.digit 48 s.v j
def Stamp.atD (s : Stamp) (j : ℕ) := Dense.digit 48 s.d j
def Stamp.atU (s : Stamp) (j : ℕ) := Dense.digit 56 s.u j

theorem row_succ (f : ℕ → Stamp) (l i : ℕ) :
    rowCode f (l+1) i = Stamp.next (f i) (rowCode f l (i+1)) := rfl

theorem row_ok (f : ℕ → Stamp) (l i : ℕ) (h : (rowCode f l i).ok = true)
    (j : ℕ) (hj : j < l) :
    (f (i+j)).ok = true ∧ (f (i+j)).u ≤ 2^55 ∧
    (rowCode f l i).atV j = (f (i+j)).v ∧
    (rowCode f l i).atD j = (f (i+j)).d ∧
    (rowCode f l i).atU j = (f (i+j)).u := by
  induction l generalizing i j with
  | zero => omega
  | succ l ih =>
    rw [row_succ] at h ⊢
    simp only [Stamp.next,Bool.and_eq_true,Dense.fits_iff,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hp,hv⟩,hd⟩,hu⟩,ht⟩ := h
    have hu' := hu.trans_lt (by decide : 2^55 < 2^56)
    cases j with
    | zero =>
      simp only [Nat.add_zero,Stamp.atV,Stamp.atD,Stamp.atU,Stamp.next,Dense.first hv,
        Dense.first hd,Dense.first hu']
      simp [hp]
      exact hu
    | succ j =>
      simp only [Stamp.atV,Stamp.atD,Stamp.atU,Stamp.next,Dense.rest hv,Dense.rest hd,
        Dense.rest hu',show i+j.succ = i+1+j by omega]
      exact ih _ ht j (by omega)

theorem row_fee (f : ℕ → Stamp) (l i : ℕ) :
    ((rowCode f l i).fee : ℤ) =
      ((List.range l).map (fun j => ((f (i+j)).fee:ℤ))).sum := by
  induction l generalizing i with
  | zero => simp [rowCode,Stamp.empty]
  | succ l ih =>
    rw [row_succ,Stamp.next]
    change (((f i).fee + (rowCode f l (i+1)).fee : ℕ) : ℤ) = _
    rw [Int.natCast_add,ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Nat.add_zero,show ∀ x : ℕ, i+1+x = i+x.succ by omega]

def vMat (L : List Stamp) : Mat := fun i j => (kth L i).atV j
def dMat (L : List Stamp) : Mat := fun i j => (kth L i).atD j
def uMat (L : List Stamp) : Mat := fun i j => (kth L i).atU j
def paid (L : List Stamp) := (L.map Stamp.fee).sum

theorem pay_eq (L : List Stamp) (l : ℕ) (f : ℕ → ℤ)
    (hl : L.length = l) (hf : ∀ i < l, ((kth L i).fee : ℤ) = f i) :
    (paid L : ℤ) = Radar.total l f := by
  have he : L.map (fun x => (x.fee : ℤ)) = (List.range l).map f := by
    refine List.ext_getElem (by simp [hl]) ?_
    intro i hi _
    have hi' : i < l := by simpa [hl] using hi
    have hi'' : i < L.length := by rwa [hl]
    simp only [List.getElem_map,List.getElem_range,← hf i hi',kth,List.getElem?_eq_getElem hi'',
      Option.getD_some]
  rw [TrackMidpoint.total_list,← he,paid]
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    congr 1
    simp [Function.comp_def]

def appendDigit (s : Radix.Data) (x : ℕ) : Radix.Data :=
  ⟨Nat.add (Nat.shiftLeft s.word 128) x,Nat.add s.total x⟩

def packBack (L : List Stamp) (j : ℕ) :=
  L.foldl (fun s r => appendDigit s (r.atU j)) ⟨0,0⟩

theorem packBack_eq (L : List Stamp) (j : ℕ) :
    packBack L j = Radix.packed true 128 L.length (fun i => uMat L i j) := by
  induction L using List.reverseRecOn with
  | nil => simp [packBack,Radix.packed,Radix.backward]
  | append_singleton L x ih =>
    have h : Radix.packed true 128 L.length (fun i => uMat (L++[x]) i j) =
        Radix.packed true 128 L.length (fun i => uMat L i j) :=
      Radix.packed_ext _ _ _ (by
        intro i hi
        rw [uMat,kth,List.getElem?_append_left hi]
        rfl)
    rw [List.length_append,List.length_singleton,Radix.packed_add,Radix.packed_one,h,← ih]
    have hlast : uMat (L++[x]) (L.length+0) j = x.atU j := by
      simp [uMat,kth,List.getElem?_append_right]
    rw [hlast,packBack,List.foldl_append,List.foldl_cons]
    rfl

def bundleList (L : List Stamp) := (List.range 91).map (packBack L)
def lookupColumn (C : List Radix.Data) : Columns := fun j => C[j]?.getD ⟨0,0⟩

theorem bundle_eq (L : List Stamp) (C : List Radix.Data) (F : Phase.Table)
    (hl : L.length = 166) (hc : C = bundleList L)
    (ho : ∀ i < 166, ∀ j < 91, uMat L i j ≤ 2^55 ∧
      (uMat L i j : ℤ) = Roll.first F i j + 2^54) :
    BundleOK F (lookupColumn C) := by
  intro j hj
  refine ⟨(fun i => uMat L i j),?_,fun i hi => ho i hi j hj⟩
  have hj' : j < (List.range 91).length := by rwa [List.length_range]
  rw [lookupColumn,hc,bundleList,List.getElem?_map,List.getElem?_eq_getElem hj',
    List.getElem_range,Option.map_some,Option.getD_some,packBack_eq,hl]

end TrackReference.Windows
