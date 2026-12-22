module
public import TrackPower.Window
import all TrackPower.Window
public import TrackPower.Coarse
import all TrackPower.Coarse
public import TrackPower.VerifiedTable
import all TrackPower.VerifiedTable
@[expose] public section


/-!
Shared lookups for the window checks. A row of prior intervals is
stored as two words of 264-bit digits. The test in each row proves
the endpoint order, row length and that every digit fits.
-/

namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Moment
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

structure Node where
  degree : ℕ
  coeff : ℕ
  angle : ℕ
  deriving Inhabited

def Node.val (r : Node) : Mark := ⟨r.degree,r.coeff,r.angle⟩
def Node.scale (r : Node) : Q := frac r.coeff (2^90)
def Node.factor (r : Node) : Q := frac r.angle (2^90)
theorem scale_eq (r : Node) : asBox r.scale = r.val.scale := by
  simp [Node.scale,Node.val,as_frac,Mark.scale,prec]
theorem factor_eq (r : Node) : asBox r.factor = r.val.factor := by
  simp [Node.factor,Node.val,as_frac,Mark.factor,prec]

def kth {α} [Inhabited α] (L : List α) (i : ℕ) := L[i]?.getD default

theorem node_at (N : Nodes) (L : List Node) (i : ℕ) (h : N.toList = L.map Node.val) :
    Packet.read N i = (kth L i).val := by
  have he : N = (L.map Node.val).toArray := by rw [← h,Array.toArray_toList]
  simp only [Packet.read,he,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
    List.getElem?_map,kth]
  cases L[i]? <;> rfl

structure Sheet where
  mid : ℕ
  err : ℕ
  ok : Bool
  deriving Inhabited

def mid (e : Ends) := Nat.div (Nat.add e.l e.h) 2
def err (e : Ends) := Nat.succ (Nat.div (Nat.sub e.h e.l) 2)

def test (e : Ends) :=
  Nat.ble e.l e.h && Dense.fits 264 (mid e) && Dense.fits 264 (err e)
def encode (L : List Ends) : Sheet :=
  ⟨Dense.word 264 (L.map mid),Dense.word 264 (L.map err),
    Nat.beq L.length 91 && L.all test⟩
def unpack (u : Sheet) (j : ℕ) :=
  (Dense.digit 264 u.mid j,Dense.digit 264 u.err j)

def interval (p : ℕ × ℕ) : Box := ⟨p.1,p.2⟩

theorem unpack_eq (L : List Ends) (j : ℕ)
    (hj : j < 91) (hu : (encode L).ok = true) :
    Radar.get (materialize L) j = interval (unpack (encode L) j) := by
  simp only [encode,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,test,Nat.ble_eq] at hu
  have hm : (L.map mid).all (Dense.fits 264) = true := by
    rw [List.all_map]
    exact List.all_eq_true.mpr (fun x hx => (hu.2 x hx).1.2)
  have he : (L.map err).all (Dense.fits 264) = true := by
    rw [List.all_map]
    exact List.all_eq_true.mpr (fun x hx => (hu.2 x hx).2)
  have hl : j < L.length := by rwa [hu.1]
  have ho : L[j].l ≤ L[j].h := (hu.2 _ (List.getElem_mem hl)).1.1
  rw [materialize_eq _ _ hl]
  simp only [interval,unpack,encode,Dense.unpack hm j (by rwa [List.length_map]),
    Dense.unpack he j (by rwa [List.length_map]),List.getElem_map]
  simp [mid,err,Ends.val,Box.tie,Int.natCast_sub ho]
  change _ = (((L[j].l + L[j].h)/2 : ℕ) : ℤ) ∧ _ = (((L[j].h-L[j].l)/2 : ℕ):ℤ)
  simp [Int.natCast_sub ho]

theorem diagonal_eq (P : List Ends) (T : List (List Ends)) (U : List Sheet)
    (hi : i < 166) (hj : j < 91) (he : T.map encode = U)
    (hl : U.length = 166) (hu : U.all Sheet.ok = true) :
    Prior.readAt (restore P T) false i j = interval (unpack (kth U i) j) := by
  subst U
  rw [List.length_map] at hl
  have hi' : i < T.length := by rwa [hl]
  have hu' := List.all_eq_true.mp hu (encode T[i])
    (List.mem_map_of_mem (List.getElem_mem hi'))
  simp only [Prior.readAt,restore,Bool.false_eq_true,↓reduceIte,kth,
    List.getElem?_map,List.getElem?_eq_getElem hi',Option.map_some,Option.getD_some]
  have hb : Radar.get (T.map materialize).toArray i = materialize T[i] := by
    simp [Radar.get,Array.getD_eq_getD_getElem?,hi']
  rw [hb]
  exact unpack_eq _ _ hj hu'

end TrackReference.Windows
