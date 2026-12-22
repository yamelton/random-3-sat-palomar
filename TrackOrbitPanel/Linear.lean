module
public import TrackOrbitPanel.Weights
import all TrackOrbitPanel.Weights
@[expose] public section


/-! A signed sum packed in place. A single pass over the 256 interpolation
nodes contributes to at most two coefficient coordinates and one curvature
coordinate. This section proves an exact linear encoding of all 64 entries. -/
namespace OrbitPanel
open SPA SPA.Global
open Finset
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def linear (f : ℕ → ℤ) := ∑ r ∈ range 64, f r * (Band.radix:ℤ)^r

theorem linear_congr {f g : ℕ → ℤ} (e : ∀ i<64,f i=g i) : linear f=linear g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [e i (mem_range.mp hi)]

theorem linear_add (f g : ℕ → ℤ) : linear (fun i => f i+g i)=linear f+linear g := by
  simp only [linear,add_mul,Finset.sum_add_distrib]

theorem linear_single {r : ℕ} (hr : r<64) (v : ℤ) :
    linear (fun i => if r=i then v else 0) = v*(Band.radix:ℤ)^r := by
  simp only [linear,ite_mul,zero_mul,Finset.sum_ite_eq,mem_range,hr,if_true]

theorem encode_sum (b n : ℕ) (d : ℕ → ℕ) :
    (PackedMap.encode b n d:ℤ)=∑ i ∈ range n, (d i:ℤ)*(b:ℤ)^i := by
  induction n with
  | zero => simp [PackedMap.encode]
  | succ n ih =>
    rw [PackedMap.encode_split,Finset.sum_range_succ,Int.natCast_add,ih]
    simp [PackedMap.encode,mul_comm]

def repeated (n : ℕ) :=
  iter n 0 fun i t => Nat.add t (Nat.shiftLeft Band.offset (Nat.mul 512 i))

theorem repeated_eq (n : ℕ) :
    (repeated n:ℤ)=∑ i ∈ range n, (Band.offset:ℤ)*(Band.radix:ℤ)^i := by
  induction n with
  | zero => simp [repeated,iter_zero]
  | succ n ih =>
    change (↑(repeated n+(Band.offset <<< (512*n)):ℕ):ℤ)=_
    rw [Int.natCast_add,ih,Finset.sum_range_succ,Nat.shiftLeft_eq,pow_mul,Int.natCast_mul]
    rw [Int.natCast_pow]
    rfl

def sameWord (p : ℕ) (x : Z) := Nat.beq (Nat.add x.p (repeated 64)) (Nat.add x.n p)

theorem word_eq {p : ℕ} {x : Z} {f : ℕ → ℤ} (check : sameWord p x=true)
    (e : x.val=linear f) (bounds : ∀ i<64, -(Band.offset:ℤ)≤f i ∧ f i < (Band.offset:ℤ))
    {i : ℕ} (hi : i<64) : (lane 512 p i:ℤ) - Band.offset = f i := by
  let d := fun j => (f j + Band.offset).toNat
  have pos (j : ℕ) (hj : j<64) : (d j:ℤ) = f j + Band.offset :=
    Int.toNat_of_nonneg (by obtain ⟨a,_⟩ := bounds j hj; omega)
  have size (j : ℕ) (hj : j<64) : d j < 2^512 := by
    have := (bounds j hj).2
    have k := pos j hj
    have : (Band.offset:ℤ) + Band.offset = 2^512 := by decide
    omega
  have ep : (p:ℤ) = linear f + (repeated 64:ℤ) := by
    rw [sameWord,Nat.beq_eq] at check
    change x.p+repeated 64=x.n+p at check
    rw [← e,Z.val]
    omega
  have enc : p = PackedMap.encode Band.radix 64 d := by
    apply Int.ofNat_inj.mp
    rw [encode_sum,ep]
    have rep : (repeated 64:ℤ)=linear (fun _ => (Band.offset:ℤ)) := repeated_eq 64
    rw [rep,← linear_add]
    exact linear_congr (fun j hj => (pos j hj).symm)
  rw [enc,lane_digit,show Band.radix=2^512 from rfl,PackedMap.lane_encode (B:=2^512) (by decide) d size i hi,pos i hi]
  omega

def R.plus (x y : R) : R := ⟨x.l.add y.l,x.h.add y.h⟩
def R.atIndex (x : R) (i : ℕ) : R :=
  let k := Nat.mul 512 i
  ⟨x.l.shl k,x.h.shl k⟩

def rawPlus (x y : I) := (⟨x.lo+y.lo,x.hi+y.hi⟩ : I)
def spot (i : ℕ) (v : I) (r : ℕ) := if i=r then v else zero

structure Encodes (x : R) (f : ℕ → I) : Prop where
  l : x.l.val=linear fun i => (f i).lo
  h : x.h.val=linear fun i => (f i).hi

theorem Encodes.congr {x : R} {f g : ℕ → I} (h : Encodes x f) (e : ∀ i<64,f i=g i) :
    Encodes x g := by
  exact ⟨h.l.trans (linear_congr (fun i hi => congrArg I.lo (e i hi))),
    h.h.trans (linear_congr (fun i hi => congrArg I.hi (e i hi)))⟩

theorem encode_zero : Encodes R.zero (fun _ => zero) := by
  constructor <;> simp [R.zero,R.positive,zero,whole,linear]

theorem enc_plus {x y : R} {f g : ℕ → I} (hx : Encodes x f) (hy : Encodes y g) :
    Encodes (x.plus y) (fun i => rawPlus (f i) (g i)) := by
  constructor
  · exact (Z.val_add _ _).trans ((congrArg₂ (·+·) hx.l hy.l).trans (linear_add _ _).symm)
  · exact (Z.val_add _ _).trans ((congrArg₂ (·+·) hx.h hy.h).trans (linear_add _ _).symm)

theorem encode_spot {i : ℕ} (hi : i<64) (x : R) :
    Encodes (x.atIndex i) (spot i x.asI) := by
  have step (v : Z) : (v.shl (Nat.mul 512 i)).val=linear (fun r => if i=r then v.val else 0) := by
    rw [Z.shl_val,linear_single hi,Int.shiftLeft_eq]
    change v.val * 2^(512*i)=_
    rw [pow_mul]
    have e : (Band.radix:ℤ)=2^512 := by decide
    rw [e]
  constructor
  · exact (step x.l).trans (linear_congr (fun r _ => by unfold spot; split <;> rfl))
  · exact (step x.h).trans (linear_congr (fun r _ => by unfold spot; split <;> rfl))

def Band.matches (b : Band) (x : R) := sameWord b.l x.l && sameWord b.h x.h

theorem Encodes.extract {x : R} {f : ℕ → I} {b : Band} (h : Encodes x f)
    (e : b.matches x=true) (bounds : ∀ i<64, TrackGrams.Within (f i) TrackGrams.ab)
    {i : ℕ} (hi : i<64) : (b.get i).asI=f i := by
  have m : TrackGrams.ab < (Band.offset:ℤ) := by decide
  have all (r : ℕ) (hr : r<64) : -(Band.offset:ℤ)≤(f r).lo ∧ (f r).lo < Band.offset ∧
      -(Band.offset:ℤ)≤(f r).hi ∧ (f r).hi < Band.offset := by
    obtain ⟨okv,l,u⟩ := bounds r hr
    have := of_decide_eq_true okv
    omega
  obtain ⟨cl,ch⟩ := Bool.and_eq_true_iff.mp e
  have l := word_eq cl h.l (fun r hr => ⟨(all r hr).1,(all r hr).2.1⟩) hi
  have u := word_eq ch h.h (fun r hr => (all r hr).2.2) hi
  simp only [Band.get,R.asI_mk,Z.val_mk,l,u]

end OrbitPanel

