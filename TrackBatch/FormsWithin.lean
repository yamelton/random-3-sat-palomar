module
public import TrackBatch.FormsFold
import all TrackBatch.FormsFold
public import TrackBatch.Reblock
import all TrackBatch.Reblock
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
@[expose] public section


/-! Packed exact evaluation of the Schur term. Splitting into even
and odd lanes doubles the radix for each inner product. -/
namespace TrackBatch.Forms
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset Reblock

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def vector (z i : Nat) := Reblock.part 80 (Nat.add (Nat.mul 182 i) 10) 172 z

def dot172 (x y : Nat) :=
  let t := reverse172 y
  Nat.add (raw 160 86 (even 80 86 x) (odd 80 86 t))
    (raw 160 86 (odd 80 86 x) (even 80 86 t))

def innerPos (a x y : Nat) := Nat.add (dot172 x y) (Nat.mul 172 (Nat.mul a a))

def innerNeg (a x y : Nat) := Nat.mul a (Nat.add (Wide.mass 80 x) (Wide.mass 80 y))

private theorem by_parity (n : Nat) (f : Nat → Nat) :
    ∑ i ∈ range (2*n), f i = (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    ring

variable {f g : Nat → Nat}

theorem dot172_eq (hf : ∀ i < 172, f i ≤ maxCell) (hg : ∀ i < 172, g i ≤ maxCell) :
    dot172 (forward 80 172 f) (forward 80 172 g) = ∑ i ∈ range 172, f i * g i := by
  have hw : 86*86*(maxCell*maxCell) < Radix.base 160 := by decide +kernel
  have hb : maxCell < Radix.base 80 := by decide +kernel
  have hf' (i : Nat) (hi : i < 172) := lt_of_le_of_lt (hf i hi) hb
  have hg' (i : Nat) (hi : i < 172) := lt_of_le_of_lt (hg i hi) hb
  obtain ⟨hl,hh⟩ := even_odd (w:=80) (n:=86) hf'
  obtain ⟨hx,hy⟩ := even_odd_back (w:=80) (n:=86) hg'
  change raw 160 86 (even 80 86 (forward 80 (2*86) f))
      (odd 80 86 (reverse172 (forward 80 172 g))) +
    raw 160 86 (odd 80 86 (forward 80 (2*86) f))
      (even 80 86 (reverse172 (forward 80 172 g))) = _
  rw [hl,hh,reverse172_eq hg']
  change raw (80*2) 86 _ (odd 80 86 (backward 80 (2*86) g)) +
    raw (80*2) 86 _ (even 80 86 (backward 80 (2*86) g)) = _
  rw [hx,hy]
  rw [raw_eq (by decide) hw (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega)),
    raw_eq (by decide) hw (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]
  exact (by_parity 86 (fun i => f i*g i)).symm

theorem sum172 (hf : ∀ i < 172, f i ≤ maxCell) :
    Wide.mass 80 (forward 80 172 f) = ∑ i ∈ range 172, f i := by
  apply Wide.mass_eq (by decide)
  calc
    _ ≤ ∑ _i ∈ range 172, maxCell := sum_le_sum fun i hi => hf i (mem_range.mp hi)
    _ = 172*maxCell := by simp
    _ < _ := by decide +kernel

theorem signed_inner (a : Nat) (hf : ∀ i < 172, f i ≤ maxCell) (hg : ∀ i < 172, g i ≤ maxCell) :
    ∑ i ∈ range 172, 2*((f i:Int)-a) * (2*((g i:Int)-a)) =
      4*((innerPos a (forward 80 172 f) (forward 80 172 g):Int) -
          innerNeg a (forward 80 172 f) (forward 80 172 g)) := by
  let x := forward 80 172 f
  let y := forward 80 172 g
  change _ = 4*((dot172 x y + 172*(a*a):Nat) - (a*(Wide.mass 80 x + Wide.mass 80 y):Nat) : Int)
  unfold x y
  rw [dot172_eq hf hg,sum172 hf,sum172 hg]
  push_cast
  have hc : (172:Int)*(a*a) = ∑ _i ∈ range 172, (a:Int)*a := by simp
  rw [hc,← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

variable {B : Chart} {v q : Linear.Big} {s p : Nat} {xs : Parts}
  {x : Nat → Nat → Nat}

def tailEntry (x : Nat → Nat → Nat) (s p i l : Nat) := projected x s p (182*i+10+l)

theorem vector_eq (hx : Packed B v s xs x) (hp : Prices s p q) {i : Nat} (hi : i < 10) :
    vector (fullWord p xs) i = forward 80 172 (tailEntry x s p i) := by
  rw [hx.full]
  exact part_eq (i:=182*i+10) (by omega) (fun j hj => lt_of_le_of_lt (projected_bound hx hp j hj)
    (by decide +kernel : maxCell < Radix.base 80))

theorem within_eq (hx : Packed B v s xs x) (hp : Prices s p q) {i j : Nat}
    (hi : i < 10) (hj : j < 10) :
    within (mixed (sheets B s 91 v) 91 q) 91 i j =
      4*((innerPos (weightedOffset p) (vector (fullWord p xs) i) (vector (fullWord p xs) j):Int) -
          innerNeg (weightedOffset p) (vector (fullWord p xs) i) (vector (fullWord p xs) j)) := by
  rw [within,Radar.total_eq,vector_eq hx hp hi,vector_eq hx hp hj]
  have he {k : Nat} (hk : k < 10) (l : Nat) (hl : l < 172) :
      tailEntry x s p k l ≤ maxCell := projected_bound hx hp _ (by omega)
  rw [← signed_inner _ (he hi) (he hj)]
  refine sum_congr rfl fun l hl => ?_
  have h : 10+l < 182 := by have : l < 172 := mem_range.mp hl;omega
  change item _ i (10+l) * item _ j (10+l) = _
  rw [mixed_eq hx hp hi h,mixed_eq hx hp hj h,extract hx hp _ (by omega),extract hx hp _ (by omega)]
  rw [← Nat.add_assoc,← Nat.add_assoc]
  rfl

#print axioms TrackBatch.Forms.within_eq
end TrackBatch.Forms
