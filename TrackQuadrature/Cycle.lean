module
public import TrackQuadrature.Mul
import all TrackQuadrature.Mul
public import TrackQuadrature.Sqrt
import all TrackQuadrature.Sqrt
public import SPAnalysis.ColumnLoops
import all SPAnalysis.ColumnLoops
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


/-- Structural iteration corresponding to the audited range loops. -/
def cycles {α : Type} (step : ℕ → α → α) (init : α) : ℕ → α
  | 0 => init
  | i+1 => step i (cycles step init i)

theorem cycles_ok {α β : Type} (R : α → β → Prop)
    (step : ℕ → α → α) (old : ℕ → β → β) (b n : ℕ) {init : α} {orig : β}
    (h : R init orig) (go : ∀ i a z, R a z → R (step i a) (old (b+i) z)) :
    R (cycles step init n)
      (forIn (m:=Id) (List.range' b n) orig fun j s => .yield (old j s)) := by
  let P (j : ℕ) (s : β) := b ≤ j ∧ R (cycles step init (j-b)) s
  have next (j : ℕ) (s : β) (hj : P j s) : P (j+1) (old j s) := by
    obtain ⟨le,hh⟩ := hj
    have q := go (j-b) _ _ hh
    rw [Nat.add_sub_of_le le] at q
    refine ⟨by omega,?_⟩
    rw [show j+1-b=j-b+1 by omega,cycles]
    exact q
  have fin := I.nat_range_invariant P old next b n orig ⟨le_rfl,by simpa [cycles] using h⟩
  simpa only [Nat.add_sub_cancel_left] using fin.2

namespace B

private abbrev Pow := MProd ℕ (MProd I I)

private def step (_ : ℕ) (s : Pow) : ForInStep Pow :=
  if s.1 % 2 = 1 then
    .yield ⟨s.1/2,mul s.2.1 s.2.1,mul s.2.2 s.2.1⟩
  else
    .yield ⟨s.1/2,mul s.2.1 s.2.1,s.2.2⟩

private def out : Pow → I | ⟨_,_,y⟩ => y

def powStep (n : ℕ) (x y : B) : ℕ → B
  | 0 => y
  | t+1 => powStep (n/2) (x.times x) (if n%2=1 then y.times x else y) t
termination_by structural t => t

def power (x : B) (n : ℕ) := powStep n x o (n.log2+1)

private theorem pow_ok {a b : B} {x y : I} (hx : R a x) (hy : R b y) (n : ℕ) (ks : List ℕ) :
    R (powStep n a b ks.length) (out (forIn (m:=Id) ks (⟨n,x,y⟩ : Pow) step)) := by
  induction ks generalizing n a b x y with
  | nil => exact hy
  | cons k ks ih =>
    rw [List.forIn_cons,List.length_cons,powStep]
    by_cases odd : n%2=1
    · simp only [step,odd,if_true]
      exact ih (hx.times hx) (hy.times hx) _
    · simp only [step,odd,if_false]
      exact ih (hx.times hx) hy _

theorem R.power {a : B} {x : I} (hx : R a x) (n : ℕ) : R (a.power n) (powI x n) := by
  have he : powI x n = out (forIn (m:=Id) [:n.log2+1] (⟨n,x,one⟩ : Pow) step) := rfl
  rw [he,Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [B.power,Std.Legacy.Range.size] using pow_ok hx R.o n (List.range' 0 (n.log2+1))

/-- The witness gives both integer square roots. The original executable's
binary search is proved to produce exactly these values. -/
def root (x : B) : B := ⟨(x.l*U).sqrt,(x.h*U).sqrt+1⟩
def rootOK (x r : B) : Bool :=
  Nat.ble (r.l*r.l) (x.l*U) && Nat.ble (x.l*U+1) ((r.l+1)*(r.l+1)) &&
  Nat.ble (1+(r.h-1)*(r.h-1)) (x.h*U+1) && Nat.ble (x.h*U+1) (r.h*r.h)

private theorem root_unique (x r : ℕ) (h : r*r ≤ x) (h' : x < (r+1)*(r+1)) :
    floorSqrt x = r := by
  have hh := sqrt_ok x
  rw [sq,sq] at hh
  by_contra no
  rcases ne_iff_lt_or_gt.mp no with a | a
  · have hm := Nat.mul_self_le_mul_self (show floorSqrt x + 1 ≤ r by omega)
    omega
  · have hm := Nat.mul_self_le_mul_self (show r+1 ≤ floorSqrt x by omega)
    omega

theorem R.root {a b : B} {x : I} (hx : R a x) (h : rootOK a b = true) :
    R b (sqrtI x) := by
  simp only [rootOK,Bool.and_eq_true,Nat.ble_eq] at h
  have l := root_unique (a.l*U) b.l (by omega) (by omega)
  have bp : 0 < b.h := by
    by_contra! hh
    rw [show b.h = 0 by omega] at h
    omega
  have hh := root_unique (a.h*U) (b.h-1) (by omega) (by rw [Nat.sub_add_cancel bp]; omega)
  have el : (x.lo*unit).toNat = a.l*U := by rw [←hx.lo,←castU,←Int.natCast_mul]; rfl
  have eh : (x.hi*unit).toNat = a.h*U := by rw [←hx.hi,←castU,←Int.natCast_mul]; rfl
  have hv := sqrtI_ok hx.pos
  refine ⟨hv,?_,?_⟩
  all_goals
    simp only [sqrtI,hx.good,hx.pos.nn,decide_true,Bool.and_self,if_true,el,eh,l,hh] at hv ⊢
    split at hv
    · rename_i h
      rw [if_pos h] <;> dsimp <;> omega
    · contradiction

end B
end TrackQuadrature
