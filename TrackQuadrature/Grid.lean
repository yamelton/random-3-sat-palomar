module
public import TrackQuadrature.Damp
import all TrackQuadrature.Damp
public import TrackQuadrature.Trig
import all TrackQuadrature.Trig
@[expose] public section


/-! Indexed evaluation of the decay grid and all Fourier weights. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open SiteQuadrature

def meshRoot (p : B) := (p.over 16).exp
theorem meshRoot_ok {p : B} (h : B.R p pi) :
    B.R (meshRoot p) (expNeg (neg (overNat pi 16))) := (h.over (by decide : 0<16)).exp

def decayN (x : B) (j : ℕ) : ℕ → B
  | 0 => B.o
  | t+1 =>
      if j=0 then B.o else
      let u := decayN x (j/2) t
      let p := if j<2 then B.o else u.times u
      if j%2=0 then p else p.times x
termination_by structural t => t

private def decayStep (v : I) (j : ℕ) (s : Array I) :=
  s.push (if j%2=0 then mul s[j/2]! s[j/2]! else mul s[j-1]! v)

private def Entry (v : I) (s : Array I) (i : ℕ) : Prop :=
  s[i]! = if i=0 then one else if i%2=0 then mul s[i/2]! s[i/2]! else mul s[i-1]! v

private theorem grid_entry (i : ℕ) (hi : i<1025) :
    Entry (expNeg (neg (overNat pi 16))) decayGrid i := by
  let v := expNeg (neg (overNat pi 16))
  let P (k : ℕ) (s : Array I) := 0<k ∧ s.size=k ∧ ∀ j<k, Entry v s j
  have init : P 1 #[one] := by
    refine ⟨by decide,rfl,?_⟩
    intro j hj
    obtain rfl : j=0 := by omega
    exact rfl
  have go (k : ℕ) (s : Array I) (h : P k s) : P (k+1) (decayStep v k s) := by
    obtain ⟨hk,size,old⟩ := h
    let y := if k%2=0 then mul s[k/2]! s[k/2]! else mul s[k-1]! v
    have same (j : ℕ) (hj : j<k) : (s.push y)[j]! = s[j]! := by
      have lt : j < s.size := by omega
      rw [getElem!_pos _ j (by simp [size]; omega),Array.getElem_push_lt lt,←getElem!_pos s j lt]
    refine ⟨by omega,by simp [decayStep,size],?_⟩
    intro j hj
    change Entry v (s.push y) j
    unfold Entry
    rw [same (j/2) (by omega),same (j-1) (by omega)]
    by_cases earlier : j<k
    · rw [same j earlier]
      exact old j earlier
    obtain rfl : j=s.size := by omega
    rw [getElem!_pos _ s.size (by simp),Array.getElem_push_eq,size,if_neg hk.ne']
  have he : decayGrid = forIn (m:=Id) [1:1025] #[one] (fun k s => .yield (decayStep v k s)) := rfl
  rw [he,Std.Legacy.Range.forIn_eq_forIn_range']
  exact (I.nat_range_invariant P _ go 1 1024 _ init).2.2 i hi

theorem decayN_ok {a : B} (h : B.R a (expNeg (neg (overNat pi 16))))
    (j t : ℕ) (hj : j<1025) (bound : j < 2^t) : B.R (decayN a j t) decayGrid[j]! := by
  have init : B.R B.o decayGrid[0]! := by
    rw [show decayGrid[0]! = one by
      have hh := grid_entry 0 (by decide)
      simpa only [Entry,if_true] using hh]
    exact B.R.o
  induction t generalizing j with
  | zero =>
    have hj : j=0 := by simpa using bound
    rw [hj,decayN]
    exact init
  | succ t ih =>
    rw [decayN]
    by_cases z : j=0
    · rw [if_pos z,z]; exact init
    rw [if_neg z]
    let u := decayN a (j/2) t
    let p := if j<2 then B.o else u.times u
    have mid : B.R p decayGrid[j/2*2]! := by
      unfold p
      by_cases one : j<2
      · rw [if_pos one,show j/2*2=0 by omega]
        exact init
      have entry := grid_entry (j/2*2) (by omega)
      unfold Entry at entry
      rw [if_neg one,entry,if_neg (by omega : j/2*2 ≠ 0),if_pos (by omega : j/2*2%2 = 0),
        Nat.mul_div_cancel _ (by decide : 0<2)]
      have q := ih (j/2) (by omega) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at bound))
      exact q.times q
    by_cases even : j%2=0
    · rw [if_pos even]
      rw [show j/2*2=j by omega] at mid
      exact mid
    · have entry := grid_entry j hj
      unfold Entry at entry
      rw [if_neg even,entry,if_neg z,if_neg even]
      rw [show j/2*2=j-1 by omega] at mid
      exact mid.times h

structure G where
  ev : B
  od : B
  deriving Inhabited, Repr, DecidableEq

def gridLine (root : B) (j : ℕ) : G :=
  if j=0 then ⟨B.z,B.w 2⟩ else
  let u := decayN root j 11
  let q := u.times u
  let v := u.stretch 4
  ⟨v.quo ((B.r j 16).times (B.o.minus q)),v.quo (B.o.plus q)⟩

def gridOK (root : B) (j : ℕ) : Bool :=
  if j=0 then true else
  let u := decayN root j 11
  let q := u.times u
  Nat.ble q.h U && Nat.ble 1 ((B.r j 16).times (B.o.minus q)).l

def G.R (g : G) (j : ℕ) := B.R g.ev (weight 0 j) ∧ B.R g.od (weight 1 j)

theorem gridLine_ok {root : B} (hr : B.R root (expNeg (neg (overNat pi 16))))
    (j : ℕ) (hj : j<1025) (h : gridOK root j = true) : G.R (gridLine root j) j := by
  by_cases z : j=0
  · subst j
    rw [gridLine,if_pos rfl]
    unfold G.R
    rw [weight,weight,if_pos rfl,if_pos rfl]
    exact ⟨B.R.z,B.R.w 2⟩
  simp only [gridOK,if_neg z,Bool.and_eq_true,Nat.ble_eq] at h
  have u := decayN_ok hr j 11 hj (by omega)
  have q := u.times u
  have d := (B.R.r j 16 (by decide)).times (B.R.o.minus q h.1)
  have pos : 0 < (B.o.plus ((decayN root j 11).times (decayN root j 11))).l := Nat.add_pos_left Upos _
  unfold G.R
  rw [gridLine,if_neg z,weight,weight,if_neg z,if_neg z]
  exact ⟨(u.stretch 4).quo d h.2,(u.stretch 4).quo (B.R.o.plus q) pos⟩

def multFactor (n j : ℕ) := B.r (64*n*n+j*j) (256*(n+1)*(n+2))

def coeff (p : B) (g : G) (j : ℕ) : ℕ → B
  | 0 => g.ev
  | 1 => g.od
  | n+2 => if n=0 && j=0 then p.inv else (coeff p g j n).times (multFactor n j)

theorem coeff_ok {p : B} (hp : B.R p pi) (pos : 0 < p.l) {g : G} {j : ℕ} (h : G.R g j) :
    ∀ n, B.R (coeff p g j n) (weight n j)
  | 0 => h.1
  | 1 => h.2
  | n+2 => by
    rw [coeff,weight]
    split
    · exact hp.inv pos
    · exact (coeff_ok hp pos h n).times (B.R.r _ _ (by positivity))

end TrackQuadrature
