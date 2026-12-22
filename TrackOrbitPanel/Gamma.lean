module
public import TrackOrbitPanel.Scalars
import all TrackOrbitPanel.Scalars
@[expose] public section


/-! Quadrature weights. The decay recurrence can descend to smaller
indices, sharing a scalar and the output of the halving step. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackGrams (advanceDecay sweep sweep_from sweeping)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def decay (r : R) (fuel : ℕ) : ℕ → R :=
  iter fuel (fun _ => R.one) fun _ prev j =>
    bif Nat.beq j 0 then R.one
    else bif Nat.beq (Nat.mod j 2) 0 then
      let v := prev (Nat.div j 2)
      v.mul v
    else (prev (Nat.sub j 1)).mul r

theorem decay_eq {q : Scalars} (hq : q.Exact) {i : ℕ} (hi : i≤1024) :
    (decay q.base 1024 i).asI=decayGrid[i]! := by
  let P (n : ℕ) (xs : Array I) := xs.size=n+1 ∧
    ∀ j≤n,∀ f, j≤f → (decay q.base f j).asI=xs[j]!
  have e : decayGrid = sweep 1024 #[one] (fun i => advanceDecay (i+1)) :=
    sweep_from 1 1024 #[one] advanceDecay
  suffices H : P 1024 decayGrid from H.2 i hi 1024 hi
  rw [e]
  apply sweeping
  · refine ⟨rfl,?_⟩
    intro j hj f _
    obtain rfl : j=0 := by omega
    cases f <;> simp [decay,iter_zero,iter_succ,Bool.cond_eq_ite,Nat.beq_eq]
  intro n _ xs hx
  have sz := hx.1
  unfold advanceDecay
  refine ⟨by rw [Array.size_push,sz],?_⟩
  intro j hj f hf
  by_cases lt : j<n+1
  · rw [TrackGrams.get_push_lt _ (show j<xs.size by omega)]
    exact hx.2 j (by omega) f hf
  have last : j=n+1 := by omega
  rw [show j=xs.size by omega,TrackGrams.get_push_eq,sz]
  cases f with
  | zero => omega
  | succ f =>
    have a := hx.2 ((n+1)/2) (by omega) f (by omega)
    have b := hx.2 (n+1-1) (by omega) f (by omega)
    change (bif Nat.beq (n+1) 0 then R.one
      else bif Nat.beq ((n+1)%2) 0 then
        (decay q.base f ((n+1)/2)).mul (decay q.base f ((n+1)/2))
      else (decay q.base f (n+1-1)).mul q.base).asI = _
    simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.succ_ne_zero,if_false]
    split <;> rw [R.mul_eq] <;> [rw [a]; rw [b,hq.base]]

def gamma0 (d : R) (j : ℕ) :=
  bif Nat.beq j 0 then R.zero
  else (d.scale 4).divP ((ratio j 8).mul (R.one.sub (d.mul d)))

def gamma1 (d : R) (j : ℕ) :=
  bif Nat.beq j 0 then R.one.scale 2
  else (d.scale 4).divP (R.one.add (d.mul d))

def gammaStep (pi : R) (j n : ℕ) (x : R) :=
  bif Nat.beq n 0 && Nat.beq j 0 then pi.reciprocal
  else x.mul (ratio (Nat.add (Nat.mul (Nat.mul 16 n) n) (Nat.mul j j))
    (Nat.mul (Nat.mul 64 (Nat.add n 1)) (Nat.add n 2)))

def gamma (q : Scalars) (j n : ℕ) :=
  let d := decay q.base 1024 (Nat.mul 2 j)
  iter n (gamma0 d j,gamma1 d j) fun i a => (a.2,gammaStep q.angle j i a.1)

theorem gammaStep_eq (j n : ℕ) (p x : R) (hp : p.asI=pi) (hx : x.asI=TrackGrams.g n j) :
    (gammaStep p j n x).asI=TrackGrams.g (n+2) j := by
  rw [TrackGrams.gNext]
  simp only [gammaStep,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq]
  split
  · rw [R.reciprocal_eq,hp]
  · change (x.mul (ratio (16*n*n+j*j) (64*(n+1)*(n+2)))).asI=_
    simp only [R.mul_eq,hx,ratio_eq,TrackGrams.gRatio,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

theorem gamma_eq {q : Scalars} (hq : q.Exact) {j : ℕ} (hj : j<513) (n : ℕ) :
    (gamma q j n).1.asI=TrackGrams.g n j ∧
    (gamma q j n).2.asI=TrackGrams.g (n+1) j := by
  induction n with
  | zero =>
    let d := decay q.base 1024 (2*j)
    have e : d.asI=decayGrid[2*j]! := decay_eq hq (by omega)
    change (gamma0 d j).asI=_ ∧ (gamma1 d j).asI=_
    rw [TrackGrams.g0,TrackGrams.g1]
    simp only [gamma0,gamma1,Bool.cond_eq_ite,Nat.beq_eq,TrackGrams.w0,TrackGrams.w1]
    split <;> simp only [R.asI_zero,R.scale_eq,R.asI_one,R.divP_eq,R.mul_eq,R.sub_eq,
      R.add_eq,ratio_eq,e,Nat.cast_ofNat]
    exact ⟨trivial,rfl⟩
    exact ⟨trivial,trivial⟩
  | succ n ih =>
    rw [gamma,iter_succ]
    exact ⟨ih.2,gammaStep_eq j n q.angle (gamma q j n).1 hq.angle ih.1⟩

def gauss (q : Scalars) (j n : ℕ) :=
  (gamma q j n).1.over (bif Nat.beq j 0 then 32 else 16)

theorem gauss_eq {q : Scalars} (hq : q.Exact) {j : ℕ} (hj : j<513) (n : ℕ) :
    (gauss q j n).asI=overNat (TrackGrams.g n j) (if j=0 then 32 else 16) := by
  simp only [gauss,R.over_eq,(gamma_eq hq hj n).1,Bool.cond_eq_ite,Nat.beq_eq]

end OrbitPanel


