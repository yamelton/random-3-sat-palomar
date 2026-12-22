module
public import TrackGrams.Arithmetic
import all TrackGrams.Arithmetic
public import TrackGrams.Data
import all TrackGrams.Data
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem rat_cancel (a b k : ℤ) (hb : 0 < b) (hk : 0 < k) :
    rat (a*k) (b*k) = rat a b := by
  simp only [rat,if_pos hb,if_pos (mul_pos hb hk),ceilDiv]
  rw [mul_right_comm a k,Int.mul_ediv_mul_of_pos_left _ _ hk,
    ←neg_mul,Int.mul_ediv_mul_of_pos_left _ _ hk]

def w0 (j : ℕ) :=
  if j=0 then zero else
    let u := decayGrid[2*j]!
    divPos (scale u 4) (mul (rat j 8) (sub one (mul u u)))

def w1 (j : ℕ) :=
  if j=0 then whole 2 else
    let u := decayGrid[2*j]!
    divPos (scale u 4) (add one (mul u u))

def gRatio (n j : ℕ) := rat (16*n*n+j*j) (64*(n+1)*(n+2))

def g (n j : ℕ) := SiteQuadrature.weight n (2*j)

theorem g0 (j : ℕ) : g 0 j = w0 j := by
  have E : rat (↑(2*j):ℤ) 16 = rat j 8 := by
    have H := rat_cancel j 8 2 (by decide) (by decide)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (↑j : ℤ),show (8:ℤ)*2=16 by decide] using H
  simp only [g,SiteQuadrature.weight,w0,E,show 2*j=0 ↔ j=0 by omega]

theorem g1 (j : ℕ) : g 1 j = w1 j := by
  simp only [g,SiteQuadrature.weight,w1,show 2*j=0 ↔ j=0 by omega]

theorem gNext (n j : ℕ) : g (n+2) j =
    if n=0 && j=0 then recipPos pi else mul (g n j) (gRatio n j) := by
  have E : rat (64*(n:ℤ)*n+↑(2*j)*↑(2*j)) (256*(n+1:ℤ)*(n+2:ℤ)) =
      gRatio n j := by
    simp only [gRatio,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (64:ℤ)*n*n+2*j*(2*j)=(16*n*n+(j:ℤ)*j)*4 by ring,
      show (256:ℤ)*(n+1:ℤ)*(n+2:ℤ)=64*(n+1:ℤ)*(n+2:ℤ)*4 by ring]
    exact rat_cancel _ _ _ (by positivity) (by decide)
  rw [g,SiteQuadrature.weight]
  simp only [E,show 2*j=0 ↔ j=0 by omega,Bool.and_eq_true,decide_eq_true_eq,g]

def cut : ℤ := unit * 7 / 8

theorem cut_le : cut ≤ unit := by decide
theorem cut_pos : 0 ≤ cut := by decide

def DecayOK (x : I) := Within x cut ∧ 0 ≤ x.lo

theorem mul_lo {x y : I} (hx : ok x = true) (hy : ok y = true)
    (hx' : 0 ≤ x.lo) (hy' : 0 ≤ y.lo) :
    (mul x y).lo = x.lo*y.lo/unit := by
  simp [mul,hx,hy,hx',hy']

theorem decay_mul {x y : I} (hx : Within x unit) (hx' : 0 ≤ x.lo) (hy : DecayOK y) :
    DecayOK (mul x y) := by
  refine ⟨hx.times hy.1 (by rw [mul_comm]),?_⟩
  rw [mul_lo hx.1 hy.1.1 hx' hy.2]
  exact Int.ediv_nonneg (mul_nonneg hx' hy.2) unitP.le

theorem Data.root_valid (D : Data) : DecayOK decayRoot :=
  ⟨⟨D.unpack.1.2,(neg_nonpos.mpr cut_pos).trans D.unpack.2.1,D.unpack.2.2⟩,D.unpack.2.1⟩

def advanceDecay (j : ℕ) (xs : Array I) := xs.push
  (if j%2=0 then mul xs[j/2]! xs[j/2]! else mul xs[j-1]! decayRoot)

theorem Data.decay_valid (D : Data) {i : ℕ} (hi : 0 < i) (hm : i ≤ 1024) :
    DecayOK decayGrid[i]! := by
  have E : decayGrid = sweep 1024 #[one] (fun i => advanceDecay (i+1)) :=
    sweep_from 1 1024 #[one] advanceDecay
  let P (n : ℕ) (xs : Array I) := xs.size=n+1 ∧ xs[0]! =one ∧
    ∀ j, 0<j → j≤n → DecayOK xs[j]!
  suffices H : P 1024 decayGrid from H.2.2 i hi hm
  rw [E]
  apply sweeping
  · exact ⟨rfl,rfl,by omega⟩
  intro n hn xs H
  let j := n+1
  let v := if j%2=0 then mul xs[j/2]! xs[j/2]! else mul xs[j-1]! decayRoot
  have Hv : DecayOK v := by
    unfold v
    split
    · have h := H.2.2 (j/2) (by omega) (by omega)
      exact decay_mul (h.1.weaken cut_le) h.2 h
    · by_cases z : n=0
      · rw [show j-1=0 by omega,H.2.1]
        exact decay_mul within_one (by decide) D.root_valid
      have h := H.2.2 (j-1) (by omega) (by omega)
      exact decay_mul (h.1.weaken cut_le) h.2 D.root_valid
  change P (n+1) (xs.push v)
  have size := H.1
  refine ⟨by rw [Array.size_push,size],by rw [get_push_lt _ (by omega),H.2.1],?_⟩
  intro k hk he
  by_cases lt : k ≤ n
  · rw [get_push_lt _ (by omega)]
    exact H.2.2 k hk lt
  · rw [show k=xs.size by omega,get_push_eq]
    exact Hv

theorem Data.pi_valid (D : Data) : ok pi=true ∧ unit ≤ pi.lo :=
  ⟨D.unpack.1.1.1.1.1.2,D.unpack.1.1.1.1.2⟩

theorem Data.pi_recip (D : Data) : Within (recipPos pi) unit :=
  within_recip D.pi_valid.1 (unitP.trans_le D.pi_valid.2)
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left D.pi_valid.2 unitP.le)

theorem base_weight {u : I} (U : DecayOK u) {d : I} (hd : ok d = true)
    (low : unit/64 ≤ d.lo) : Within (divPos (scale u 4) d) (256*unit) := by
  have hp := (by decide : 0 < unit/64).trans_le low
  have R : Within (recipPos d) (64*unit) :=
    within_recip hd hp ((by decide : unit^2 ≤ 64*unit*(unit/64)).trans
      (mul_le_mul_of_nonneg_left low (by decide)))
  exact (U.1.nscale 4).times R (by decide)

theorem Data.w0_bound (D : Data) {j : ℕ} (hj : j ≤ 512) : Within (w0 j) (256*unit) := by
  unfold w0
  split
  · exact within_zero.weaken (by decide)
  rename_i h
  let u := decayGrid[2*j]!
  have U : DecayOK u := D.decay_valid (by omega) (by omega)
  have q := decay_mul (U.1.weaken cut_le) U.2 U
  have a : unit/8 ≤ (sub one (mul u u)).lo := by
    simp only [sub,add,within_one.1,q.1.negate.1,Bool.true_and,if_true]
    change unit/8 ≤ one.lo + -(mul u u).hi
    rw [show one.lo=unit by decide]
    have := q.1.2.2
    have : cut + unit/8 ≤ unit := by decide
    omega
  have b : unit/8 ≤ (rat j 8).lo := by
    simp only [rat,if_pos (by decide : 0 < (8:ℤ))]
    exact Int.ediv_le_ediv (by decide) (le_mul_of_one_le_left unitP.le (by omega))
  have b' := I.valid_of_contains (I.contains_rat j 8 (by decide))
  have a' := (within_one.minus q.1).1
  refine base_weight U (ok_mul b' a') ?_
  have p : 0 ≤ unit/8 := by decide
  rw [mul_lo b' a' (p.trans b) (p.trans a)]
  apply Int.le_ediv_of_mul_le unitP
  exact (by decide : unit/64*unit ≤ unit/8*(unit/8)).trans (mul_le_mul b a p (p.trans b))

theorem Data.w1_bound (D : Data) {j : ℕ} (hj : j ≤ 512) : Within (w1 j) (256*unit) := by
  unfold w1
  split
  · unfold Within; decide
  let u := decayGrid[2*j]!
  have U : DecayOK u := D.decay_valid (by omega) (by omega)
  have q := decay_mul (U.1.weaken cut_le) U.2 U
  refine base_weight U (ok_add within_one.1 q.1.1) ?_
  change unit/64 ≤ (add one (mul u u)).lo
  simp only [add,within_one.1,q.1.1,Bool.true_and,if_true,show one.lo=unit by decide]
  exact (by decide : unit/64 ≤ unit).trans (le_add_of_nonneg_right q.2)

end TrackGrams
