module
public import TrackGrams.Damping
import all TrackGrams.Damping
public import TrackGrams.RawBatch
import all TrackGrams.RawBatch
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def cellBox (sn : ℕ) (f : I) (w : ℕ) :=
  overNat (mul (sub (point sn) f) (point w)) mesh

structure BoundOK (x : I) (b : ℕ) : Prop where
  valid : ok x=true
  lo : x.lo.toNat=b

theorem point_mul (a : I) (h : ok a=true) (w : ℕ) :
    mul a (point w) = ⟨a.lo*w/unit,ceilDiv (a.hi*w) unit⟩ := by
  have K : 0 ≤ (point w).lo := Int.ofNat_nonneg _
  simp only [mul,h,point_ok,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
    ge_iff_le,K,if_true]
  split_ifs <;> rfl

theorem bound_arith (sn f w : ℕ) :
    (((sn:ℤ)-f)*w/unit/mesh).toNat = rawBound sn f w := by
  change _ = (downMul (sn-f) w >>> 6)
  rw [Nat.shiftRight_eq_div_pow]
  by_cases z : f ≤ sn
  · have H := downMul_eq (sn-f) w
    rw [Int.natCast_sub z] at H
    rw [←H,←Int.natCast_ediv,Int.toNat_natCast]
    rfl
  have N : ((sn:ℤ)-f)*w/unit ≤ 0 := by
    apply Int.ediv_le_of_le_mul unitP
    rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.ofNat_nonneg _)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge z),show downMul 0 w=0 by simp [downMul]; rfl,
    Nat.zero_div,Int.toNat_eq_zero]
  exact Int.ediv_le_of_le_mul (by decide : (0:ℤ)<mesh) (by rwa [zero_mul])

theorem bound_correct {f : I} {x : ℕ} (h : DampOK f x) (sn w : ℕ) :
    BoundOK (cellBox sn f w) (rawBound sn x w) := by
  have H := ok_sub (point_ok sn) h.nn.valid
  have K := ok_mul H (point_ok w)
  have M : 0 < mesh := by decide
  refine ⟨ok_over K M,?_⟩
  rw [cellBox,over_eq K M,point_mul _ H,sub_eq (point_ok sn) h.nn.valid]
  dsimp only [point]
  rw [h.exactHi,bound_arith]

theorem test_all {n : ℕ} {f : ℕ → Bool} (h : testAll n f=true) :
    ∀ i < n, f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change cond (testAll n f) (f n) false=true at h
    cases C : testAll n f
    · rw [C] at h; contradiction
    rw [C] at h
    intro i hi
    by_cases E : i=n
    · exact E.symm ▸ h
    exact ih C _ (by omega)

theorem block_ok {n z : ℕ} {f : ℕ → ℕ} (h : blockOK n f z=true) {i : ℕ} (hi : i < n) :
    f i = digit z i :=
  Nat.beq_eq.mp (test_all h i hi)

end TrackGrams
