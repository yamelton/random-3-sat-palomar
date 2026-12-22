module
public import SPAnalysis.OrbitLanes
import all SPAnalysis.OrbitLanes
@[expose] public section


namespace SPA.Global.PackedMap
private theorem radix_pow (s : ℕ) : 2^(laneBits*s)=laneBase^s := by
  simp only [laneBase,pow_mul]

theorem read_eq (p n : ℕ) (bias : ℤ) (i : ℕ) :
    readLane p n bias i=(lane laneBase p i:ℤ)-(lane laneBase n i:ℤ)+bias := by
  simp only [readLane,Nat.shiftRight_eq_div_pow,radix_pow,laneBase,Nat.and_two_pow_sub_one_eq_mod,lane]
  rfl

private theorem low_lane (p s i : ℕ) (h : i < s) :
    lane laneBase (p%laneBase^s) i=lane laneBase p i := by
  have d : laneBase^(i+1) ∣ laneBase^s := pow_dvd_pow _ (by omega)
  unfold lane
  rw [←Nat.mod_mul_right_div_self,←pow_succ,Nat.mod_mod_of_dvd _ d,pow_succ,Nat.mod_mul_right_div_self]

private theorem high_lane (p s i : ℕ) :
    lane laneBase (p/laneBase^s) i=lane laneBase p (s+i) := by
  simp [lane,Nat.div_div_eq_div_mul,pow_add]

private theorem read_lo (p n : ℕ) (bias : ℤ) {s i : ℕ} (h : i < s) :
    readLane (p &&& ((1 <<< (s*laneBits))-1)) (n &&& ((1 <<< (s*laneBits))-1)) bias i=
      readLane p n bias i := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.mul_comm s laneBits,radix_pow,read_eq,low_lane _ _ _ h]

private theorem read_hi (p n : ℕ) (bias : ℤ) (s i : ℕ) :
    readLane (p >>> (s*laneBits)) (n >>> (s*laneBits)) bias i=readLane p n bias (s+i) := by
  simp only [Nat.shiftRight_eq_div_pow,Nat.mul_comm s laneBits,radix_pow,read_eq,high_lane]

/-- The balanced decoder returns exactly the requested signed digits, for
every length and every choice of recursion depth. -/
theorem decoder_eq (p n : ℕ) (bias : ℤ) (len : ℕ) (acc : Array ℤ) (fuel : ℕ) :
    unpackDigits p n bias len acc fuel=acc++Array.ofFn (fun i : Fin len => readLane p n bias i) := by
  induction fuel generalizing p n len acc with
  | zero => rfl
  | succ f ih =>
    rw [unpackDigits,ih,ih,Array.append_assoc]
    apply congrArg (acc++·)
    apply Array.ext
    · simp only [Array.size_append,Array.size_ofFn]; omega
    · intro i hi hj
      simp only [Array.size_append,Array.size_ofFn] at hi hj
      by_cases l : i < len/2
      · rw [Array.getElem_append_left (by simpa using l)]
        simpa only [Array.getElem_ofFn] using read_lo p n bias l
      · rw [Array.getElem_append_right (by simpa using le_of_not_gt l)]
        simp only [Array.getElem_ofFn,Array.size_ofFn,read_hi]
        congr 1; omega

end SPA.Global.PackedMap
