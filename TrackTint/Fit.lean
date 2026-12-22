module
public import TrackTint.Marks
import all TrackTint.Marks
@[expose] public section


/-!
Each packed coefficient is checked against the corresponding exact
power, including its rounding radius. No analytic approximations of
the powers or logarithms enter the proof.
-/
namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability

def read (r : List ℕ) (j : ℕ) := (r[j]?).getD 0

def close (x : B) (m u c f t : ℕ) :=
  let center := x.c.smul m
  let estimate := (Z.mk u c).smul f
  Nat.ble u (2*c) && Nat.ble ((center.add estimate.minus).mag + m*x.e) t

theorem close_sound {x : B} {m u c f t : ℕ} (h : close x m u c f t = true) :
    |(u:ℤ)-(c:ℤ)| ≤ (c:ℤ) ∧
    |(m:ℤ)*x.val.mid-((u:ℤ)-(c:ℤ))*(f:ℤ)|+(m:ℤ)*x.val.err ≤ (t:ℤ) := by
  simp only [close,Bool.and_eq_true,Nat.ble_eq] at h
  refine ⟨by rw [abs_le]; omega,?_⟩
  have hh := Int.ofNat_le.mpr h.2
  simp only [Int.natCast_add,Z.val_mag,Z.val_add,Z.val_minus,Z.val_smul,
    Int.natCast_mul] at hh
  rw [mul_comm x.c.val] at hh
  exact hh

def testReal (r : List ℕ) (i : ℕ) (a : Input) (j : ℕ) (x : B) :=
  close (x.scale a.weight) a.count (digitL (read r j) i) (2*A) F (2*F)

def testImag (r : List ℕ) (i k : ℕ) (x : C) :=
  close x.re 1 (digitR (read r k) i) A G G

def testR (z : ℕ) (r : List ℕ) (i : ℕ) :=
  let a := Input.read z i
  powers B.one B.mul (testReal r i a) a.real 81 7

def testI (N K h z : ℕ) (r : List ℕ) (i : ℕ) :=
  let a := Input.read z i
  powers C.one C.mul (testImag r i) (a.imag N) K h

def validWord (r : List ℕ) (j : ℕ) := fits (read r j)

theorem real_row {z : ℕ} {r : List ℕ} (ha : All (validMark z) M)
    (ht : All (testR z r) M) (hf : All (validWord r) 81) (j : ℕ) (hj : j < 81) :
    RealRow j (read r j) := by
  refine ⟨hf j hj,?_⟩
  intro i hi
  let a := Input.read z i
  have h : a.Exact i := Input.ok_sound (ha i hi)
  obtain ⟨x,hx,he⟩ := real_powers (testReal r i a) a.real (K:=81) (h:=7)
    (ht i hi) j hj (by omega)
  have hc := close_sound he
  have hs : (x.scale a.weight).val = realBox j (sample i).2 := by
    rw [B.val_scale,hx,Input.val_real h,realBox,Phase.takePower,h.mark]
  rw [← hs,h.mark]
  refine ⟨h.count,Int.natCast_nonneg _,?_,?_⟩
  · simpa only [left,Int.natCast_mul,Nat.cast_ofNat] using hc.1
  · simpa only [left,Int.natCast_mul,Nat.cast_ofNat] using hc.2

theorem imag_row {z N K h : ℕ} {r : List ℕ} (ha : All (validMark z) M)
    (ht : All (testI N K h z r) M) (hf : All (validWord r) K) (hb : K ≤ 2^h)
    (k : ℕ) (hk : k < K) : ImagRow N k (read r k) := by
  refine ⟨hf k hk,?_⟩
  intro i hi
  let a := Input.read z i
  have ha' : a.Exact i := Input.ok_sound (ha i hi)
  obtain ⟨x,hx,he⟩ := imag_powers (testImag r i) (a.imag N) (K:=K) (h:=h)
    (ht i hi) k hk (hk.trans_le hb)
  have hc := close_sound he
  have hs : x.re.val = imagBox N k (sample i).2 := by
    rw [Input.val_imag N ha'] at hx
    exact congrArg CBox.re hx
  rw [← hs]
  refine ⟨Int.natCast_nonneg _,hc.1,?_⟩
  simpa only [right,Int.natCast_one,one_mul] using hc.2

end TrackTint
