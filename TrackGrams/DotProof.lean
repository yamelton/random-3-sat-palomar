module
public import TrackGrams.RawDamp
import all TrackGrams.RawDamp
public import TrackGrams.FrameProof
import all TrackGrams.FrameProof
public import TrackGrams.GramNode
import all TrackGrams.GramNode
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Dot.val (s : Dot) : ℤ := (s.pos:ℤ)-s.neg

def nodeAccum (c : SpectralInput) (x : CoeffNode) (i : ℕ) (s : ℤ) :=
  let a := x.reUpper[i]!
  s + a*(if a≥0 then c.upper[i]! else c.lower[i]!)

theorem dot_formula (c : SpectralInput) (x : CoeffNode) :
    nodeUpper c x = point (ceilDiv
      (sweep x.reUpper.size (x.tailMod*c.tail) (nodeAccum c x)) unit) := by
  rfl

theorem dot_next {r : Frame} {c : SpectralInput} (h : r.capsOK c=true)
    (v : RawNode) {i : ℕ} (hi : i < 256) (s : Dot) :
    (dotNext r v i s).val = nodeAccum c (rawNode v) i s.val := by
  obtain ⟨H,L⟩ := Frame.caps_get h hi
  simp only [dotNext,Dot.val,nodeAccum,rawNode,H,L,get_ofFn _ hi]
  change ((↑(s.pos + (digit v.re i-bias640)*digit r.high i):ℤ) -
    ↑(s.neg + (bias640-digit v.re i)*digit r.low i)) =
    (s.pos:ℤ)-s.neg + ((digit v.re i:ℤ) - bias640) *
      (if (digit v.re i:ℤ) - bias640 ≥ 0 then (digit r.high i:ℤ) else (digit r.low i:ℤ))
  by_cases e : bias640 ≤ digit v.re i
  · rw [Nat.sub_eq_zero_of_le e,if_pos (by omega)]
    push_cast [e]
    ring
  have E := le_of_not_ge e
  rw [Nat.sub_eq_zero_of_le E,if_neg (by omega)]
  push_cast [E]
  ring

theorem dot_eq {r : Frame} {c : SpectralInput} (h : r.capsOK c=true)
    (v : RawNode) {n : ℕ} (hn : n ≤ 256) :
    sweep n ((rawNode v).tailMod*c.tail) (nodeAccum c (rawNode v)) = (dot r v n).val := by
  induction n with
  | zero =>
    rw [sweep_zero,(Frame.caps_end h).1]
    simp only [dot,dotStart,Dot.val,rawNode]
    change ((v.root:ℤ)+1)*r.tail = (↑((v.root+1)*r.tail):ℤ) - 0
    simp
  | succ n ih =>
    rw [sweep_succ,ih (by omega),← dot_next h v hn]
    rfl

def gap (z : ℤ) := (-z).toNat

theorem gap_ceil (s : Dot) :
    gap (ceilDiv s.val unit) = Nat.shiftRight (Nat.sub s.neg s.pos) 384 := by
  change (- -(-((s.pos:ℤ)-s.neg)/unit)).toNat = ((s.neg-s.pos) >>> 384)
  rw [neg_neg,neg_sub,Nat.shiftRight_eq_div_pow]
  by_cases e : s.pos ≤ s.neg
  · rw [← Int.natCast_sub e,←fineOne_int,← Int.natCast_ediv,Int.toNat_natCast]
    rfl
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),Nat.zero_div,Int.toNat_eq_zero]
  exact Int.ediv_le_of_le_mul unitP (by rw [zero_mul]; omega)

theorem gap_correct {r : Frame} {c : SpectralInput} (h : r.capsOK c=true)
    (v : RawNode) :
    ∃ z, nodeUpper c (rawNode v) = point z ∧ rawGap r v = gap z := by
  rw [dot_formula,show (rawNode v).reUpper.size=256 from Array.size_ofFn,
    dot_eq h v le_rfl]
  exact ⟨_,rfl,(gap_ceil _).symm⟩

theorem shift_correct (r : Frame) (a b : ℤ) :
    add (maxI (point a) (point b)) r.meshError = point (max a b + r.error) ∧
    shiftGap r (gap a) (gap b) = gap (max a b + r.error) := by
  constructor
  · simp only [maxI,point_ok,Bool.true_and,if_true,point,Frame.meshError]
    simp [add,point,ok]
  · change min (-a).toNat (-b).toNat - r.error = (-(max a b + r.error)).toNat
    omega

end TrackGrams
