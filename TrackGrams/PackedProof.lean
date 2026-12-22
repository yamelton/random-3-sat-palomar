module
public import TrackGrams.MeshTransition
import all TrackGrams.MeshTransition
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open SPA.Global.PackedMap

def offset (x : ℤ) := (x+bias640).toNat

theorem Encoded.offset_eq {n : ℕ} {x : ℤ} (h : Encoded n x) : offset x = n := by
  unfold Encoded at h
  unfold offset
  rw [← h,Int.toNat_natCast]

theorem pack_append (d : ℕ → ℕ) (h : ℕ) :
    encode (2^640) (h+1) d =
      Nat.add (encode (2^640) h d) (Nat.shiftLeft (d h) (Nat.mul 640 h)) := by
  rw [encode_split]
  change _ = _ + (d h <<< (640*h))
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm (d h)]
  simp [encode]

def lowerWord (m n j i : ℕ) := offset (meshValue m n j (i+1)).re.lo
def upperWord (m n j i : ℕ) := offset (meshValue m n j (i+1)).re.hi

theorem MeshDomain.packed_eq {m n j h : ℕ} (D : MeshDomain m n j) (hh : h ≤ 256) :
    (packedEval m n j h).ls = encode (2^640) h (lowerWord m n j) ∧
    (packedEval m n j h).hs = encode (2^640) h (upperWord m n j) := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    have H := D.last hh
    obtain ⟨L,U⟩ := ih (by omega)
    rw [pack_append,pack_append,← L,← U]
    have X : lowerWord m n j h = (packedEval m n j (h+1)).rl := H.rl.offset_eq
    have Y : upperWord m n j h = (packedEval m n j (h+1)).rh := H.rh.offset_eq
    rw [X,Y]
    exact ⟨rfl,rfl⟩

theorem digit_eq {h : ℕ} (d : ℕ → ℕ) (bound : ∀ i < h, d i < 2^640) (i : ℕ) (hi : i < h) :
    digit (encode (2^640) h d) i = d i := by
  have E := lane_encode (B:=2^640) (by decide) d bound i hi
  change (encode (2^640) h d >>> (640*i)) &&& (2^640-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  exact E

theorem MeshDomain.word_bounds {m n j i : ℕ} (D : MeshDomain m n j) (hi : i < 256) :
    lowerWord m n j i < 2^640 ∧ upperWord m n j i < 2^640 := by
  have H := D.last (show i+1≤256 by omega)
  have V := (D.value_cap (i+1)).1
  have U := V.2.2.trans_lt (meshCap_small (by omega))
  unfold lowerWord upperWord
  rw [H.rl.offset_eq,H.rh.offset_eq]
  exact ⟨H.rl.range (V.ordered.trans_lt U),H.rh.range U⟩

theorem Encoded.decode {n : ℕ} {x : ℤ} (h : Encoded n x) : (n:ℤ)-2^639=x := by
  unfold Encoded at h
  rw [h,show (bias640:ℤ)=2^639 by decide,add_sub_cancel_right]

theorem MeshDomain.packed_re {m n j h : ℕ} (D : MeshDomain m n j) (hh : h < 256) :
    (digit (packedEval m n j 256).ls h : ℤ)-2^639=(meshValue m n j (h+1)).re.lo ∧
    (digit (packedEval m n j 256).hs h : ℤ)-2^639=(meshValue m n j (h+1)).re.hi := by
  obtain ⟨L,U⟩ := D.packed_eq (le_refl 256)
  rw [L,U,digit_eq _ (fun i hi => (D.word_bounds hi).1) _ hh,
    digit_eq _ (fun i hi => (D.word_bounds hi).2) _ hh]
  have H := D.last (show h+1≤256 by omega)
  unfold lowerWord upperWord
  rw [H.rl.offset_eq,H.rh.offset_eq]
  exact ⟨H.rl.decode,H.rh.decode⟩

theorem packed_re {n j h : ℕ} (hn : n<19) (hj : j<513) (hh : h<256) :
    (digit (loPack n j) h : ℤ)-2^639=(aVal n j (h+1)).re.lo ∧
    (digit (hiPack n j) h : ℤ)-2^639=(aVal n j (h+1)).re.hi := by
  have D : MeshDomain 1 n j := ⟨by decide,by omega,by omega⟩
  simpa only [loPack,hiPack,meshValue_one] using D.packed_re hh

theorem packed_im {n j : ℕ} (hn : n<19) (hj : j<513) :
    (imLo n j : ℤ)-2^639=(aVal n j 256).im.lo ∧
    (imHi n j : ℤ)-2^639=(aVal n j 256).im.hi := by
  have D : MeshDomain 1 n j := ⟨by decide,by omega,by omega⟩
  have H := D.last (le_refl 256)
  rw [meshValue_one] at H
  exact ⟨H.il.decode,H.ih.decode⟩

#print axioms packed_re
#print axioms packed_im

end TrackGrams
