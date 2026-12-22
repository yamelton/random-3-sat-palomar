module
public import TrackGrams.FeatureProof
import all TrackGrams.FeatureProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

def Horner.value (s : Horner) := decodePair s.l s.u

theorem spread_eq {j x y : ℕ} (h : Nat.ble (Nat.shiftLeft j 640) (spread j x y)=true) :
    let z := Nat.shiftRight (Nat.sub (spread j x y) (Nat.shiftLeft j 640)) 6
    (z:ℤ)-bias640 = (j:ℤ)*(((x:ℤ)-bias640)+((y:ℤ)-bias640))/64 := by
  have E : ((spread j x y:ℤ) - (Nat.shiftLeft j 640:ℤ)) =
      (j:ℤ)*(((x:ℤ)-bias640)+((y:ℤ)-bias640)) + (bias640:ℤ)*64 := by
    change (↑(j*(x+y)+2^645:ℕ):ℤ) - (↑(j <<< 640):ℤ) = _
    rw [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      show (↑(2^640:ℕ):ℤ)=2*bias640 by decide,
      show (↑(2^645:ℕ):ℤ)=(bias640:ℤ)*64 by decide]
    ring
  change (↑((spread j x y-(Nat.shiftLeft j 640)) >>> 6):ℤ)-bias640 = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_sub (Nat.ble_eq.mp h),E,
    show (↑(2^6:ℕ):ℤ)=64 by decide,Int.add_mul_ediv_right _ _ (by decide : (64:ℤ)≠0),
    add_sub_cancel_right]

theorem advance_valid {p : RawPoly} {j i : ℕ} {s : Horner} (h : (advance p j i s).good=true)
    (u : ok (p.get i)=true) (v : ok s.value=true) :
    mul (rat j mesh) (add (p.get i) s.value)=(advance p j i s).value := by
  simp only [advance,Bool.and_eq_true] at h
  have L := spread_eq h.1.2
  have H := spread_eq h.2
  rw [mesh_mul j (ok_add u v),add_eq u v]
  apply ibox_eq
  · simp only [RawPoly.get,Horner.value,decodePair,advance]
    rw [L,add_comm ((digit p.lower i:ℤ)-bias640)]
  · simp only [RawPoly.get,Horner.value,decodePair,advance,ceilDiv]
    rw [←neg_inj,neg_neg,neg_sub,H,←mul_neg]
    congr 2
    ring

theorem primitive_valid {p : RawPoly} {j n : ℕ}
    (h : (horner p j n).good=true) (d : ∀ i < n, ok (p.get i)=true) :
    primitive (p.coeffs n) (rat j mesh) = (horner p j n).value ∧
    ok (horner p j n).value=true := by
  induction n with
  | zero =>
    have E : primitive (p.coeffs 0) (rat j mesh)=mul (rat j mesh) zero := by
      simp [primitive,RawPoly.coeffs]
    have F : (horner p j 0).value = zero := by
      change decodePair bias640 bias640 = zero
      simp [decodePair,zero,whole]
    rw [E,F,mesh_mul _ within_zero.1]
    simp [zero,whole,ceilDiv,ok]
  | succ n ih =>
    change (advance p j n (horner p j n)).good=true at h
    have H := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    obtain ⟨A,B⟩ := ih H (fun i hi => d i (by omega))
    have U := d n (Nat.lt_succ_self _)
    have V := advance_valid h U B
    rw [RawPoly.coeffs,primitive_cons,A]
    exact ⟨V,V ▸ ok_mul (mesh_ok _) (ok_add U B)⟩

theorem primitive_decode {p : RawPoly} {j i : ℕ} {v : Averages}
    (h : v.primitiveOK p j i=true) (d : ∀ a < p.len, ok (p.get a)=true) :
    primitive (p.coeffs p.len) (rat (j+i) mesh) = decodePair (digit v.primLo i) (digit v.primOpp i) ∧
    ok (decodePair (digit v.primLo i) (digit v.primOpp i))=true := by
  simp only [Averages.primitiveOK,Bool.and_eq_true,Nat.beq_eq] at h
  rw [h.1.2,h.2]
  exact primitive_valid h.1.1 d

end TrackGrams
