module
public import TrackGrams.MeshRepr
import all TrackGrams.MeshRepr
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem real_offset (mesh a e j δ : ℕ) {l r i : ℕ} {x y w : ℤ}
    (L : Encoded l x) (R : Encoded r y) (I : Encoded i w) :
    (↑((a-e)*l+j*i+(Nat.shiftLeft (mesh+e) 639+δ)):ℤ) -
      ↑((e-a)*r+Nat.shiftLeft j 639) =
    (↑(a-e:ℕ):ℤ)*x - ↑(e-a:ℕ)*y + j*w + δ + (bias640:ℤ)*↑(mesh+a) := by
  unfold Encoded at L R I
  have B : (↑(a-e:ℕ):ℤ) = ↑(e-a:ℕ) + (a:ℤ) - e := by omega
  simp only [Nat.cast_add,Nat.cast_mul,bias_shift,L,R,I,B]
  ring

theorem imag_offset (mesh a e j δ : ℕ) {l r i : ℕ} {x y w : ℤ}
    (L : Encoded l x) (R : Encoded r y) (I : Encoded i w) :
    (↑((a-e)*l+(Nat.shiftLeft (mesh+e) 639+Nat.shiftLeft j 639+δ)):ℤ) -
      ↑((e-a)*r+j*i) =
    (↑(a-e:ℕ):ℤ)*x - ↑(e-a:ℕ)*y - j*w + δ + (bias640:ℤ)*↑(mesh+a) := by
  unfold Encoded at L R I
  have B : (↑(a-e:ℕ):ℤ) = ↑(e-a:ℕ) + (a:ℤ) - e := by omega
  simp only [Nat.cast_add,Nat.cast_mul,bias_shift,L,R,I,B]
  ring

structure LastState (s : PackedRow) (x : PairI) : Prop where
  rl : Encoded s.rl x.re.lo
  rh : Encoded s.rh x.re.hi
  il : Encoded s.il x.im.lo
  ih : Encoded s.ih x.im.hi

theorem MeshDomain.last_next {m n j h : ℕ} (D : MeshDomain m n j) (hh : h < 256)
    {s : PackedRow} (P : LastState s (meshValue m n j h)) :
    LastState (packedNext m n j h s) (meshValue m n j (h+1)) := by
  have E := D.next_repr h
  have Q := D.value_cap (h+1)
  have L : -(bias640:ℤ) ≤ -(meshCap (h+1)) :=
    neg_le_neg ((meshCap_small (show h+1≤256 by omega)).le.trans (by decide))
  have hd := D.den h
  have Z : (↑(meshDen m h-1:ℕ):ℤ) = (meshDen m h:ℤ)-1 := by omega
  let a := 8*m*h
  let e := 4*m*n
  let d := meshDen m h
  let x := meshValue m n j h
  refine ⟨?_,?_,?_,?_⟩
  · have K := real_offset (8*m) a e j 0 P.rl P.rh P.il
    simp only [Nat.cast_zero,add_zero] at K
    exact Encoded.down (a:=difLo x.re a e + j*x.im.lo) hd (by rw [E]; rfl)
      (L.trans Q.1.2.1) K
  · have K := real_offset (8*m) a e j (meshDen m h-1) P.rh P.rl P.ih
    rw [Z] at K
    exact Encoded.up (a:=difHi x.re a e + j*x.im.hi) hd (by rw [E]; rfl)
      (L.trans (Q.1.2.1.trans Q.1.ordered)) K
  · have K := imag_offset (8*m) a e j 0 P.il P.ih P.rh
    simp only [Nat.cast_zero,add_zero] at K
    exact Encoded.down (a:=difLo x.im a e - j*x.re.hi) hd (by rw [E]; rfl)
      (L.trans Q.2.2.1) K
  · have K := imag_offset (8*m) a e j (meshDen m h-1) P.ih P.il P.rl
    rw [Z] at K
    exact Encoded.up (a:=difHi x.im a e - j*x.re.lo) hd (by rw [E]; rfl)
      (L.trans (Q.2.2.1.trans Q.2.ordered)) K

theorem MeshDomain.last {m n j : ℕ} (D : MeshDomain m n j) {h : ℕ} (hh : h ≤ 256) :
    LastState (packedEval m n j h) (meshValue m n j h) := by
  induction h with
  | zero =>
    change LastState packedStart ⟨one,zero⟩
    constructor <;> unfold Encoded <;> decide
  | succ h ih =>
    exact D.last_next (by omega) (ih (by omega))

end TrackGrams
