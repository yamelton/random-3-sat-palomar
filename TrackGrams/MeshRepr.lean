module
public import TrackGrams.MeshCap
import all TrackGrams.MeshCap
public import TrackGrams.Coefficient
import all TrackGrams.Coefficient
public import TrackGrams.PackedRow
import all TrackGrams.PackedRow
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem meshValue_one (n j h : ℕ) : meshValue 1 n j h = aVal n j h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [meshValue,ih,aVal]
    simp only [meshNext,nextCoeff,meshFactor,meshDen,mul_one,Nat.cast_mul,Nat.cast_ofNat,
      show 8+8*h=8*(h+1) by omega]

theorem signed_eq (x : I) (hx : ok x=true) (a e : ℕ) :
    signedScale x ((a:ℤ)-e) =
      ⟨(↑(a-e:ℕ):ℤ)*x.lo - (↑(e-a:ℕ):ℤ)*x.hi,(↑(a-e:ℕ):ℤ)*x.hi - (↑(e-a:ℕ):ℤ)*x.lo⟩ := by
  by_cases h : e ≤ a
  · have eq : ((a:ℤ)-e).toNat = a-e := by omega
    simp only [signedScale,if_pos (by omega : (a:ℤ)-e ≥ 0),eq,scale,hx,if_true,
      Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul,sub_zero,mul_comm _ (↑(a-e:ℕ):ℤ)]
  · have eq : ((a:ℤ)-e).natAbs = e-a := by omega
    simp only [signedScale,if_neg (by omega : ¬ (a:ℤ)-e ≥ 0),eq,scale,hx,if_true,
      Nat.sub_eq_zero_of_le (by omega : a ≤ e),Nat.cast_zero,zero_mul,zero_sub,neg,
      mul_comm _ (↑(e-a:ℕ):ℤ)]

def difLo (x : I) (a e : ℕ) := (↑(a-e:ℕ):ℤ)*x.lo - (↑(e-a:ℕ):ℤ)*x.hi
def difHi (x : I) (a e : ℕ) := (↑(a-e:ℕ):ℤ)*x.hi - (↑(e-a:ℕ):ℤ)*x.lo

theorem over_eq {x : I} (hx : ok x=true) {d : ℕ} (hd : 0 < d) :
    overNat x d = ⟨x.lo/d,ceilDiv x.hi d⟩ := by
  simp only [overNat,hx,decide_eq_true hd,Bool.true_and,if_true]

theorem add_eq {x y : I} (hx : ok x=true) (hy : ok y=true) :
    add x y = ⟨x.lo+y.lo,x.hi+y.hi⟩ := by
  simp only [add,hx,hy,Bool.true_and,if_true]

theorem MeshDomain.next_repr {m n j : ℕ} (D : MeshDomain m n j) (h : ℕ) :
    let a := 8*m*h
    let e := 4*m*n
    let d := meshDen m h
    let x := meshValue m n j h
    meshValue m n j (h+1) =
    ⟨⟨(difLo x.re a e + j*x.im.lo)/d,ceilDiv (difHi x.re a e + j*x.im.hi) d⟩,
     ⟨(difLo x.im a e - j*x.re.hi)/d,ceilDiv (difHi x.im a e - j*x.re.lo) d⟩⟩ := by
  let x := meshValue m n j h
  let b := meshFactor m h n
  have R : ok x.re=true := (D.value_cap h).1.1
  have T : ok x.im=true := (D.value_cap h).2.1
  have U := ok_signed R b
  have V := ok_signed T b
  have M := I.valid_of_contains (I.contains_scale (lower_ok T) j)
  have N := I.valid_of_contains (I.contains_neg (I.contains_scale (lower_ok R) j))
  rw [meshValue,meshNext]
  dsimp only
  rw [sub,over_eq (ok_add U M) (D.den h),over_eq (ok_add V N) (D.den h),
    add_eq U M,add_eq V N]
  simp only [b,meshFactor,signed_eq _ R,signed_eq _ T]
  simp only [scale,R,T,if_true,neg,difLo,difHi,
    sub_eq_add_neg,mul_comm _ (j:ℤ)]
  rfl

theorem ceil_eq {d : ℤ} (a : ℤ) (hd : 0 < d) :
    ceilDiv a d = (a+(d-1))/d := by
  unfold ceilDiv
  have h := Int.lt_ediv_add_one_mul_self (-a) hd
  have k := Int.ediv_mul_le (-a) hd.ne'
  rw [add_mul,one_mul] at h
  apply le_antisymm
  · apply Int.le_ediv_of_mul_le hd
    rw [neg_mul]
    omega
  · apply (Int.ediv_le_iff_le_mul hd).mpr
    rw [neg_mul]
    omega

def Encoded (n : ℕ) (x : ℤ) := (n:ℤ) = x + bias640

theorem Encoded.range {n : ℕ} {x : ℤ} (h : Encoded n x) (hi : x < 2^639) : n < 2^640 := by
  have E : (bias640:ℤ) = 2^639 := by decide
  unfold Encoded at h
  omega

theorem Encoded.divide {u v d : ℕ} {x a : ℤ} (hd : 0 < d) (he : x = a/d)
    (low : -(bias640:ℤ) ≤ x)
    (eq : (u:ℤ)-v = a + (bias640:ℤ)*d) : Encoded (Nat.div (Nat.sub u v) d) x := by
  have hp : (0:ℤ) < d := by omega
  have E : ((u:ℤ)-v)/d = x + bias640 := by
    rw [eq,Int.add_mul_ediv_right _ _ hp.ne',← he]
  have h : v ≤ u := by
    by_contra g
    have := Int.ediv_neg_of_neg_of_pos (by omega : (u:ℤ)-v<0) hp
    omega
  change (↑((u-v)/d:ℕ):ℤ) = _
  rw [Int.natCast_ediv,Int.natCast_sub h]
  exact E

theorem Encoded.down {u v d : ℕ} {x a : ℤ} (hd : 0 < d) (he : x = a/d)
    (low : -(bias640:ℤ) ≤ x)
    (eq : (u:ℤ)-v = a + (bias640:ℤ)*d) : Encoded (Nat.div (Nat.sub u v) d) x :=
  divide hd he low eq

theorem Encoded.up {u v d : ℕ} {x a : ℤ} (hd : 0 < d) (he : x = ceilDiv a d)
    (low : -(bias640:ℤ) ≤ x)
    (eq : (u:ℤ)-v = a + ((d:ℤ)-1) + (bias640:ℤ)*d) :
    Encoded (Nat.div (Nat.sub u v) d) x :=
  divide hd (he.trans (ceil_eq a (by omega))) low eq

theorem bias_shift (a : ℕ) : (↑(Nat.shiftLeft a 639):ℤ) = (a:ℤ)*bias640 := by
  change (↑(a <<< 639):ℤ) = _
  rw [Nat.shiftLeft_eq,Nat.cast_mul]
  rfl

theorem sub_cast_difference (a b : ℕ) : (↑(a-b:ℕ):ℤ) - ↑(b-a:ℕ) = (a:ℤ)-b := by omega

end TrackGrams
