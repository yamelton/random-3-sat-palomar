module
public import TrackGrams.RawAverage
import all TrackGrams.RawAverage
public import TrackGrams.CellBound
import all TrackGrams.CellBound
public import TrackGrams.Flatten
import all TrackGrams.Flatten
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def RawPoly.coeffs (p : RawPoly) : ℕ → Box
  | 0 => #[]
  | i+1 => #[p.get i] ++ p.coeffs i

theorem RawPoly.size (p : RawPoly) (n : ℕ) : (p.coeffs n).size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [RawPoly.coeffs,ih,add_comm]

theorem RawPoly.coeff_get (p : RawPoly) {n j : ℕ} (h : j < n) :
    (p.coeffs n)[j]! = p.get (n-(j+1)) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [RawPoly.coeffs]
    cases j with
    | zero =>
      rw [get_append_left (by simp),Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      simp
    | succ j =>
      rw [get_append_right (by simp) (by simp [p.size]; omega)]
      simp only [List.size_toArray,List.length_cons,List.length_nil,zero_add,Nat.add_sub_cancel,
        Nat.succ_sub_succ_eq_sub]
      exact ih (by omega)

theorem RawPoly.correct {p : RawPoly} {c : Box} (h : p.test c=true) :
    c = p.coeffs p.len ∧ ∀ i < p.len, ok (p.get i)=true := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  have E : c.size=p.len := of_decide_eq_true s
  have A (i : ℕ) (hi : i < p.len) :
      c[p.len-(i+1)]! = p.get i ∧ ok (p.get i)=true := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t i (List.mem_range.mpr hi))
    obtain ⟨l,u⟩ := of_decide_eq_true y
    have H := ibox_eq l u
    exact ⟨H,H ▸ x⟩
  refine ⟨arr_eq (E.trans (p.size _).symm) ?_,fun i h => (A i h).2⟩
  intro j hj
  rw [p.coeff_get (hj.trans_eq E)]
  have B := (A (p.len-(j+1)) (by omega)).1
  rwa [show p.len-(p.len-(j+1)+1)=j by omega] at B

theorem poly_literal {f : ℕ → RawPoly} (H : Table.Valid RawPoly polyTest 0 136 f)
    {n r : ℕ} (hn : n < 8) (hr : r < 17) :
    let p := f (17*n+r)
    coeffAt n r = p.coeffs p.len ∧ ∀ i < p.len, ok (p.get i)=true := by
  have P := H (17*n+r) (Nat.zero_le _) (by omega)
  rw [polyTest,show (17*n+r)/17=n by omega,show (17*n+r)%17=r by omega] at P
  exact RawPoly.correct P

theorem primitive_cons (x t : I) (c : Box) :
    primitive (#[x] ++ c) t = mul t (add x (primitive c t)) := by
  simp [primitive,Array.foldr_append]

theorem mesh_rat (j : ℕ) : rat j mesh = point ((j:ℤ)*(unit/64)) := by
  have E : unit = unit/64*64 := by decide
  simp only [rat,if_pos (by decide : (0:ℤ)<mesh),mesh,Nat.cast_ofNat,point,ceilDiv,if_pos (by decide : (64:ℤ)>0)]
  have F : (j:ℤ)*unit=j*(unit/64)*64 := by rw [mul_assoc,← E]
  rw [F,←neg_mul,Int.mul_ediv_cancel _ (by decide : (64:ℤ) ≠ 0),
    Int.mul_ediv_cancel _ (by decide : (64:ℤ) ≠ 0),neg_neg]

theorem mesh_ok (j : ℕ) : ok (rat j mesh)=true := by rw [mesh_rat]; exact point_ok _

theorem mesh_mul (j : ℕ) {x : I} (h : ok x=true) :
    mul (rat j mesh) x = ⟨(j:ℤ)*x.lo/64,ceilDiv (j*x.hi) 64⟩ := by
  have E : unit = 64*(unit/64) := by decide
  have M : 0 < unit/64 := by decide
  have F (z : ℤ) : (j:ℤ)*(unit/64)*z/unit=j*z/64 := by
    rw [mul_right_comm]
    exact (congrArg (fun q => (j:ℤ)*z*(unit/64)/q) E).trans (Int.mul_ediv_mul_of_pos_left _ _ M)
  have V : 0 ≤ (point ((j:ℤ)*(unit/64))).lo := mul_nonneg (by omega) M.le
  rw [mesh_rat]
  simp only [mul,h,point_ok,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,ge_iff_le,V,if_true]
  split_ifs <;> simp only [point,F,ceilDiv,←mul_neg]

end TrackGrams
