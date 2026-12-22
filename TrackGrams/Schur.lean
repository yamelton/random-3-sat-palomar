module
public import TrackGrams.RawSchur
import all TrackGrams.RawSchur
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open OrbitPanel (R)

private theorem vector_get {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

def Aligned {d : ℕ} (a : SquareBox d) (x : RawGram) :=
  ∀ i j : Fin d, entry a i j=(rawSquare x d i.val j.val).asI

theorem initial_alignment {u : ℕ → RawEntry} {p d : ℕ} {g : Steps}
    (h : firstSquare u p d g=true) :
    Aligned (fromTriangle d (matrixEntries u p d)) (levelAt g 0) := by
  intro i j
  have E := test_all (test_all h i.val i.isLt) j.val j.isLt
  have H := triangle_lt (max_lt i.isLt j.isLt) (show min i.val j.val ≤ max i.val j.val from min_le_max)
  simp only [entry,fromTriangle,vector_get,matrixEntries,row_get _ H]
  simp only [Bool.and_eq_true,Nat.beq_eq] at E
  let t := triangle (max i.val j.val) (min i.val j.val)
  let v := u (p*153+t)
  let x := rawSquare (levelAt g 0) d i.val j.val
  change x.l.p=v.low ∧ x.h.p=v.high at E
  change biasedPair v.low v.high=x.asI
  rw [←E.1,←E.2]
  rfl

theorem aligned_step {n : ℕ} {x y : RawGram} {floor : I} {a : SquareBox (n+1)}
    (m : Aligned a x) (h : schurOK (R.ofI floor) n x y=true) :
    below floor (entry a 0 0)=true ∧ Aligned (schurBox a (recipPos (entry a 0 0))) y := by
  obtain ⟨P,S⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · rw [m]
    rw [R.below_eq,R.ofI_eq] at P
    exact P
  intro i j
  have E := (R.same_iff _ _).mp (test_all (test_all S i.val i.isLt) j.val j.isLt)
  rw [R.sub_eq,R.mul_eq,R.mul_eq,R.reciprocal_eq] at E
  have V : entry (schurBox a (recipPos (entry a 0 0))) i j =
      sub (entry a i.succ j.succ)
        (mul (mul (entry a i.succ 0) (recipPos (entry a 0 0))) (entry a j.succ 0)) := by
    simp only [entry,schurBox,vector_get]
  rw [V,m,m,m,m]
  exact E.symm

theorem pivot_chain {d : ℕ} {g : Steps} {floor : I}
    (h : ∀ i < d, schurOK (R.ofI floor) (d-(i+1)) (levelAt g i) (levelAt g (i+1))=true)
    (n m : ℕ) (e : m+n=d) (a : SquareBox n) (p : Aligned a (levelAt g m)) :
    (pivotLoop floor n a).isSome=true := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have X := h m (by omega)
    rw [show d-(m+1)=n by omega] at X
    obtain ⟨L,Q⟩ := aligned_step p X
    obtain ⟨v,V⟩ := Option.isSome_iff_exists.mp (ih (m+1) (by omega) _ Q)
    rw [pivotLoop]
    simp only [L,guard,if_true,pure_bind,V,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem pivot_exact {k : ℕ} {f : ℕ → Frame} {u : ℕ → RawEntry} {p : ℕ} {g : Steps}
    (h : trialPivot k f u p g=true) : pivotTest k f u p=true := by
  obtain ⟨b,t⟩ := Bool.and_eq_true_iff.mp h
  exact pivot_chain (g:=g) (floor:=floorAt k) (test_all t) (f p).dim 0 (zero_add _) _
    (initial_alignment b)

end TrackGrams
