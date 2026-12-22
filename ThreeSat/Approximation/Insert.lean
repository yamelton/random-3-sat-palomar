module
public import ThreeSat.Approximation.Fields
import all ThreeSat.Approximation.Fields
@[expose] public section


/-! Insert a single message at a distinguished child position. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open Stability Path Function

theorem down_insert (p : Pair) (x : Msg) :
    U (inserted p.swap x).swap = dec (U p) x := by
  change (1-x.val)*p.1.val*(1-p.2.val) /
      Stability.norm (inserted p.swap x).2 (inserted p.swap x).1 = _
  rw [norm_comm,norm_insert,norm_comm]
  change _ / (Stability.norm p.1 p.2 * (1-U p*x.val)) = U p*(1-x.val)/(1-U p*x.val)
  rw [← div_div]
  unfold U root
  ring

theorem field_input (v : Focus) {i : ℕ} (hi : i ∈ v.rest) (p : Rates) (x : Rate) (d : Bool) :
    (field v (update p i x) d).val =
    (if v.board.sign i = d then 1-x.val else 1)*(fieldOn v (v.rest.erase i) p d).val := by
  simp only [field,fieldOn,Survey.absent]
  rw [← mul_prod_erase _ _ hi]
  apply congrArg₂ (· * ·)
  · simp [Survey.val]
  exact prod_congr rfl fun j hj => by simp only [Survey.val,update_of_ne (mem_erase.mp hj).1]

def addAt (p : Pair) (b : Bool) (x : Msg) := if b then lowerMsg p x else raiseMsg p x

theorem add_send (v : Focus) {i : ℕ} (hi : i ∈ v.rest) (p : Rates) (x : Rate) :
    send true v (update p i x) =
    addAt (background (v,i) p) (equalSign (v,i)) x := by
  let a := background (v,i) p
  apply Subtype.ext
  by_cases he : v.board.sign i = same v
  · have hh : v.board.sign i ≠ !same v := by rw [he]; simp
    rw [addAt,if_pos (by simp [equalSign,he])]
    refine Eq.trans ?_ (down_insert a x)
    change root _ _ = root ((1-x.val) * a.1.val) a.2.val
    simp only [factors]
    rw [field_input v hi,field_input v hi,if_pos he,if_neg hh,one_mul]
    rfl
  · have hh : v.board.sign i = !same v := by
      revert he; cases v.board.sign i <;> cases same v <;> simp
    rw [addAt,if_neg (by simp [equalSign,he])]
    refine Eq.trans ?_ (u_insert a x)
    change root _ _ = root a.1.val ((1-x.val) * a.2.val)
    simp only [factors]
    rw [field_input v hi,field_input v hi,if_neg he,if_pos hh,one_mul]
    rfl

theorem background_same (d k i : ℕ) (hne : i ≠ k) (s : Row Bool) (b : Bool) (p : Rates) :
    background (node d k (update s i b),i) p = background (node d k s,i) p := by
  simp only [background,fieldsOn,Degree.rest,Degree.node,Focus.rest,Board.ports,same,update_of_ne hne.symm]
  apply Prod.ext <;> apply Subtype.ext <;> simp only [fieldOn,Survey.absent] <;> apply prod_congr rfl <;>
    intro j hj <;> simp only [update_of_ne (mem_erase.mp hj).1]

end ThreeSat.Approximation
