module
public import TrackBatch.WideCheck
import all TrackBatch.WideCheck
@[expose] public section


namespace TrackBatch.Wide
open Packets

theorem joinGrid (a c : Bool) (x y : Source)
    (hx : testGrid a c x = true) (hy : testGrid a c y = true) :
    testGrid a c (x++y) = true := by
  rw [testGrid] at hx hy ⊢
  rw [List.all_append,hx,hy]; rfl

theorem joinPacks (a b : Bool) (m : Nat) (x y : Source) (v w : List Pack)
    (hx : testPacks a b m x v = true) (hy : testPacks a b m y w = true) :
    testPacks a b m (x++y) (v++w) = true := by
  simp only [testPacks,Bool.and_eq_true,Nat.beq_eq] at hx hy ⊢
  rw [List.length_append,List.length_append,hx.1,hy.1,List.zip_append hx.1,
      List.all_append,hx.2,hy.2]
  exact ⟨rfl,rfl⟩

end TrackBatch.Wide
