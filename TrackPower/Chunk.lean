module
public import TrackPower.Matrix
import all TrackPower.Matrix
@[expose] public section


namespace TrackPower.Moment
open ThreeSat Packet Reference
variable {α β : Type}

def part (f : α → β) (v : List α) (a k : ℕ) := ((v.drop a).take k).map f
def Consistent (f : α → β) (v : List α) (n : ℕ) (t : List β) :=
  (v.take n).map f = t

theorem start (f : α → β) (v : List α) : Consistent f v 0 [] := by
  simp [Consistent]

theorem extend (f : α → β) (v : List α) (a k : ℕ) (u w : List β)
    (h : Consistent f v a u) (e : part f v a k = w) :
    Consistent f v (a+k) (u++w) := by
  unfold Consistent at *
  rw [← h,← e,part,← List.map_append,List.take_add]

theorem close (f : α → β) (v : List α) (n : ℕ) (u : List β)
    (h : Consistent f v n u) (he : v.length = n) : v.map f = u := by
  subst n
  simpa only [Consistent,List.take_length] using h

def cf := column atoms
def rf (m : Mark) := row atoms m.degree

theorem encoded (x y : List Vector) (p : List Ends) (t : List (List Ends))
    (h₁ : right.toList.map cf = x)
    (h₂ : left.toList.map rf = y)
    (h₃ : line x pole = p)
    (h₄ : y.map (line x) = t) :
    Prior.initial = restore p t := by
  rw [initial_eq,show cols = x from h₁,show rows = y from h₂,h₃,h₄]

end TrackPower.Moment

