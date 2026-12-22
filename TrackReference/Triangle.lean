module
public import TrackReference.Grid
import all TrackReference.Grid
@[expose] public section


/-! The two atom indices enter the mark formula symmetrically.
Retain the diagonal and one strict triangle, using the additivity
of each routed moment digit to account for the reflected triangle. -/

namespace TrackReference.Triangle
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

abbrev Atom := ℕ × ℕ
def point (p q : Atom) : Point :=
  (square - (p.1:ℤ)*q.1,(p.2:ℤ)*q.2*2^20)
def scaled (s : ℤ) (L : Rule) : Rule :=
  L.map fun p => (s*p.1,p.2)
def side (p : Atom) (L : Atoms) := L.map (point p)
def full (L R : Atoms) : Rule := L.flatMap (fun p => side p R)
def diag (L : Atoms) : Rule := L.map (fun p => point p p)
def upper : Atoms → Rule
  | [] => []
  | p :: L => side p L ++ upper L

theorem point_comm (p q : Atom) : point p q = point q p := by
  unfold point
  rw [mul_comm (p.1:ℤ) (q.1:ℤ),mul_comm (p.2:ℤ) (q.2:ℤ)]

def weight (D : ℤ) (n k : ℕ) (s : ℤ) (i : ℕ) (L : Rule) :=
  Cell.get D n k (scaled s L) i

variable (D : ℤ) (n k : ℕ) (s : ℤ) (i : ℕ)

theorem weight_add (L R : Rule) :
    weight D n k s i (L++R) = weight D n k s i L + weight D n k s i R := by
  rw [weight,scaled,List.map_append,Cell.sum_append]
  rfl

theorem weight_cons (x : Point) (L : Rule) :
    weight D n k s i (x::L) = weight D n k s i [x] + weight D n k s i L := by
  exact weight_add D n k s i [x] L

theorem full_left (p : Atom) (L R : Atoms) :
    full (p::L) R = side p R ++ full L R := rfl
theorem side_cons (p q : Atom) (L : Atoms) :
    side p (q::L) = point p q :: side p L := rfl

theorem full_right (p : Atom) (L R : Atoms) :
    weight D n k s i (full L (p::R)) =
      weight D n k s i (side p L) + weight D n k s i (full L R) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [full_left,full_left q L R,weight_add,ih,side_cons,side_cons,weight_cons,
      weight_cons (x := point p q),weight_add,point_comm q p]
    omega

theorem weight_split (L : Atoms) :
    weight D n k s i (full L L) =
      weight D n k s i (diag L) +
      (weight D n k s i (upper L)+weight D n k s i (upper L)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [full_left,weight_add,full_right,side_cons,weight_cons,ih,
      show diag (p::L) = point p p::diag L from rfl,weight_cons (L := diag L),upper,weight_add]
    omega

def twice (a b : List ℕ) := List.zipWith Nat.add a (List.zipWith Nat.add b b)

theorem raw_split (L : Atoms) :
    Cell.summary D n k (raw L s) =
      twice (Cell.summary D n k (scaled s (diag L))) (Cell.summary D n k (scaled s (upper L))) := by
  rw [twice,← Cell.summary_append,← Cell.summary_append]
  apply congrArg (Cell.collect (k+1))
  funext j
  rw [Cell.sum_append,Cell.sum_append]
  exact weight_split D n k s j L

end TrackReference.Triangle
