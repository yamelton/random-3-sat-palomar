module
public import ThreeSat.Law.Additive
import all ThreeSat.Law.Additive
public import ThreeSat.Channel.Expand
import all ThreeSat.Channel.Expand
public import ThreeSat.Encode.Criterion
import all ThreeSat.Encode.Criterion
@[expose] public section


/-!
The local data have fixed ambient types. Every probability law is
finitely supported. An edge always lists the variable side first.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

structure Board where
  n : ℕ
  sign : ℕ → Bool
  deriving Inhabited

def Board.ports (a : Board) := range a.n

structure Focus where
  board : Board
  root : ℕ
  deriving Inhabited

def Focus.rest (v : Focus) := v.board.ports.erase v.root
def Focus.turn (v : Focus) (i : ℕ) : Focus := ⟨v.board,i⟩
def Focus.fits (v : Focus) := v.root ∈ v.board.ports

theorem Focus.fits_at {v : Focus} {i : ℕ} (h : i ∈ v.rest) :
    (v.turn i).fits := (mem_erase.mp h).2
theorem Focus.other {v : Focus} {i : ℕ} (h : i ∈ v.rest) :
    i ≠ v.root := (mem_erase.mp h).1
theorem Focus.returning {v : Focus} {i : ℕ} (h : v.fits) (hi : i ∈ v.rest) :
    v.root ∈ (v.turn i).rest := mem_erase.mpr ⟨(Focus.other hi).symm,h⟩

abbrev Row (Ω : Type) := ℕ → Ω
def iid {Ω : Type} [Inhabited Ω] (s : Finset ℕ) (μ : Law Ω) :=
  Law.batch s (fun _ => μ)

inductive Hist
  | empty
  | node (v : Focus) (t : ℕ → Hist)

instance : Inhabited Hist := ⟨.empty⟩

def Hist.cut : ℕ → Hist → Hist
  | 0, _ => .empty
  | _+1, .empty => .empty
  | n+1, .node v t => .node v (fun j => cut n (t j))

@[simp] theorem Hist.cut_default (n : ℕ) : Hist.cut n default = default := by
  cases n <;> rfl
@[simp] theorem Hist.cut_zero (x : Hist) : Hist.cut 0 x = .empty := by cases x <;> rfl

theorem Hist.cut_cut {m n : ℕ} (h : m ≤ n) (x : Hist) :
    Hist.cut m (Hist.cut n x) = Hist.cut m x := by
  induction m generalizing n x with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases x with
      | empty => rfl
      | node => simp only [Hist.cut,ih (Nat.le_of_succ_le_succ h)]

def branch (n : ℕ) (v : Focus) (t : Row Hist) :=
  Hist.cut n (.node v (Law.trim v.rest t))

theorem branch_succ (n : ℕ) (v : Focus) (t : Row Hist) :
    branch (n+1) v t = Hist.node v (Law.trim v.rest (fun i => (t i).cut n)) := by
  simp only [branch,Hist.cut]
  congr 1
  funext i
  by_cases hi : i ∈ v.rest
  · rw [Law.trim_val _ hi,Law.trim_val _ hi]
  · rw [Law.trim_out _ hi,Hist.cut_default,Law.trim_out _ hi]

theorem restrict_branch {m n : ℕ} (h : m ≤ n) (v : Focus) (t : Row Hist) :
    (branch n v t).cut m = branch m v t := Hist.cut_cut h _

theorem skip_branch (n : ℕ) (v : Focus) (t : Row Hist) (x : Hist) :
    branch n v (Function.update t v.root x) = branch n v t := by
  rw [branch,Focus.rest,Law.trim_erase_update]
  rfl

abbrev Key := Hist × Hist

def orient (b : Bool) (x y : Hist) : Key := if b then (x,y) else (y,x)
def atSide (b : Bool) (k : Key) := if b then k.1 else k.2

@[simp] theorem orient_flip (b : Bool) (x y : Hist) :
    orient (!b) x y = orient b y x := by cases b <;> rfl
@[simp] theorem inside (b : Bool) (x y : Hist) :
    atSide b (orient b x y) = x := by cases b <;> rfl
@[simp] theorem outside (b : Bool) (x y : Hist) :
    atSide (!b) (orient b x y) = y := by cases b <;> rfl
@[simp] theorem reorient (b : Bool) (x : Key) :
    orient b (atSide b x) (atSide (!b) x) = x := by cases b <;> rfl

inductive State
  | A | B | C
  deriving DecidableEq

instance : Fintype State where
  elems := {.A, .B, .C}
  complete c := by cases c <;> simp

instance : Inhabited State := ⟨.C⟩

abbrev Tag := Key × State
abbrev Star := Board × Row Hist
abbrev Configuration := Row State
abbrev Label := Star × Configuration

def key (n : ℕ) (b : Bool) (a : Star) (j : ℕ) : Key :=
  orient b (branch n ⟨a.1,j⟩ a.2) (a.2 j)
def tag (n : ℕ) (b : Bool) (x : Label) (j : ℕ) : Tag :=
  (key n b x.1 j,x.2 j)

end ThreeSat.Network

