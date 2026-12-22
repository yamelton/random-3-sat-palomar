module
public import TrackStability.Evaluator
import all TrackStability.Evaluator
@[expose] public section


/-!
Run the adaptive checker with natural coordinates. A successful internal
cell closes the subtree. A successful check of the four children also
suffices, so subtrees may be verified separately and joined.
-/
namespace TrackStability

open ThreeSat.Numeric ThreeSat.Stability

abbrev Verifier := ℕ → ℕ → ℕ → Bool
def b := 2097152
def half (n : ℕ) := 2^n*b

def sweep (f : Verifier) : ℕ → ℕ → ℕ → Bool
  | 0,i,j => f i j b
  | n+1,i,j =>
    let w := half n
    f i j (2*w) ||
      (sweep f n (i-w) (j-w) && sweep f n (i-w) (j+w) &&
       sweep f n (i+w) (j-w) && sweep f n (i+w) (j+w))

theorem join (f : Verifier) (n i j : ℕ)
    (ll : sweep f n (i-half n) (j-half n) = true)
    (lr : sweep f n (i-half n) (j+half n) = true)
    (rl : sweep f n (i+half n) (j-half n) = true)
    (rr : sweep f n (i+half n) (j+half n) = true) :
    sweep f (n+1) i j = true := by
  simp only [sweep,ll,lr,rl,rr,Bool.and_self,Bool.or_true]

theorem half_succ (n : ℕ) : half (n+1) = 2*half n := by
  rw [half,half,pow_succ',mul_assoc]

theorem half_cast (n : ℕ) : (half n:ℤ) = 2^n*b := by
  simp only [half,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]

theorem sweep_eq (row n i j : ℕ) (hi : half n ≤ i) (hj : half n ≤ j) :
    sweep (live row) n i j = true ↔ cells (subject row) b n i j = true := by
  induction n generalizing i j with
  | zero => exact live_at row i j b
  | succ n ih =>
    rw [half_succ] at hi hj
    have him : half n ≤ i-half n := by omega
    have hip : half n ≤ i+half n := by omega
    have hjm : half n ≤ j-half n := by omega
    have hjp : half n ≤ j+half n := by omega
    simp only [sweep,cells,Bool.or_eq_true,Bool.and_eq_true,live_at,
      ih _ _ him hjm,ih _ _ him hjp,ih _ _ hip hjm,ih _ _ hip hjp,
      Int.natCast_sub (show half n ≤ i by omega),Int.natCast_sub (show half n ≤ j by omega),
      Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,half_cast]

def passed (row : ℕ) := square (subject row) 14

theorem sufficient (row : ℕ) (f : Verifier) (eq : f = live row)
    (h : sweep f 14 34359738368 34359738368 = true) :
    passed row = true := by
  subst f
  simp only [passed,square,Bool.and_eq_true]
  refine ⟨by decide,?_⟩
  exact (sweep_eq row 14 34359738368 34359738368 (by decide) (by decide)).mp h

def Checked (start n : ℕ) := ∀ j < n, passed (start+j) = true

theorem initial (start : ℕ) : Checked start 0 :=
  fun _ hj => (Nat.not_lt_zero _ hj).elim

theorem next (start n : ℕ) (h : Checked start n) (e : passed (start+n) = true) :
    Checked start (n+1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|rfl
  · exact h j hl
  · exact e

theorem finishI (h : Checked 0 50) :
    decide ((List.range 50).all Check.testI = true) = true := by
  apply decide_eq_true
  refine List.all_eq_true.mpr (fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  have he := h j hj'
  rw [Nat.zero_add,passed,subject,if_pos hj'] at he
  exact he

theorem finishJ (h : Checked 50 8) :
    decide ((List.range 8).all Check.testJ = true) = true := by
  apply decide_eq_true
  refine List.all_eq_true.mpr (fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  have he := h j hj'
  rw [passed,subject,if_neg (by omega),show 50+j-50 = j by omega] at he
  exact he

end TrackStability
