module
public import ThreeSat.Stencil.Identity
import all ThreeSat.Stencil.Identity
public import Mathlib.LinearAlgebra.Lagrange
@[expose] public section


/-! The integer interpolation stencil is a scaled Lagrange basis.
Identify every table entry with a polynomial coefficient instead of
computing the full Vandermonde product. -/
namespace K3Stencil
open ThreeSat.Stencil Finset Polynomial
noncomputable section

def Encodes (xs : Array ℤ) (p : ℤ[X]) := ∀ n : ℕ, p.coeff n = xs.getD n 0

def factor (i j : ℕ) : ℤ[X] := if i=j then 1 else X-C (point j)

def leading (i : ℕ) : ℤ :=
  let v := fac 63 / (fac i * fac (63-i))
  if i%2 = 1 then v else -v

def basis (i : ℕ) := C (leading i) * ∏ j ∈ range size, factor i j

theorem read {α : Type} (x : Array α) (d : α) {j : ℕ} (hj : j < x.size) :
    x.getD j d = x[j] := by
  rw [Array.getD,dif_pos hj]
  rfl

theorem missing {α : Type} (x : Array α) (d : α) {j : ℕ} (hj : x.size ≤ j) :
    x.getD j d = d := by
  rw [Array.getD,dif_neg (not_lt.mpr hj)]

theorem begin_row (a : ℤ) : Encodes #[a] (C a) := by
  intro n
  cases n with
  | zero => rw [coeff_C_zero,read _ _ (by simp)]; rfl
  | succ n => rw [coeff_C,if_neg (Nat.succ_ne_zero _),missing _ _ (by simp)]

theorem step_row {a : Array ℤ} {p : ℤ[X]} (h : Encodes a p) (z : ℤ) :
    Encodes (multiply a z) ((X-C z)*p) := by
  intro n
  have he : (multiply a z).size = a.size+1 := by simp [multiply]
  rw [sub_mul,coeff_sub,coeff_C_mul]
  by_cases hn : n < (multiply a z).size
  · rw [read _ _ hn]
    unfold multiply
    erw [Array.getElem_ofFn]
    cases n with
    | zero => simp [h 0]
    | succ n => simp [coeff_X_mul,h n,h (n+1)]
  rw [missing _ _ (le_of_not_gt hn)]
  rw [he] at hn
  cases n with
  | zero => omega
  | succ n =>
    rw [coeff_X_mul,h,h,missing _ _ (by omega),missing _ _ (by omega),mul_zero,sub_zero]

def update (i : ℕ) (a : Array ℤ) (j : ℕ) :=
  if i=j then a else multiply a (point j)

theorem run (i n : ℕ) :
    Encodes ((List.range n).foldl (update i) #[leading i])
      (C (leading i) * ∏ j ∈ range n, factor i j) := by
  induction n with
  | zero => simpa using begin_row (leading i)
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,prod_range_succ]
    by_cases h : i=n
    · simpa only [update,if_pos h,factor,mul_one] using ih
    simp only [update,if_neg h,factor]
    rw [← mul_assoc,mul_comm _ (X-C (point n))]
    exact step_row ih _

theorem encoded (i : ℕ) : Encodes (make i) (basis i) := run i size

theorem coefficient {i : ℕ} (hi : i < size) (n : ℕ) :
    (basis i).coeff n = entry i n := by
  rw [encoded i n,entry,read _ _ (show i < table.size by simp [table,hi])]
  unfold table
  rw [Array.getElem_map,Array.getElem_range]

theorem fac_eq (n : ℕ) : fac n = (n.factorial:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem leading_eq {i : ℕ} (hi : i ≤ 63) :
    leading i = (-1)^(63-i) * (Nat.choose 63 i:ℤ) := by
  rw [leading,Nat.choose_eq_factorial_div_factorial hi,Int.natCast_ediv,Nat.cast_mul]
  simp only [fac_eq]
  by_cases h : i%2=1
  · rw [if_pos h,(show Even (63-i) from Nat.even_iff.mpr (by omega)).neg_one_pow,one_mul]
  · rw [if_neg h,(show Odd (63-i) from Nat.odd_iff.mpr (by omega)).neg_one_pow,neg_one_mul]

end
end K3Stencil
