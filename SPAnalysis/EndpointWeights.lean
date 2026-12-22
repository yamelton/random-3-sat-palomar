module
public import SPAnalysis.PrintedMesh
import all SPAnalysis.PrintedMesh
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA
set_option maxRecDepth 8000

def nextGridWeight (g : I) (n j : ℕ) :=
  mul g (rat (64*n*n+j*j) (256*(n+1)*(n+2)))

/-- Modes increase by two at each update of the even or odd density table. -/
theorem next_grid_weight {g : I} (n j : ℕ) (p : 0<n ∨ 0<j)
    (hg : g.Contains (density n ((j:ℝ)/16))) :
    (nextGridWeight g n j).Contains (density (n+2) ((j:ℝ)/16)) := by
  have nz : node n ((j:ℝ)/16)≠0 := by
    intro eqn; rcases p with pn|pj
    · have h := congrArg Complex.re eqn; simp [node] at h; omega
    · have h := congrArg Complex.im eqn; simp [node] at h; omega
  rw [density_step n _ nz]
  have h := I.contains_mul hg (I.contains_rat ((64*n*n+j*j:ℕ):ℤ) ((256*(n+1)*(n+2):ℕ):ℤ) (by positivity))
  convert! h using 1; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem zero_frequency_start (good : ok (recipPos pi)=true) :
    (recipPos pi).Contains (density 2 0) ∧ (whole 2).Contains (density 1 0) := by
  have hp : 0<pi.lo := by
    by_contra! bad
    have bad' : recipPos pi=invalid := by simp [recipPos,not_lt.mpr bad]
    rw [bad'] at good; contradiction
  have hn : node 2 0=1 := by apply Complex.ext <;> norm_num [node]
  constructor
  · simpa [density,hn,Complex.Gamma_one,Nat.factorial,div_eq_mul_inv] using I.contains_recipPos I.contains_pi hp
  · simpa [density_one] using I.contains_whole 2

def coefficientTick (a : PairI) (n j h : ℕ) : PairI :=
  let z : PairI := ⟨sub (whole (h-1)) (rat n 2), neg (rat j 16)⟩
  let raw := times a z
  ⟨overNat raw.re h,overNat raw.im h⟩

theorem coefficient_tick {a : PairI} (n j h : ℕ)
    (ha : a.Contains (coefficient (node n ((j:ℝ)/16)) h)) :
    (coefficientTick a n j (h+1)).Contains (coefficient (node n ((j:ℝ)/16)) (h+1)) := by
  let c := coefficient (node n ((j:ℝ)/16)) h
  let z := (h:ℂ)-node n ((j:ℝ)/16)
  let factor : PairI := ⟨sub (whole h) (rat n 2),neg (rat j 16)⟩
  have f : factor.Contains z := by
    refine ⟨?_,?_⟩
    · simpa [factor,z,node] using I.contains_sub (I.contains_whole (h:ℤ)) (I.contains_rat n 2 (by decide))
    · simpa [factor,z,node] using I.contains_neg (I.contains_rat j 16 (by decide))
  have raw : (times a factor).Contains (c*z) := by
    refine ⟨?_,?_⟩
    · rw [Complex.mul_re]; exact I.contains_sub (I.contains_mul ha.1 f.1) (I.contains_mul ha.2 f.2)
    · rw [Complex.mul_im]; exact I.contains_add (I.contains_mul ha.1 f.2) (I.contains_mul ha.2 f.1)
  have eqn : coefficient (node n ((j:ℝ)/16)) (h+1) = (c*z)/(((h+1:ℕ):ℝ):ℂ) := by
    simp [coefficient,c,z,mul_comm]
  have step : coefficientTick a n j (h+1) =
      ⟨overNat (times a factor).re (h+1),overNat (times a factor).im (h+1)⟩ := by
    unfold coefficientTick factor
    simp only [Nat.cast_succ,add_sub_cancel_right]
  rw [eqn,step]; constructor
  · rw [Complex.div_ofReal_re]; exact I.contains_overNat raw.1 (Nat.succ_pos _)
  · rw [Complex.div_ofReal_im]; exact I.contains_overNat raw.2 (Nat.succ_pos _)

end SPA
