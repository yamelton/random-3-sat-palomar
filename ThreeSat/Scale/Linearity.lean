module
public import ThreeSat.Scale.Step
import all ThreeSat.Scale.Step
@[expose] public section


/-!
Quantitative linearization of the finite increments. Each row has an
arbitrary signed weight k. Its first coordinate may be a vertex count.
The rest only needs a local bound on single-edge increments.
-/

open Finset ThreeSat.Discrete Real
open ThreeSat.Matching (unitCount)
open scoped Classical
noncomputable section

namespace ThreeSat.Scale

variable {ι W : Type*} [Fintype ι]
    {P : Law (Vec ι)} {k h : Vec ι → ℝ} {M L r c : ℝ} {G : Vec ι → Prop}
    {i : ι} {d : Vec ι}

def fee (P : Law (Vec ι)) (G : Vec ι → Prop) (k : Vec ι → ℝ) (c M L r : ℝ) :=
  2*L*(P.E (fun x => |k x-c|) + |c| * r) + M * P.mass (fun x => ¬G x)

structure Regular (P : Law (Vec ι)) (G : Vec ι → Prop) (k h : Vec ι → ℝ) (i : ι)
    (d : Vec ι) (M L r : ℝ) : Prop where
  Lpos : 0 ≤ L
  stable : ∀ u, u ≤ d → P.tv (P.map (move (inc i u))) ≤ r
  localBound : ∀ u, u ≤ d → ∀ j, 0 < d j → ∀ x, 0 < P.atom x → G x →
    |Δ j h x| ≤ L ∧ |Δ j h (move (inc i u) x)| ≤ L
  globalBound : ∀ u, u ≤ d → ∀ j, 0 < d j → ∀ x, 0 < P.atom x →
    |k x * (Δ j h (move (inc i u) x) - Δ j h x)| ≤ M

omit [Fintype ι] in
theorem Regular.restrict (H : Regular P G k h i d M L r) {u : Vec ι} (hu : u ≤ d) :
    Regular P G k h i u M L r :=
  ⟨H.Lpos,fun v hv => H.stable v (le_trans hv hu),
    fun v hv j hj => H.localBound v (le_trans hv hu) j (hj.trans_le (hu j)),
    fun v hv j hj => H.globalBound v (le_trans hv hu) j (hj.trans_le (hu j))⟩

theorem Regular.bound (H : Regular P G k h i d M L r) (c : ℝ) :
    |P.E (fun x => k x * err h i d x)| ≤ length d * fee P G k c M L r := by
  refine @WellFounded.induction (Vec ι) (fun u d => length u < length d)
    (measure length).wf (fun u => Regular P G k h i u M L r →
      |P.E (fun x => k x * err h i u x)| ≤ length u * fee P G k c M L r) d ?_ H
  intro u ih hu
  by_cases hz : length u = 0
  · rw [hz,length_zero.mp hz]
    simp [err_zero]
  obtain ⟨j,v,rfl⟩ := split_step hz
  have hv : v ≤ inc j v := le_self_add
  have hj : 0 < inc j v j := by simp
  have h₀ := ih v (by dsimp only; rw [length_inc]; omega) (hu.restrict hv)
  have he := trimmed_shift hu.Lpos (hu.stable v hv) (hu.localBound v hv j hj)
    (hu.globalBound v hv j hj) c
  simp only [err_succ,mul_add,Law.E_add,length_inc,Nat.cast_succ,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add h₀ he)

variable [Fintype W]

def bundle (k : W → Vec ι → ℝ) (p : W → ι) (d : W → Vec ι) (h : Vec ι → ℝ) (x : Vec ι) :=
  ∑ w, k w x * price h (p w) (d w) x

def balanced (k : W → Vec ι → ℝ) (p : W → ι) (d : W → Vec ι) (x : Vec ι) :=
  ∀ j, ∑ w, k w x * ((inc (p w) (d w) j):ℝ) = x j

theorem regroup {k : W → Vec ι → ℝ} {p : W → ι} {d : W → Vec ι}
    {x : Vec ι} (H : balanced k p d x) (h : Vec ι → ℝ) :
    ∑ w, k w x * linear h (p w) (d w) x = generator h x := by
  simp only [linear,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,H]
  rfl

theorem approximation {k : W → Vec ι → ℝ} {p : W → ι} {d : W → Vec ι}
    (H : ∀ w, Regular P G (k w) h (p w) (d w) M L r)
    (c : W → ℝ) (B : ∀ x, 0 < P.atom x → balanced k p d x) :
    |P.E (generator h) - P.E (bundle k p d h)| ≤
      ∑ w, length (d w) * fee P G (k w) (c w) M L r := by
  have he : P.E (bundle k p d h) - P.E (generator h) =
      ∑ w, P.E (fun x => k w x * err h (p w) (d w) x) := by
    rw [← Law.E_sub,← Law.E_sum]
    apply P.E_congr_pos
    intro x hx
    rw [← regroup (B x hx)]
    simp only [err,mul_sub,sum_sub_distrib,bundle]
  rw [abs_sub_comm,he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => (H w).bound (c w))

end ThreeSat.Scale
