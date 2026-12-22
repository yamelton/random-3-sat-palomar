module
public import ThreeSat.Scale.Uniform
import all ThreeSat.Scale.Uniform
public import ThreeSat.Matching.Limits
import all ThreeSat.Matching.Limits
@[expose] public section


/-!
Preserve an extra rate under the finite rational operations in the
deletion probabilities. We use a logarithmic multiplier in the application.
-/

open Filter Finset ThreeSat.Discrete Real
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale

variable {α β ι : Type*} {l : Filter α} {L : α → ℝ} {a b : ℝ} {u v : α → ℝ}

/-- Convergence also after multiplying the error by L. -/
structure Near (l : Filter α) (L u : α → ℝ) (a : ℝ) : Prop where
  lim : Tendsto u l (𝓝 a)
  rate : Tendsto (fun n => L n * (u n - a)) l (𝓝 0)

namespace Near

theorem const (a : ℝ) : Near l L (fun _ => a) a :=
  ⟨tendsto_const_nhds,by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))⟩

theorem comp {k : Filter β} {f : β → α} (hu : Near l L u a) (hf : Tendsto f k l) :
    Near k (L ∘ f) (u ∘ f) a :=
  ⟨hu.lim.comp hf,hu.rate.comp hf⟩

theorem cong (hu : Near l L u a) (he : u =ᶠ[l] v) :
    Near l L v a :=
  ⟨hu.lim.congr' he,hu.rate.congr' (by filter_upwards [he] with n hn; rw [hn])⟩

theorem add (hu : Near l L u a) (hv : Near l L v b) :
    Near l L (fun x => u x + v x) (a+b) := by
  refine ⟨hu.lim.add hv.lim,?_⟩
  have H := hu.rate.add hv.rate
  rw [zero_add] at H
  exact H.congr fun x => by ring

theorem sub (hu : Near l L u a) (hv : Near l L v b) :
    Near l L (fun x => u x - v x) (a-b) := by
  refine ⟨hu.lim.sub hv.lim,?_⟩
  have H := hu.rate.sub hv.rate
  rw [sub_zero] at H
  exact H.congr fun x => by ring

theorem mul (hu : Near l L u a) (hv : Near l L v b) :
    Near l L (fun x => u x * v x) (a*b) := by
  refine ⟨hu.lim.mul hv.lim,?_⟩
  have H := (hu.rate.mul hv.lim).add (hv.rate.const_mul a)
  rw [zero_mul,mul_zero,zero_add] at H
  exact H.congr fun x => by ring

theorem div (hu : Near l L u a) (hv : Near l L v b) (hb : b ≠ 0) :
    Near l L (fun x => u x / v x) (a/b) := by
  refine ⟨hu.lim.div hv.lim hb,?_⟩
  have H := ((hu.rate.mul_const b).sub (hv.rate.mul_const a)).div (hv.lim.mul_const b)
    (mul_ne_zero hb hb)
  rw [zero_mul,zero_mul,sub_zero,zero_div] at H
  refine H.congr' ?_
  filter_upwards [hv.lim.eventually_ne hb] with x hx
  simp only [Pi.div_apply]
  field_simp
  ring

theorem sum {u : ι → α → ℝ} {a : ι → ℝ} (s : Finset ι)
    (hu : ∀ i ∈ s, Near l L (u i) (a i)) :
    Near l L (fun x => ∑ i ∈ s, u i x) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (l := l) (L := L) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self _ _)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem prod {u : ι → α → ℝ} {a : ι → ℝ} (s : Finset ι)
    (hu : ∀ i ∈ s, Near l L (u i) (a i)) :
    Near l L (fun x => ∏ i ∈ s, u i x) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (const (l := l) (L := L) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hu i (mem_insert_self _ _)).mul (ih fun j hj => hu j (mem_insert_of_mem hj))

end Near

end ThreeSat.Scale
