module
public import ThreeSat.Encode.Multinomial
import all ThreeSat.Encode.Multinomial
@[expose] public section


/-! Continuum parameters of a finite template. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {T : Template}


theorem aggregate_sum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ) (p : ι → ℝ)
    (g : κ → ℝ) :
    ∑ k, aggregate f p k * g k = ∑ i, p i * g (f i) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun i _ => mem_univ _)
    (fun i => p i * g (f i))]
  refine sum_congr rfl fun k _ => ?_
  rw [aggregate,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem total_aggregate {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ) (p : ι → ℝ) :
    ∑ k, aggregate f p k = ∑ i, p i := by
  simpa only [mul_one] using aggregate_sum f p fun _ => 1

def variableMass (T : Template) := ∑ a, T.L.mass a
def clauseMass (T : Template) := ∑ a, T.R.mass a
def wireMass (T : Template) := ∑ i, T.P.mass i

theorem var_pos (T : Template) : 0 < variableMass T :=
  sum_pos (fun i _ => T.L.pos i) univ_nonempty
theorem cl_pos (T : Template) : 0 < clauseMass T :=
  sum_pos (fun i _ => T.R.pos i) univ_nonempty
theorem wire_pos (T : Template) : 0 < wireMass T :=
  sum_pos (fun i _ => T.P.pos i) univ_nonempty

theorem freq {P : Palette} (L : Face P) :
    ∑ a, L.mass a * L.S.width a = ∑ i, P.mass i := by
  rw [Face.mass,aggregate_sum,Palette.mass,total_aggregate]
  conv_rhs => arg 2; ext i; rw [← L.balance i]
  rw [sum_comm]
  simp only [← mul_sum,Side.row,← Nat.cast_sum,total_hist,card_range]

namespace Format
variable (F : Format T)

theorem volume :
    ∑ a, T.L.mass a * F.D.width a = wireMass T := freq T.L

include F in
theorem clause_volume : clauseMass T * 3 = wireMass T := by
  simpa only [F.three,← sum_mul,Nat.cast_ofNat,clauseMass,wireMass] using freq T.R

def endMass := ∑ a, T.L.mass a * (if F.terminal a then 1 else 0 : ℕ)
def orderMass (T : Template) := ∑ a, T.L.mass a * log ((T.L.S.width a).factorial:ℝ)
def shape (T : Template) := massH T.L.mass + massH T.R.mass - massH T.P.mass
def surplus (T : Template) := wireMass T *
  (1 + log (variableMass T * 2) - log (wireMass T)) + orderMass T - shape T
def cost (a : ℝ) := surplus T + (variableMass T * blank a + F.endMass * written a Unit)
def overhead (T : Template) (b : ℝ) :=
  variableMass T * blank b + clauseMass T * 3 * blank b

theorem surplus_eq (T : Template) : surplus T =
    (wireMass T * log (variableMass T * 2) - ∑ i, stir (T.P.mass i)) -
      (massH T.L.mass + massH T.R.mass) + orderMass T := by
  have he : massH T.P.mass = stir (wireMass T) - ∑ i, stir (T.P.mass i) := rfl
  rw [surplus,shape,he,stir]
  ring

theorem overhead_zero (T : Template) :
    Tendsto (overhead T) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (overhead T) 0 := by
    unfold overhead blank
    fun_prop (disch := norm_num)
  simpa [overhead,blank] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

end Format

end ThreeSat.Encode

