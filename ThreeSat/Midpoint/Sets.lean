module
public import SatOmit
import all SatOmit
public import ThreeSat.Radar.Displacement
import all ThreeSat.Radar.Displacement
public import ThreeSat.Midpoint.Verify
import all ThreeSat.Midpoint.Verify
@[expose] public section


/-! Any initial segments of the two tables give finite submeshes.
The second segment must contain both signs. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

def simple (A : Chart) (n : ℕ) := (range n).image (pick A)
def both (A : Chart) (n : ℕ) := simple A n ∪ (simple A n).image reflect

structure Sound (a : Bool) (A : Chart) : Prop where
  valid : Valid a A
  unique : distinct A
  arranged_ok : arranged a A = true
  weight_ok : upper a A = true
  sum_ok : a = true → (∑ i ∈ range A.size, eta (beam A i)^2) ≤ 40

theorem front_sound : Sound true frontData := by
  refine ⟨front_valid,unique_first,order_first,paid_first,fun _ => ?_⟩
  simp only [eta,div_pow,← sum_div]
  rw [div_le_iff₀ (pow_pos W_pos 2)]
  have he := budget
  rw [total_eq] at he
  exact_mod_cast he

theorem rear_sound : Sound false rearData :=
  ⟨rear_valid,unique_second,order_second,paid_second,by intro h; contradiction⟩

variable {a : Bool} {A B : Chart} {n m i : ℕ}

theorem reflected (p : Key) : reflect (reflect p) = p := by
  simp [reflect]

theorem plain (ha : Sound a A) (hn : n ≤ A.size) (f : Key → ℝ) :
    ∑ p ∈ simple A n, f p = ∑ i ∈ range n, f (pick A i) := by
  apply sum_image
  intro i hi j hj
  exact List.inj_on_of_nodup_map ha.unique
    (List.mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hn))
    (List.mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hn))

theorem positive (ha : Sound true A) (hn : n ≤ A.size) {p : Key}
    (hp : p ∈ simple A n) : 0 ≤ p.2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have he := ha.arranged_ok
  simp only [arranged,rangeAll,List.all_eq_true,List.mem_range,if_true,decide_eq_true_eq] at he
  exact he _ (lt_of_lt_of_le (mem_range.mp hi) hn)

theorem twice (ha : Sound true A) (hn : n ≤ A.size) (f : Key → ℝ) :
    ∑ p ∈ both A n, f p =
      ∑ i ∈ range n, (f (pick A i) + f (reflect (pick A i))) := by
  have hd : Disjoint (simple A n) ((simple A n).image reflect) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have hu := positive ha hn hp
    have hv := positive ha hn hq
    unfold reflect at hu; dsimp at hu; omega
  have hj : Function.Injective reflect := Function.LeftInverse.injective reflected
  rw [both,sum_union hd,sum_image hj.injOn,← sum_add_distrib]
  exact plain ha hn _

theorem reflect_mem (hb : Sound false B) (hm : m ≤ B.size) (he : m%2=0)
    {p : Key} (hp : p ∈ simple B m) : reflect p ∈ simple B m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hu := hb.arranged_ok
  simp only [arranged,rangeAll,List.all_eq_true,List.mem_range,Bool.false_eq_true,if_false,
    decide_eq_true_eq] at hu
  have hv := mem_range.mp hi
  refine mem_image.mpr ⟨mate i,mem_range.mpr ?_,hu _ (hv.trans_le hm)⟩
  unfold mate; split <;> omega

theorem fold_second (hb : Sound false B) (hm : m ≤ B.size) (he : m%2=0)
    (f : Key → ℝ) :
    ∑ p ∈ simple B m, f p = ∑ i ∈ range m, f (reflect (pick B i)) := by
  rw [← plain hb hm (fun p => f (reflect p))]
  refine sum_bij (fun p _ => reflect p) (fun _ hp => reflect_mem hb hm he hp)
    (fun p _ q _ e => Function.LeftInverse.injective reflected e)
    (fun p hp => ⟨_,reflect_mem hb hm he hp,reflected p⟩) (fun p hp => ?_)
  rw [reflected]

end ThreeSat.Midpoint

