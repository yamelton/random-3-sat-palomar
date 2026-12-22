module
public import ThreeSat.Cascade.Mixed
import all ThreeSat.Cascade.Mixed
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


def readS (C : Block) (i j : ℕ) := lift (item C i j) R
def normal (b : Band) := denom*(Limit.scale-b.f)
def denomS (b : Band) := 100000*denom*(normal b)
def sumS (m : ℕ) (b : Band) (C : Block) (i j : ℕ) :=
  100000 * item C i j * normal b + 100010 * Limit.scale * within C m i j +
    Linear.delta (denom*normal b) i j

theorem denom_pos : 0 < (denom:ℝ) := by norm_num [denom,bits,Slope.unit]
theorem scale_pos : 0 < (Limit.scale:ℝ) := by norm_num [Limit.scale]

theorem within_eq (C : Block) (m i j : ℕ) :
    product (more m) (tail C) i j = (within C m i j:ℝ)/(denom:ℝ)^2 := by
  simp only [product,within,Radar.total_eq,tail,unpack,lift,Int.cast_sum,
    Int.cast_mul,sum_div,div_mul_div_comm,sq]

variable {m i j : ℕ} {b : Band}

theorem diff_pos (h : Config b) : 0 < (Limit.scale:ℝ)-b.f := by
  have he : b.factor < 1 := by linarith only [h.bound]
  rw [Band.factor,atRate,lift,div_lt_iff₀ scale_pos,one_mul] at he
  exact sub_pos.mpr he

theorem denomS_pos (h : Config b) : 0 < (denomS b:ℝ) := by
  have he := diff_pos h
  have hd := denom_pos
  simp only [denomS,normal,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  positivity

theorem sumS_eq (h : Config b) (C : Block) (m i j : ℕ) :
    lift (sumS m b C i j) (denomS b) =
      reducedForm (more m) b (unpack C) (tail C) i j := by
  have he := diff_pos h
  have hd := denom_pos
  have hs := scale_pos
  have hf : 0 < 1-b.factor := by linarith only [h.bound]
  have hw : 1-b.factor = ((Limit.scale:ℝ)-b.f)/Limit.scale := by
    rw [Band.factor,atRate,lift,sub_div,div_self hs.ne']
  simp only [sumS,denomS,reducedForm,within_eq,hw,unpack,lift,delta_eq,normal,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,guard,boost]
  by_cases hij : i=j <;> simp only [eye,hij,if_true,if_false] <;> field_simp <;> ring

theorem combined_close (h : Config b) (C : Block) (m : ℕ) (hi : i < small) (hj : j < small) :
    |reducedForm (more m) b (unpack C) (tail C) i j -
      readS (combined m b C) i j| ≤ 1/(R:ℝ) := by
  rw [← sumS_eq h,readS,item,combined,arr_lookup _ hi,val_tab _ hj,abs_sub_comm]
  have he := lift_round (sumS m b C i j*R) (denomS_pos h) Rpos
  rw [show lift (sumS m b C i j*R) (denomS b*R) = lift (sumS m b C i j) (denomS b)
    by simp only [lift,Int.cast_mul,mul_div_mul_right _ _ Rpos.ne']] at he
  exact he

end ThreeSat.Cascade

