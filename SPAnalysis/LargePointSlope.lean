module
public import SPAnalysis.PointTrial
import all SPAnalysis.PointTrial
public import SPAnalysis.CommonInvariance
import all SPAnalysis.CommonInvariance
public import SPAnalysis.LargeSlope
import all SPAnalysis.LargeSlope
public import SPAnalysis.Global
import all SPAnalysis.Global
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace SurveyPropagation.Common

private theorem log_bounds {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    z ≤ -Real.log (1-z) ∧ -Real.log (1-z) ≤ z+z^2 := by
  have h := PointTrial.log_remainder hz (by linarith : z < 1) 1
  norm_num [Finset.sum_range_succ] at h
  have hd : 1 ≤ 2*(1-z) := by linarith only [hu]
  have div := div_le_self (sq_nonneg z) hd
  constructor <;> linarith only [h.1,h.2,div]

/-- At the point trial the product law is a point mass. The first-order
part of the fresh-warning cost is exactly twice p times the output mean. -/
private theorem point_cost {p : ℝ} (hp : 0 ≤ p) (pu : p ≤ 1/2048) (d : Law) :
    let G := ∫ r : Message, -Real.log (1-(r:ℝ)*(2*p)) ∂(d : Measure Message)
    2*p*moment d 1 ≤ G ∧ G ≤ 2*p*moment d 1 + 4*p^2 := by
  let z (r : Message) := (r:ℝ)*(2*p)
  let f (r : Message) := -Real.log (1-z r)
  have ix : Integrable (fun r : Message => (r:ℝ)) (d : Measure Message) := by simpa using integrable_monomial d 1
  have iz : Integrable z (d : Measure Message) := ix.mul_const _
  have range (r : Message) : 0 ≤ z r ∧ z r ≤ 2*p :=
    ⟨mul_nonneg r.2.1 (by positivity),mul_le_of_le_one_left (by positivity) r.2.2.le⟩
  have bounds (r : Message) : z r ≤ f r ∧ f r ≤ z r + 4*p^2 := by
    obtain ⟨a,b⟩ := range r
    have h := log_bounds a (by linarith only [pu,b])
    have sq := pow_le_pow_left₀ a b 2
    exact ⟨h.1,by dsimp [f]; linarith only [h.2,sq]⟩
  have fin : Integrable f (d : Measure Message) := by
    apply (integrable_const (μ := (d : Measure Message)) (2*p+4*p^2)).mono'
    · exact (show Measurable f by dsimp [f,z]; fun_prop).aestronglyMeasurable
    · apply ae_of_all
      intro r
      rw [Real.norm_eq_abs, abs_of_nonneg ((range r).1.trans (bounds r).1)]
      linarith only [(bounds r).2,(range r).2]
  have avg : (∫ r, z r ∂(d : Measure Message))=2*p*moment d 1 := by
    dsimp [z,moment]
    rw [integral_mul_const]
    ring
  have lo := integral_mono iz fin (fun r => (bounds r).1)
  have hi := integral_mono fin (iz.add (integrable_const (4*p^2))) (fun r => (bounds r).2)
  change (∫ r, f r ∂(d : Measure Message)) ≤ ∫ r, z r+4*p^2 ∂(d : Measure Message) at hi
  rw [integral_add iz (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,avg] at hi
  rw [avg] at lo
  exact ⟨lo,hi⟩

theorem point_density_derivative {k : ℕ} (hk : 11 ≤ k) {t : ℝ} (ht : t ∈ domain k) :
    let f := fun v : ℝ => score k (by omega) v.toNNReal initial
    HasDerivAt f (deriv f t) t ∧ (98/100:ℝ)*p k ≤ deriv f t ∧
      deriv f t ≤ (103/100:ℝ)*p k := by
  let d := update k (by omega) t.toNNReal initial
  let f := fun v : ℝ => score k (by omega) v.toNNReal initial
  let G := ∫ r : Message, -Real.log (1-(r:ℝ)*(2*p k)) ∂(d : Measure Message)
  let C := -Real.log (1-p k)
  have p0 : 0 ≤ p k := by unfold p; positivity
  have pu : p k ≤ 1/2048 := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans (by norm_num)
  have kz : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have realp : p (k-1)=2*p k := by
    unfold p
    conv_rhs => rw [← show k-1+1=k by omega,pow_succ]
    ring
  have inter : (∫ ab : Message × Message, logCost (scaled ab.1 ab.2)
      ∂(d : Measure Message).prod (productLaw (k-1) (by omega) initial : Measure Message)) = G := by
    have mf : Measurable (fun ab : Message × Message => logCost (scaled ab.1 ab.2)) :=
      (show Measurable logCost by unfold logCost; fun_prop).comp measurable_scaled
    rw [PointTrial.product_initial,Measure.prod_dirac,integral_map (by fun_prop) mf.aestronglyMeasurable]
    change (∫ r : Message, -Real.log (1-(r:ℝ)*p (k-1)) ∂(d : Measure Message))=_
    rw [realp]
  have clause : clauseSlope k (by omega) initial = C := by
    rw [clauseSlope,PointTrial.product_initial,integral_dirac]
    rfl
  have hd := score_density_derivative k (by omega) initial (initial_mem k).2.2.1 t (density_pos k (by omega) t ht)
  dsimp only at hd
  rw [inter,clause,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hd
  change HasDerivAt f _ t at hd
  have x := large_invariant (by omega : 8 ≤ k) ht (initial_mem k)
  change inClass k d at x
  have mu : moment d 1 ≤ 1/2 := by simpa [b] using x.2.1 1 (by decide)
  have g := point_cost p0 pu d
  change 2*p k*moment d 1 ≤ G ∧ G ≤ 2*p k*moment d 1+4*(p k)^2 at g
  have c := log_bounds p0 (by linarith only [pu] : p k ≤ 1/2)
  change p k ≤ C ∧ C ≤ p k+(p k)^2 at c
  have k0 := le_trans (by norm_num : (0:ℝ) ≤ 1) kz
  have mlo := mul_le_mul_of_nonneg_left x.1 (show 0 ≤ 2*p k by positivity)
  have mhi := mul_le_mul_of_nonneg_left mu (show 0 ≤ 2*p k by positivity)
  have lo := mul_le_mul_of_nonneg_left (mlo.trans g.1) k0
  have hi := mul_le_mul_of_nonneg_left (g.2.trans (add_le_add_right mhi _)) k0
  have cl := mul_le_mul_of_nonneg_left c.1 (sub_nonneg.mpr kz)
  have cu := mul_le_mul_of_nonneg_left c.2 (sub_nonneg.mpr kz)
  have kp := mul_le_mul_of_nonneg_right (kp_le hk) p0
  refine ⟨hd.differentiableAt.hasDerivAt,?_,?_⟩
  all_goals change _ ≤ _; rw [show deriv f t = _ from hd.deriv]
  · linarith only [lo,cu,kp,p0,sq_nonneg (p k)]
  · linarith only [hi,cl,kp,p0]

end SurveyPropagation.Common

