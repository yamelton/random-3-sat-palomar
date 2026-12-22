module
public import ThreeSat.Value.Cost
import all ThreeSat.Value.Cost
public import ThreeSat.Cascade.Config
import all ThreeSat.Cascade.Config
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Value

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
open ThreeSat.Cascade (Band)


theorem tilt_ok (b : Band) : Holds (tilt b) b.shift := Limit.lift_ok _ (by norm_num)
theorem angle_ok (b : Band) : Holds (angle b) b.θ := Limit.rate_ok _
theorem eps_ok (b : Band) : Holds (eps b) b.ε := Limit.rate_ok _

theorem larger_ok {a b : Box} {x y : ℝ} (h : Holds a x) (k : Holds b y) :
    Holds (larger a b) (max x y) := by
  apply tie <;> rw [Int.cast_max,max_mul_of_nonneg _ _ dpos.le]
  · exact max_le_max h.low k.low
  exact max_le_max h.high k.high

theorem dual_ok {a : ℤ} {x : ℝ} (h : |lift a S - x| ≤ 3/10^9) :
    Holds (dual a) x := by
  refine (Limit.lift_ok a S_pos).grow ?_
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right h dpos.le).trans (by norm_num [D])

def Covers (p : Term) (c h v z : ℝ) :=
  Holds p.cost c ∧ Holds p.height h ∧
  ∃ l w : ℝ, Holds p.linear l ∧ Holds p.squared (w^2) ∧ v ≤ l+w*z

theorem payment {x y z a b d : ℝ} (h : a ≤ x) (k : x ≤ b) (hz : d*z=x)
    {t : Term} {c q : ℝ} (hc : Holds t.cost c) (hq : Holds t.height q)
    (ht : (Holds t.linear (max 0 (max (y*a) (y*b))) ∧ Holds t.squared 0) ∨
      (Holds t.linear 0 ∧ Holds t.squared ((d*y)^2))) :
    Covers t c q (y*x) z := by
  refine ⟨hc,hq,?_⟩
  rcases ht with ⟨hl,hw⟩|⟨hl,hw⟩
  · refine ⟨_,0,hl,by simpa using hw,?_⟩
    rw [zero_mul,add_zero]
    apply le_max_of_le_right
    rcases le_total 0 y with he|he
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left k he)
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left h he)
  exact ⟨0,d*y,hl,hw,by rw [← hz]; linarith⟩

theorem term_ok {b : Band} {p : Limit.Marked} {t f a h r : Box} {v : ℤ}
    {x d y l u z T F L H R : ℝ}
    (hx : Holds (xAt p) x) (hd : Holds (dAt p) d) (hu : Holds (vAt p) u)
    (ht : Holds t T) (hf : Holds f F) (ha : Holds a L) (hh : Holds h H)
    (hr : Holds r R) (hv : |lift v S-l| ≤ 3/10^9)
    (hy : y = T*(R-x)+l+b.shift*F)
    {w : ℝ} (hw : T*(L-x*x) ≤ w) (hk : w ≤ T*(u*u-x*x)) (hz : d*z=w) :
    Covers (term b p t f a h r v) (T^2*price R x) (T*F*(H-x^2)) (y*w) z := by
  have he := ((ht.mul (hr.sub hx)).add (dual_ok hv)).add ((tilt_ok b).mul hf)
  rw [← hy] at he
  have ha₀ := ht.mul (ha.sub (hx.mul hx))
  have ha₁ := ht.mul ((hu.mul hu).sub (hx.mul hx))
  have hl := larger_ok Enclosure.zero (larger_ok (he.mul ha₀) (he.mul ha₁))
  have hq := (hd.mul he).pow 2
  have hc := (((ht.mul ht).mul ((hr.sub hx).pow 2)).mul (hr.add (hx.scale 2))).div
    (show (0:ℤ)<3 by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat,show T*T*(R-x)^2*(R+x*2)/3=T^2*price R x by
    unfold price; ring] at hc
  have ht' := (ht.mul hf).mul (hh.sub (hx.mul hx))
  rw [← sq] at ht'
  unfold term
  dsimp only
  split
  · exact payment hw hk hz hc ht' (.inl ⟨hl,Enclosure.zero⟩)
  exact payment hw hk hz hc ht' (.inr ⟨Enclosure.zero,hq⟩)

end ThreeSat.Value

