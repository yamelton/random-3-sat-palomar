module
public import ThreeSat.Value.Bill
import all ThreeSat.Value.Bill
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


/-- The upper edge of the interval is an integer divided by D. -/
theorem clearance {x : ℝ} {i : ℤ} (hu : x * (Enclosure.D : ℝ) ≤ i)
    (ht : i * 10^9 ≤ -54 * Enclosure.D) : x ≤ -54/10^9 := by
  apply le_of_mul_le_mul_right _ dpos
  have hw : (i:ℝ) * 10^9 ≤ -54 * (Enclosure.D:ℝ) := by exact_mod_cast ht
  linarith only [hu,hw]

theorem paid_score {E : Experiment} {J : Process} {P : Prior.PriorTable}
    {G : Limit.Grid} {b : Band} (h : Cascade.Config b) (a : Limit.Data E J P)
    (w : Limit.Good E G) {A B : Chart} (ha : Valid true A) (hr : b.r ≤ A.size)
    {X : Slope.Sheet}
    (ht : (score left right P G b (Slope.sheet A B left.size right.size b.r b.s X)).hi * 10^9 ≤ -54 * Enclosure.D) :
    ∃ l v : ℝ,
      pred E G b (Slope.inverse A B b.r b.s X) ≤ l+v*normD E G ∧
      bill b (2*(J.rate:ℝ)) X l v (valueCost (target E b) G) (height E G) ≤ -54/10^9 := by
  let Y := (Slope.sheet A B left.size right.size b.r b.s X).dual
  have hn : Near Y (Slope.inverse A B b.r b.s X) :=
    fun i hi j hj => Slope.inverse_error ha.shape hr hi hj B b.s X
  obtain ⟨hc,hq,l,v,hl,hv,he⟩ := combined a.cal a.table w hn b
  refine ⟨l,v,he,?_⟩
  have hu := (bill_ok h a.phase.rate X hc hq hl hv).high
  rw [score,Slope.exact_tally] at ht
  exact clearance hu ht

theorem absorb {ε w n : ℝ} (h : 0 < ε) :
    w*n - ε*n^2/4 ≤ w^2/ε := by
  rw [le_div_iff₀ h]
  linarith only [sq_nonneg (w-ε*n/2)]

theorem scalar_end {β ε θ n f D x a v y K z c p q k l w u : ℝ}
    (hb : 0 ≤ β) (he : 0 < ε)
    (hs : x ≤ v+β*a+(β^2/2)*p+β*y*(102/100*n))
    (hk : k-K+n^2/4 ≤ c)
    (hd : K+a+f*D ≤ l+w*n)
    (hp : 2*β*p ≤ (1-ε)*n^2+θ*D^2)
    (hq : θ*D^2/4-f*D ≤ q)
    (ht : v+z+β*(l+(w+102/100*y)^2/ε+q-k) ≤ u) :
    x + z - β*c ≤ u := by
  have hu := absorb (w:=w+102/100*y) (n:=n) he
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hk hb,mul_le_mul_of_nonneg_left hd hb,
    mul_le_mul_of_nonneg_left hp hb,mul_le_mul_of_nonneg_left hq hb,
    mul_le_mul_of_nonneg_left hu hb]

end ThreeSat.Value
