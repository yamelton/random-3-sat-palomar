module
public import SatHigh
import all SatHigh
public import ThreeSat.Limit.Full
import all ThreeSat.Limit.Full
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


def maxRate : ℝ := atRate bar
def Band.ε (b : Band) := atRate b.eps
def Band.θ (b : Band) := atRate b.theta
def Band.θ' (b : Band) := atRate b.theta1
def Band.reserve (b : Band) := atRate b.res
def Band.factor (b : Band) := atRate b.f
def Band.shift (b : Band) := lift b.tilt (10^12)
def Band.low (b : Band) := atH b.h0
def Band.high (b : Band) := atH b.h1

theorem max_eq : maxRate = 12800353/10^6 := by norm_num [maxRate,Limit.rate_eq,bar]
theorem max_pos : 0 < maxRate := by rw [max_eq]; norm_num
theorem max_le : maxRate ≤ 13 := by rw [max_eq]; norm_num
theorem bounded {x : ℝ} (h : Holds Phase.rateBox x) : x ≤ maxRate :=
  Prior.approx (a:=bar) (b:=Limit.scale) h (by norm_num [Limit.scale]) (by decide +kernel)

structure Config (b : Band) : Prop where
  pos : 0 < b.ε
  denom : 1 ≤ b.ε*D
  step : b.ε < b.reserve
  top : b.reserve < 1
  theta : 0 < b.θ
  theta' : 0 < b.θ'
  le : b.θ' ≤ b.θ
  small : 0 < b.factor
  bound : b.factor ≤ 9/10

theorem config {b : Band} (h : params b = true) : Config b := by
  obtain ⟨hp,he,hr,ht,ht',hu,hf,hg⟩ := of_decide_eq_true h
  have hp' : (1:ℝ) ≤ b.eps := by exact_mod_cast (show (1:ℤ) ≤ b.eps by omega)
  have he' : (b.eps:ℝ) < b.res := by exact_mod_cast he
  have hr' : (b.res:ℝ) < 10^6 := by exact_mod_cast hr
  have ht₀ : (0:ℝ) < b.theta := by exact_mod_cast ht
  have ht₁ : (0:ℝ) < b.theta1 := by exact_mod_cast ht'
  have hu' : (b.theta1:ℝ) ≤ b.theta := by exact_mod_cast hu
  have hf' : (0:ℝ) < b.f := by exact_mod_cast hf
  have hg' : (b.f:ℝ)*10 ≤ 9*10^6 := by exact_mod_cast hg
  constructor <;> simp only [Band.ε,Band.reserve,Band.θ,Band.θ',Band.factor,Limit.rate_eq]
    <;> norm_num [D] <;> linarith

end ThreeSat.Cascade
