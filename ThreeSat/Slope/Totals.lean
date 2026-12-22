module
public import ThreeSat.Slope.Cell
import all ThreeSat.Slope.Cell
public import ThreeSat.Roll.Reverse
import all ThreeSat.Roll.Reverse
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


abbrev Sheet := ℕ → Array Cell

def field (X : Sheet) (f : Cell → ℝ) (i j : ℕ) := f (get (X i) j)
def linears (X : Sheet) (s k : ℕ) := tab s fun l => (get (X k) l).a
def prices (p : Array Big) (i j : ℕ) := lift (val (get p i) j) unit
def inverse (A B : Chart) (r s : ℕ) (X : Sheet) :=
  adj A B r s (field X ca)
def sheet (A B : Chart) (n m r s : ℕ) (X : Sheet) : Result :=
  answer A n m r (arr r fun i => group m s (X i) (Roll.transpose B s m))

def totals (r s : ℕ) (X : Sheet) :=
  tally r (fun i => tally s (fun j => addend (get (X i) j)))

variable {A B : Chart} {r s n m i j : ℕ} {X : Sheet}

theorem exact_prices (hi : i < r) (hj : j < s) :
    prices (sheet A B n m r s X).prices i j = field X cq i j := by
  simp only [sheet,answer,prices,arr_lookup _ hi,group,val_tab _ hj]; rfl

theorem exact_tally (A B : Chart) (n m r s : ℕ) (X : Sheet) :
    (sheet A B n m r s X).sum = totals r s X := by
  have hw (f g : ℕ → Totals) (h : ∀ i < r, f i = g i) : tally r f = tally r g := by
    simp only [tally,total_eq]
    congr 1 <;> refine sum_congr rfl fun i hi => ?_ <;> rw [h _ (mem_range.mp hi)]
  apply hw
  intro i hi
  rw [arr_lookup _ hi]
  rfl

theorem exact_v (r s : ℕ) (X : Sheet) :
    lift (totals r s X).v V0 = Euclid.total r s (field X cv) := by
  simp only [totals,tally,addend,total_eq,lift,Int.cast_sum,sum_div,Euclid.total,field,cv]

theorem exact_a (r s : ℕ) (X : Sheet) :
    lift (totals r s X).a (S^2) = Euclid.energy r s (field X ca) := by
  simp only [totals,tally,addend,total_eq,lift,Int.cast_sum,Int.cast_pow,sum_div,
    Euclid.energy,Euclid.total,field,ca,div_pow]

theorem exact_b (r s : ℕ) (X : Sheet) :
    lift (totals r s X).b (B0^2) = Euclid.energy r s (field X cb) := by
  simp only [totals,tally,addend,total_eq,lift,Int.cast_sum,Int.cast_pow,sum_div,
    Euclid.energy,Euclid.total,field,cb,div_pow]

theorem exact_e (r s : ℕ) (X : Sheet) :
    lift (totals r s X).e (E0^2) = Euclid.energy r s (field X ce) := by
  simp only [totals,tally,addend,total_eq,lift,Int.cast_sum,Int.cast_pow,sum_div,
    Euclid.energy,Euclid.total,field,ce,div_pow]

theorem inverse_error (ha : ready n A = true) (hr : r ≤ A.size) (hi : i < n) (hj : j < m)
    (B : Chart) (s : ℕ) (X : Sheet) :
    |lift (Limit.atX (sheet A B n m r s X).dual i j) S -
      inverse A B r s X i j| ≤ 3/10^9 := by
  let g := arr r fun i => group m s (X i) (Roll.transpose B s m)
  have he : Roll.Dual B r s m (linears X s) (fun k => (get g k).dual) := by
    intro k hk
    dsimp only [g]
    rw [arr_lookup _ hk]
    rfl
  have hw := Roll.back_error he ha hr hi hj
  have hv : adj A B r s (fun k => part (linears X s k)) i j = inverse A B r s X i j := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
    simp only [linears,Radar.part,val_tab _ (mem_range.mp hl)]; rfl
  rw [hv] at hw
  exact hw

end ThreeSat.Slope
