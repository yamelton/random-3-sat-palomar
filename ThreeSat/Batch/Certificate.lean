module
public import CertifiedDecision
public import ThreeSat.Batch.Verify
import all ThreeSat.Batch.Verify
public meta import ThreeSat.Batch.Verify
public import ThreeSat.Batch.Samples
import all ThreeSat.Batch.Samples
public meta import ThreeSat.Batch.Samples
@[expose] public section


/-! Interpretation of the numerical proof at the exact 336 indices. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


open ThreeSat.Curvature (design)
abbrev posn := Phase.lookup positions

theorem ready (i : ℕ) (hi : i < positions.size) :
    Ready (posn i) ∧ |readU (Phase.lookup sizes i)| ≤ 9 := by
  have hc : positions.all (fun p => decide
      (p.1 < orders true ∧ p.2 < orders false ∧ Curvature.U p.1 p.2 ≤ 9*10^9)) = true := by
    record_decision
  have he := of_decide_eq_true (all_lookup hc hi)
  refine ⟨⟨he.1,he.2.1⟩,?_⟩
  have hx (a : ℕ) (ha : a ≤ 9*10^9) : |readU a| ≤ 9 := by
    rw [readU,Int.cast_natCast,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)),
      div_le_iff₀ (by norm_num)]
    exact_mod_cast ha
  rw [sizes,lookup_map hi]
  exact hx _ he.2.2

theorem certificate {A : Densities} (ha : Canonical A) (hw : Safe) :
    Linear.Good positions.size (form A positions sizes) :=
  result ha hw certified (fun i hi => (ready i hi).1) (fun i hi => (ready i hi).2)
    (by rw [positions,List.size_toArray,Curvature.length_ok])

theorem lookup_sum (L : List Entry) (f : Entry → ℝ) :
    (L.map f).sum = ∑ i ∈ range L.toArray.size, f (Phase.lookup L.toArray i) := by
  rw [List.size_toArray,← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [← List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  rw [lookup_eq (show i.val < L.toArray.size by rw [List.size_toArray]; exact i.isLt)]
  rfl

theorem expand (f : Entry → ℝ) :
    ∑ p ∈ design.S, f p = ∑ i ∈ range positions.size, f (posn i) := by
  rw [show design.S=Curvature.support.toFinset by rfl,List.sum_toFinset f Curvature.nodup,
    lookup_sum]
  rfl

theorem scale_eq {i : ℕ} (hi : i ∈ range positions.size) :
    design.scale (posn i) = readU (Phase.lookup sizes i) := by
  have ht := mem_range.mp hi
  have hm : posn i ∈ design.S := by
    change Phase.lookup positions i ∈ Curvature.support.toFinset
    rw [lookup_eq ht,List.mem_toFinset]
    exact List.mem_toArray.mp (Array.getElem_mem ht)
  rw [Split.Design.scale,if_pos hm,sizes,lookup_map ht,readU,Int.cast_natCast]
  rfl

end ThreeSat.Batch
