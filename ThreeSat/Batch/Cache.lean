module
public import ThreeSat.Batch.Pair
import all ThreeSat.Batch.Pair
@[expose] public section


/-! Addressing the cached vectors and the product table. -/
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


def sides (a b c : Bool) := entries (chart a) b c (orders a)
def selectPart (a : Bool) (x : Slice) :=
  if a then parts x.data else parts (mult packed x.data)
def store (a b c : Bool) :=
  (sides a b c).map fun r => r.map (selectPart a)
def testSide (a b c : Bool) := (sides a b c).all fun r => r.all Slice.ok

variable {a b c : Bool} {m n : ℕ}

theorem store_entry (hm : m < orders a) (hn : n < orders a) :
    Phase.lookup (Phase.lookup (store a b c) m) n =
      selectPart a (slice (chart a) b c m n) := by
  rw [store,lookup_map (i:=m) (T:=sides a b c) (by rwa [sides,entries,size_arr]),
    sides,entries,Phase.get _ hm,lookup_map (i:=n) (by rwa [size_arr]),Phase.get _ hn]

theorem test_entry (h : testSide a b c = true) (hm : m < orders a) (hn : n < orders a) :
    (slice (chart a) b c m n).ok = true := by
  rw [testSide,sides,entries] at h
  have he := all_lookup h (i:=m) (by rwa [size_arr])
  rw [Phase.get _ hm] at he
  have hh := all_lookup he (i:=n) (by rwa [size_arr])
  rwa [Phase.get _ hn] at hh

def Ready (p : Entry) := p.1 < orders true ∧ p.2 < orders false
def truePair (A : Densities) (b c : Bool) (p q : Entry) :=
  pair (total A true b c p.1 q.1) (total A false b c p.2 q.2)

theorem cov_ok {A : Densities} (ha : Canonical A) (hw : Safe) (hb : testSide true b c = true)
    (hc : testSide false b c = true) {p q : Entry} (hp : Ready p) (hq : Ready q) :
    |truePair A b c p q - scaled (cov (store true b c) (store false b c) p q)| ≤ 3/10^9 := by
  rw [cov,store_entry hp.1 hq.1,store_entry hp.2 hq.2]
  exact pair_error (track_slice ha hp.1 hq.1 (test_entry hb hp.1 hq.1))
    (track_slice ha hp.2 hq.2 (test_entry hc hp.2 hq.2)) hw

theorem cross_ok {U V : Parts} {L : Support} {i j : ℕ} (hi : i < L.size) (hj : j < L.size) :
    Batch.get (cross U V L) i j = cov U V (Phase.lookup L i) (Phase.lookup L j) := by
  rw [Batch.get,cross,lookup_map hi,lookup_map hj]

def run (L : Support) (b c : Bool) := pass packed L (chart true) (chart false) b c

theorem run_eq (L : Support) :
    run L b c = (testSide true b c && testSide false b c, cross (store true b c) (store false b c) L) := by
  simp only [run,pass,store,testSide,sides]
  rfl

theorem run_ok {A : Densities} (ha : Canonical A) (hw : Safe) {L : Support}
    {i j : ℕ} (hi : i < L.size) (hj : j < L.size)
    (hp : Ready (Phase.lookup L i)) (hq : Ready (Phase.lookup L j))
    (hu : (run L b c).1 = true) :
    |truePair A b c (Phase.lookup L i) (Phase.lookup L j) -
      scaled (Batch.get (run L b c).2 i j)| ≤ 3/10^9 := by
  rw [run_eq] at hu ⊢
  simp only [Bool.and_eq_true] at hu
  rw [cross_ok hi hj]
  exact cov_ok ha hw hu.1 hu.2 hp hq

end ThreeSat.Batch
