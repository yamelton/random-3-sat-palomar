module
public import ThreeSat.Cascade.Combine
import all ThreeSat.Cascade.Combine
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


structure Sizes (m : ℕ) (v : Big) : Prop where
  lower : first ≤ m
  upper : m ≤ 200
  one : ∀ i < first, radius v i = 1
  pos : ∀ i < m-first, 0 < radius v (first+i)

variable {m s i j k : ℕ} {v q : Big} {b : Band} {B : Chart}

theorem Sizes.more_le (h : Sizes m v) : more m ≤ 400 :=
  by have := h.upper; unfold more; omega

theorem size_initial (hv : Sizes m v) (B : Chart) (hj : j < small) :
    stretch B v j = initial B j := by
  funext l
  have he : j/2 < first := by unfold small at hj; omega
  rw [stretch,hv.one _ he,mul_one]; rfl

theorem size_rest (B : Chart) (v : Big) (j : ℕ) :
    stretch B v (small+j) = rest B v j := by
  funext l
  rw [stretch,show (small+j)/2 = first+j/2 by unfold small; omega]; rfl

theorem approximate (hv : Sizes m v) (h : Config b) (hq : Exact q s)
    (hs : s ≤ 12000) (B : Chart) :
    Approximates (more m) b
      (mixedForm s (fees q) (initial B) (initial B))
      (mixedForm s (fees q) (initial B) (rest B v))
      (readS (combined m b (mixed (sheets B s m v) m q))) := by
  let T := mixed (sheets B s m v) m q
  refine ⟨unpack T,tail T,?_,?_,fun i hi j hj => combined_close h T m hi hj⟩
  · intro i hi j hj
    have hu := mixed_close (m:=m) B v hq hs hi (hj.trans_le (Nat.le_add_right ..))
    unfold mixedForm at hu
    rw [size_initial hv B hj] at hu
    exact hu
  intro i hi j hj
  have hu := mixed_close (m:=m) B v hq hs hi (Nat.add_lt_add_left hj small)
  unfold mixedForm at hu
  rw [size_rest] at hu
  exact hu

theorem row_bound {p : Array Big} (hv : Sizes m v) (h : Config b)
    (hs : b.s ≤ 12000)
    (hp : highCheck B m b.s b v (maxQ p b.r b.s) = true)
    (hk : k < b.r) (hq : Exact (get p k) b.s) (x y : Linear.Vec) :
    weightedSum b.s (fees (get p k))
        (fun l => applyT small (initial B) x l + applyT (more m) (rest B v) y l) ≤
      quad small (readS (get (smallForms B m b v p) k)) x + len (more m) y := by
  rw [smallForms,arr_lookup _ hk]
  exact schur hv.more_le h (high_good hv.more_le hp)
    (fun l hl => fees_le p hk hl) (approximate hv h hq hs B) x y

end ThreeSat.Cascade

