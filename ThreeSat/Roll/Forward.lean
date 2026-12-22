module
public import ThreeSat.Roll.Dot
import all ThreeSat.Roll.Dot
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Roll

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


abbrev Input := ℕ → ℕ → ℤ
def data (f : Input) (i j : ℕ) := lift (f i j) S

def forward (n m s : ℕ) (A B : Chart) (f : Input) (k : ℕ) :=
  roll s (get (prepare n A) k) (bundle n m f) (prepare m B)

def image (A B : Chart) (s : ℕ) (f : Input) (k l : ℕ) :=
  part (forward left.size right.size s A B f k) l

def reduced (n m : ℕ) (a : Big) (f : Input) :=
  tab m fun j => inner (split n radix a) (get (bundle n m f) j)

def projection (n : ℕ) (a : Big) (f : Input) (j : ℕ) :=
  ∑ i ∈ range n, part a i * data f i j

theorem prep (n : ℕ) {A : Chart} {k : ℕ} (hk : k < A.size) :
    get (prepare n A) k = view n (beam A k).re (beam A k).im := by
  dsimp only [Radar.get,prepare]
  rw [Packet.get_map hk _ default]; rfl

theorem reduce (n m : ℕ) (a : Big) (f : Input) :
    close m (reduced n m a f) (projection n a f) := by
  intro j hj
  rw [reduced,Radar.part,val_tab _ hj,bundle,arr_lookup _ hj]
  have he : product n a (tab n fun i => f i j) = projection n a f j := by
    refine sum_congr rfl fun i hi => ?_
    simp only [Radar.part,val_tab _ (mem_range.mp hi)]; rfl
  rw [← he]
  exact inner_error n _ _

variable {A B : Chart} {r s k l : ℕ}

theorem projected (A B : Chart) (k l : ℕ) (f : Input) :
    U A B (data f) k l =
      ∑ j ∈ range right.size,
        (projection left.size (beam A k).re f j * part (beam B l).re j -
        projection left.size (beam A k).im f j * part (beam B l).im j) := by
  rw [by_line]
  simp only [Radar.line,columnAt,Radar.Action,Complex.mul_re,Complex.re_sum,Complex.im_sum,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add]
  rfl

theorem forward_error (hb : Valid false B) (hk : k < A.size) (hl : l < s)
    (hs : s ≤ B.size) (f : Input) :
    |image A B s f k l - U A B (data f) k l| ≤ 33/(S:ℝ) := by
  have hp : fits right.size (beam B l) = true := fit hb.shape (hl.trans_le hs)
  obtain ⟨_,_,_,hr,hi⟩ := fits_ok hp
  rw [image,forward,prep _ hk,roll,Radar.part,val_tab _ hl,prep _ (hl.trans_le hs),projected]
  refine (contract (reduce left.size right.size (beam A k).re f)
    (reduce left.size right.size (beam A k).im f)
    (beam B l).re (beam B l).im).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [part_limit hr,part_limit hi]) S_pos.le

end ThreeSat.Roll
