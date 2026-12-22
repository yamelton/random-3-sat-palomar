module
public import ThreeSat.Thin.Reveal
import all ThreeSat.Thin.Reveal
@[expose] public section


/-! Adding one warning to a random product amounts to two independent
binomial transforms on mixed moments. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


def post (p : Point) := 1-X p
def pre (p : Point) := 1-x p

theorem post_ok (p : Point) : post p ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Xr p).2,sub_le_self _ (Xr p).1⟩
theorem pre_ok (p : Point) : pre p ∈ Ioc (0:ℝ) 1 :=
  ⟨xp p,sub_le_self _ (xr p).1⟩
@[fun_prop] theorem post_m : Measurable post := by unfold post; fun_prop
@[fun_prop] theorem pre_m : Measurable pre := by unfold pre; fun_prop

def addOne (D : Array2) (n l : ℕ) (p : Point) :=
  ∑ k ∈ range (l+1), B (pre p) l k * ∑ j ∈ range (n+1), B (post p) n j * D j k

def conv (M D : Array2) (n l : ℕ) := Info.flip (fun i j => M i j * Info.flip D i j) n l

theorem inner_one (E : Experiment) (n l : ℕ) (p : Point) :
    addOne E.c n l p =
      Info.flip (fun i j => powerGap i j p * Info.flip E.c i j) n l := by
  have ha := Mean.finite_sum (range (l+1)) (fun k _ =>
    (Mean.finite_sum (range (n+1)) (fun i _ =>
      (E.c_mean i k).scale (B (post p) n i))).scale (B (pre p) l k))
  have hb := mean_flip (fun i j => (E.flip_mean i j).scale (powerGap i j p)) n l
  refine ha.eq.symm.trans (Eq.trans ?_ hb.eq)
  apply integral_congr_ae
  filter_upwards with y
  have he (k : ℕ) :
      ∑ i ∈ range (n+1), B (post p) n i * mixed i k y =
        (1-post p+post p*X y)^n * x y ^ k := by
    simp only [mixed,← mul_assoc,← sum_mul,B_gen]
  have hw (i j : ℕ) : powerGap i j p * powerGap i j y =
      (post p * post y)^i * (pre p * pre y)^j := by
    simp only [powerGap,post,pre,mul_pow]
    ring
  simp_rw [he,← mul_left_comm ((1-post p+post p*X y : ℝ)^n),← mul_sum,
    B_gen,hw,flip_pow]
  unfold post pre
  ring

theorem conv_mean (Ω E : Experiment) (n l : ℕ) :
    Mean Ω.law (addOne E.c n l) (conv (Info.flip Ω.c) E.c n l) :=
  (mean_flip (fun i j => (Ω.flip_mean i j).mul (Info.flip E.c i j)) n l).congr
    fun p => (inner_one E n l p).symm

theorem sub_one (U V : Array2) (n l : ℕ) (p : Point) :
    addOne U n l p - addOne V n l p = addOne (fun i j => U i j - V i j) n l p := by
  simp only [addOne,mul_sub,sum_sub_distrib]

def kernel (N L : ℕ) (d : Array2) (i l : ℕ) (p : Point) :=
  ∑ k ∈ range L, B (pre p) l k * ∑ j ∈ range N, C (post p) i j * d j k

theorem shifted {N L i l : ℕ} (hi : i < N) (hl : l < L) (U V : Array2)
    (hz : ∀ l, U 0 l = V 0 l) (ho : ∀ l, U 1 l = V 1 l) (p : Point) :
    addOne U (i+2) l p - addOne V (i+2) l p =
      kernel N L (fun j k => U (j+2) k - V (j+2) k) i l p := by
  rw [sub_one,addOne,kernel,truncate _ hl]
  refine sum_congr rfl fun k _ => ?_
  have he := truncate (post p) (show i+2<N+2 by omega) (fun j => U j k - V j k)
  rw [← he,sum_range_succ',sum_range_succ']
  simp [C,hz,ho]

theorem same {l : ℕ} (U V : Array2)
    (hz : ∀ l, U 0 l = V 0 l) (ho : ∀ l, U 1 l = V 1 l) (p : Point) :
    addOne U 1 l p = addOne V 1 l p := by
  simp [addOne,sum_range_succ,hz,ho]

end ThreeSat.Thin
