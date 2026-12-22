module
public import ThreeSat.Roll.Forward
import all ThreeSat.Roll.Forward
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


variable {A B : Chart} {r s n m i j k l : ℕ}

theorem col_val (A : Chart) (i : ℕ) (b : Bool) (hk : k < r) :
    val (col A r i b) k = val (coord (beam A k) b) i :=
  val_tab _ hk

theorem col_part (A : Chart) (i : ℕ) (b : Bool) (hk : k < r) :
    part (col A r i b) k = part (coord (beam A k) b) i := by
  simp only [Radar.part,col_val A i b hk]

theorem coord_limit {p : Beam} (h : fits n p = true) (b : Bool) :
    ∑ i ∈ range n, |part (coord p b) i| ≤ 16 := by
  obtain ⟨_,_,_,hr,hi⟩ := fits_ok h
  cases b
  · exact part_limit hr
  exact part_limit hi

theorem col_limit (h : ready n A = true) (hr : r ≤ A.size) (hi : i < n) (b : Bool) :
    ∑ k ∈ range r, |part (col A r i b) k| ≤ 12000*16 := by
  have hh (k : ℕ) (hk : k ∈ range r) : |part (col A r i b) k| ≤ 16 := by
    rw [col_part _ _ _ (mem_range.mp hk)]
    exact (single_le_sum (f:=fun i => |part (coord (beam A k) b) i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hi)).trans
        (coord_limit (fit h ((mem_range.mp hk).trans_le hr)) b)
  refine (sum_le_sum hh).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.trans (size_bound h)) (by norm_num)

def which (p : Big × Big) (b : Bool) := if b then p.2 else p.1
def seq (D : ℕ → Big × Big) (r j : ℕ) (b : Bool) :=
  tab r fun k => val (which (D k) b) j
def action (B : Chart) (s : ℕ) (X : ℕ → Big) (j : ℕ) (b : Bool) (k : ℕ) :=
  ∑ l ∈ range s, part (X k) l * part (coord (beam B l) b) j

def Dual (B : Chart) (r s m : ℕ) (X : ℕ → Big) (D : ℕ → Big × Big) :=
  ∀ k < r, D k = transposeRow m (X k) (transpose B s m)

theorem subset {X : ℕ → Big} {D : ℕ → Big × Big} (h : Dual B r s m X D)
    (hj : j < m) (b : Bool) : close r (seq D r j b) (action B s X j b) := by
  intro k hk
  rw [seq,Radar.part,val_tab _ hk,h k hk]
  have hw : product s (X k) (col B s j b) = action B s X j b k :=
    sum_congr rfl fun l hl => by rw [col_part _ _ _ (mem_range.mp hl)]
  rw [← hw]
  have he := inner_error s (X k) (col B s j b)
  cases b <;> simp only [which,transposeRow,val_tab _ hj,transpose,arr_lookup _ hj,
    Bool.false_eq_true,if_false,if_true] <;> exact he

theorem adj_formula (A B : Chart) (r s : ℕ) (X : ℕ → Big) (i j : ℕ) :
    adj A B r s (fun k => part (X k)) i j =
      ∑ k ∈ range r, (action B s X j false k * part (col A r i false) k -
        action B s X j true k * part (col A r i true) k) := by
  refine sum_congr rfl fun k hk => ?_
  rw [col_part _ _ _ (mem_range.mp hk),col_part _ _ _ (mem_range.mp hk)]
  simp only [action,sum_mul,← sum_sub_distrib,gain,Radar.matrix,Complex.mul_re,Radar.coord,
    Bool.false_eq_true,if_false,if_true]
  exact sum_congr rfl fun _ _ => by ring

theorem back_error {X : ℕ → Big} {D : ℕ → Big × Big} (h : Dual B r s m X D)
    (ha : ready n A = true) (hr : r ≤ A.size) (hi : i < n) (hj : j < m) :
    |lift (Limit.atX (back r n m A D) i j) S -
      adj A B r s (fun k => part (X k)) i j| ≤ 3/10^9 := by
  rw [Limit.atX,back,arr_lookup _ hi,val_tab _ hj,transpose,arr_lookup _ hi,columns,
    arr_lookup _ hj,adj_formula]
  change |lift (outer (view r (col A r i false) (col A r i true))
    (view r (seq D r j false) (seq D r j true))) S - _| ≤ _
  rw [swap]
  refine (contract (subset h hj false) (subset h hj true)
    (col A r i false) (col A r i true)).trans ?_
  apply (div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl
    (col_limit ha hr hi false)) (col_limit ha hr hi true)) S_pos.le).trans
  norm_num [S]

end ThreeSat.Roll
