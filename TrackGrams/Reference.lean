module
public import TrackGrams.Weights
import all TrackGrams.Weights
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Term := Interp → I → ℕ → I
def termAt (t : Term) (n j r h : ℕ) :=
  t segments[h]! (aVal n j (h+1)).re r

theorem sum_succ (n : ℕ) (f : ℕ → I) :
    SiteQuadrature.sum (n+1) f = add (SiteQuadrature.sum n f) (f n) :=
  sweep_succ n zero (fun i a => add a (f i))

theorem sum_zero (f : ℕ → I) : SiteQuadrature.sum 0 f = zero :=
  sweep_zero zero (fun i a => add a (f i))

theorem sum_congr {f g : ℕ → I} {n : ℕ} (h : ∀ i < n, f i = g i) :
    SiteQuadrature.sum n f = SiteQuadrature.sum n g := by
  induction n with
  | zero => rw [sum_zero,sum_zero]
  | succ n ih =>
    rw [sum_succ,sum_succ,h n (by omega),ih (fun i hi => h i (by omega))]

theorem sum_valid {f : ℕ → I} {n : ℕ} (h : ∀ i < n, ok (f i)=true) :
    ok (SiteQuadrature.sum n f) = true := by
  induction n with
  | zero => rw [sum_zero]; exact within_zero.1
  | succ n ih =>
    rw [sum_succ]
    exact ok_add (ih (fun i hi => h i (by omega))) (h _ (by omega))

theorem sum_cap {f : ℕ → I} {n : ℕ} {b : ℤ} (h : ∀ i < n, Within (f i) b) :
    Within (SiteQuadrature.sum n f) (n*b) := by
  induction n with
  | zero => rw [sum_zero,Nat.cast_zero,zero_mul]; exact within_zero
  | succ n ih =>
    rw [sum_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun i hi => h i (by omega))).plus (h _ (by omega))

theorem add_zero_ok {x : I} (h : ok x = true) : add x zero = x := by
  simp only [add,h,within_zero.1,Bool.true_and,if_true]
  simp [zero,whole]

theorem term_sum_eq (t : Term) (n j r : ℕ) :
    SiteQuadrature.sum 256 (fun h => t segments[h]! (coefficientRow n j 256)[h+1]!.re r) =
    SiteQuadrature.sum 256 (termAt t n j r) := by
  apply sum_congr
  intro i hi
  rw [(aVal_eq n j 256).2 (i+1) (by omega)]
  rfl

theorem ref_coeff (n j r : ℕ) (hr : r < 64) :
    (node n j).coeff[r]! = SiteQuadrature.sum 256 (termAt basisTerm n j r) := by
  simp only [node,get_ofFn _ hr]
  exact term_sum_eq _ _ _ _

theorem ref_curv (n j r : ℕ) (hr : r < 64) :
    (node n j).curv[r]! = SiteQuadrature.sum 256 (termAt curveTerm n j r) := by
  simp only [node,get_ofFn _ hr]
  exact term_sum_eq _ _ _ _

theorem ref_tail (n j : ℕ) :
    (node n j).tail = add (absI (aVal n j 256).re) (absI (aVal n j 256).im) := by
  simp only [node,(aVal_eq n j 256).2 256 le_rfl]

theorem ref_weight (n j r : ℕ) (hr : r < 64) :
    (node n j).weights[r]! = w n j r := by
  simp only [node,get_ofFn _ hr,w]

theorem ref_high (n r : ℕ) (hr : r < 64) :
    (highRow n)[r]! = SiteQuadrature.sum 448 (fun j => signedBand (w n (j+65) r)) := by
  rw [highRow,get_ofFn _ hr]
  apply sum_congr
  intro i hi
  rw [get_ofFn _ hi,get_ofFn _ hr]
  rfl

def tb : ℤ := cb + 16
def ab : ℤ := 256 * tb

theorem rescale_bound {x : I} (hx : Within x cb) {d a : ℕ}
    (dpos : 0 < d) (dmax : d ≤ 16) (amax : a ≤ d) :
    Within (scale (overNat x d) a) tb := by
  let m := ceilDiv cb d
  have H : 0 < (d:ℤ) := by omega
  have L : cb ≤ m*d := by
    have q := Int.ediv_mul_le (-cb) H.ne'
    unfold m ceilDiv
    rw [neg_mul]
    omega
  have U : m*d ≤ cb + 16 := by
    have q := Int.emod_lt_of_pos (-cb) H
    have t := Int.emod_add_mul_ediv (-cb) d
    unfold m ceilDiv
    rw [neg_mul,mul_comm _ (d:ℤ)]
    omega
  have mp : 0 ≤ m := nonneg_of_mul_nonneg_left ((by decide : 0 ≤ cb).trans L) H
  exact ((hx.over dpos L).nscale a).weaken
    ((Int.mul_le_mul_of_nonneg_left (by omega : (a:ℤ) ≤ d) mp).trans U)

theorem Data.term_bounds (D : Data) {n j h : ℕ} (hn : n ≤ 18) (hj : j ≤ 64)
    (hh : h < 256) (r : ℕ) :
    Within (termAt basisTerm n j r h) tb ∧ Within (termAt curveTerm n j r h) tb := by
  have a := (aVal_bound hn hj (show h+1≤256 by omega)).1
  have z : Within zero tb := within_zero.weaken (by decide)
  unfold termAt basisTerm curveTerm
  by_cases e : segments[h]!.l = segments[h]!.u
  · simp only [e,ne_eq,not_true_eq_false,decide_false,Bool.false_and,
      Bool.false_eq_true,if_false,if_true]
    exact ⟨by split; exact a.weaken (by decide); exact z,z⟩
  obtain ⟨_,pos,cap,left,right,okc,l,u⟩ := D.misses hh e
  have w : Within segments[h]!.curvature unit := ⟨decide_eq_true okc,l,u⟩
  refine ⟨?_,?_⟩
  · rw [if_neg e]
    split
    · exact rescale_bound a pos cap left
    split
    · exact rescale_bound a pos cap right
    · exact z
  · split
    · exact a.absolute.times w (by decide)
    · exact z

theorem Data.sum_bounds (D : Data) {n j : ℕ} (hn : n ≤ 18) (hj : j ≤ 64)
    (r : ℕ) :
    Within (SiteQuadrature.sum 256 (termAt basisTerm n j r)) ab ∧
    Within (SiteQuadrature.sum 256 (termAt curveTerm n j r)) ab :=
  ⟨sum_cap (fun _ hi => (D.term_bounds hn hj hi r).1),
   sum_cap (fun _ hi => (D.term_bounds hn hj hi r).2)⟩

theorem Data.partial_valid (D : Data) {n j h : ℕ} (hn : n ≤ 18) (hj : j ≤ 64)
    (hh : h ≤ 256) (r : ℕ) :
    ok (SiteQuadrature.sum h (termAt basisTerm n j r))=true ∧
    ok (SiteQuadrature.sum h (termAt curveTerm n j r))=true :=
  ⟨sum_valid (fun i hi => (D.term_bounds hn hj (hi.trans_le hh) r).1.1),
   sum_valid (fun i hi => (D.term_bounds hn hj (hi.trans_le hh) r).2.1)⟩

theorem Data.ref_bounds (D : Data) {i r : ℕ} (hi : i < 1235) (hr : r < 64) :
    Within (refA r i) ab ∧ Within (refC r i) ab ∧ Within (refW i r) wb := by
  simp only [refA,refC,refW,nodes,get_ofFn _ hi,ref_coeff _ _ _ hr,ref_curv _ _ _ hr,
    ref_weight _ _ _ hr]
  have hn : i/65 ≤ 18 := by omega
  have hj : i%65 ≤ 64 := by omega
  exact ⟨(D.sum_bounds hn hj r).1,(D.sum_bounds hn hj r).2,D.w_bound hn hj hr⟩

theorem Data.ref_product (D : Data) {j i : ℕ} (hj : j < 1235) (hi : i < 1536) :
    Within (refJ j i) maxCoeff := by
  have w := (D.ref_bounds hj (by omega : i/24 < 64)).2.2
  have a := (D.ref_bounds hj (by omega : i%24 < 64)).1
  exact w.times a (by decide)

theorem tail_valid (n j : ℕ) :
    ok (node n j).tail = true ∧ 0 ≤ (node n j).tail.hi := by
  have hp {x : I} (h : ok x=true) : 0 ≤ (absI x).hi := by
    have := show x.lo ≤ x.hi from of_decide_eq_true h
    simp only [absI,h,Bool.not_true,Bool.false_eq_true,if_false]
    split_ifs <;> (try simp only [neg]) <;> omega
  rw [ref_tail]
  obtain ⟨r,t⟩ := aVal_ok n j 256
  refine ⟨ok_add (ok_abs r) (ok_abs t),?_⟩
  simp only [add,ok_abs r,ok_abs t,Bool.true_and,if_true]
  exact add_nonneg (hp r) (hp t)

theorem band_valid (x : I) : ok (signedBand x)=true := by
  exact decide_eq_true (show min 0 x.lo ≤ max 0 x.hi from (min_le_left _ _).trans (le_max_left _ _))

theorem high_valid (n r : ℕ) (hr : r < 64) : ok (highRow n)[r]! = true := by
  rw [ref_high _ _ hr]
  exact sum_valid (fun _ _ => band_valid _)

end TrackGrams
