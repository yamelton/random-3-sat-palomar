module
public import TrackPanels.Hull
import all TrackPanels.Hull
public import TrackPanels.Rounding
import all TrackPanels.Rounding
@[expose] public section


/-! The two-sided secant interpolation in the printed trial is enclosed
by the interval calculation. The high secant also bounds the low endpoint
and ensures that all clipping guards succeed. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open SurveyPropagation.TrialLaw (Face faceLow faceHigh)

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {k i j : ℕ} {a : Box}

def sample (a : Box) (j : ℕ) := interpolated a segments[j]!

def Matches (k i j : ℕ) (v : I) := ∃ x y,
    faceEnvelope D (faces k i) j = some (x,y) ∧
    0 < y ∧ y ≤ room j ∧ 0 ≤ v.lo ∧ qLo v ≤ x ∧ qEncloses v y

theorem Valid.knots (v : Valid k) (hi : i<count k) (sp : Spans a k i) (hj : j<64) :
    qEncloses a[j]! (faceLow (faces k i)[j]! D) ∧
    qEncloses a[j]! (faceHigh (faces k i)[j]! D) := by
  obtain ⟨low,high⟩ := sp j hj
  have t := (v.strict hi hj).2.le
  exact ⟨⟨low,t.trans high⟩,⟨low.trans t,high⟩⟩

private theorem opt_eq {α : Type} [Inhabited α] (arr : Array α) (j : ℕ) (h : j<arr.size) :
    arr[j]? = some arr[j]! := by
  rw [getElem?_pos arr j h,getElem!_pos arr j h]

private theorem getFace (k i : ℕ) (hj : j<64) :
    (faces k i)[j]? = some (faces k i)[j]! := by
  have t : j < (faces k i).size := by rwa [faces_size]
  exact opt_eq (faces k i) j t

private theorem faceOrder (k i : ℕ) (hj : j<64) :
    (faces k i)[j]!.1 = orders[j]! := by rw [faces_get k i hj]

private def chord (s : Interp) (x y : ℚ) : ℚ :=
  (x*s.fromLeft + y*s.fromRight)/s.length

private def linear (s : Interp) (a : Box) :=
  overNat (add (scale a[s.l]! s.fromLeft) (scale a[s.u]! s.fromRight)) s.length

private theorem chord_contains {s : Interp} {x y : ℚ} (len : 0<s.length)
    (l : qEncloses a[s.l]! x) (r : qEncloses a[s.u]! y) :
    qEncloses (linear s a) (chord s x y) :=
  q_div (q_add (q_scale l _) (q_scale r _)) len

private theorem chord_pos {s : Interp} {x y : ℚ} (len : 0<s.length)
    (A : 0<s.fromLeft) (B : 0<s.fromRight) (l : 0<x) (r : 0<y) : 0<chord s x y := by
  unfold chord
  positivity

private theorem chord_le {s : Interp} {x y z : ℚ} (len : 0<s.length)
    (sum : s.fromLeft+s.fromRight=s.length) (l : x≤z) (r : y≤z) : chord s x y≤z := by
  rw [chord,div_le_iff₀ (by exact_mod_cast len : (0:ℚ)<s.length)]
  rw [←sum,Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _))

private theorem lookup_exact {s : Interp} (k i j : ℕ) (eq : segments[j]! = s)
    (il : s.l<64) (ord : orders[s.l]! = j+1) :
    faceEnvelope D (faces k i) j = some
      (faceLow (faces k i)[s.l]! D,faceHigh (faces k i)[s.l]! D) := by
  simp only [faceEnvelope,eq,getFace k i il,Option.bind_eq_bind,Option.bind_some,
    faceOrder k i il,ord,if_true]
  rfl

private theorem lookup_between {s : Interp} (k i j : ℕ) (eq : segments[j]! = s)
    (il : s.l<64) (iu : s.u<64) (ip : s.prior<64)
    (pl : orders[s.prior]! < orders[s.l]!) (lh : orders[s.l]! < j+1)
    (hu : j+1 < orders[s.u]!) :
    faceEnvelope D (faces k i) j = some
      (max 0 (secLow D (j+1) (faces k i)[s.prior]! (faces k i)[s.l]! (faces k i)[s.u]!),
        secHigh D (j+1) (faces k i)[s.l]! (faces k i)[s.u]!) := by
  simp only [faceEnvelope,eq,getFace k i il,getFace k i iu,getFace k i ip,
    Option.bind_eq_bind,Option.bind_some,faceOrder k i il,faceOrder k i iu,faceOrder k i ip,
    if_neg lh.ne,guard,decide_eq_true pl,decide_eq_true lh,decide_eq_true hu,
    Bool.and_self,if_true,pure_bind]
  rfl

private theorem chord_sec {s : Interp} (k i j : ℕ)
    (il : s.l<64) (iu : s.u<64) (ip : s.prior<64)
    (lh : orders[s.l]! < j+1) (hu : j+1 < orders[s.u]!)
    (A : s.fromLeft = orders[s.u]! - (j+1))
    (B : s.fromRight = j+1 - orders[s.l]!)
    (L : s.length = orders[s.u]! - orders[s.l]!) :
    let l := (faces k i)[s.l]!
    let r := (faces k i)[s.u]!
    let p := (faces k i)[s.prior]!
    let C := curvatureRatio orders[s.l]! (j+1) orders[s.u]! orders[s.prior]!
    secHigh D (j+1) l r = chord s (faceHigh l D) (faceHigh r D) ∧
    secLow D (j+1) p l r = chord s (faceLow l D) (faceLow r D) - C * faceHigh p D := by
  simp only [secHigh,secLow,chord,curvatureRatio,faceOrder k i il,faceOrder k i iu,faceOrder k i ip,
    A,B,L,Nat.cast_sub hu.le,Nat.cast_sub lh.le,Nat.cast_sub (lh.trans hu).le]
  constructor <;> ring

private theorem curvature_nonneg {l h r p : ℕ} (a : l<h) (b : h<r) :
    0≤curvatureRatio l h r p := by
  exact div_nonneg
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast a.le)) (sub_nonneg.mpr (by exact_mod_cast b.le)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem correction {t : I} {c x : ℚ} {b : I} (hc : qEncloses t c)
    (hc0 : 0≤c) (hb : qEncloses b x) (hx : 0≤x) :
    let err := mul t (upperPt b)
    ok err=true ∧ qEncloses ⟨-err.hi,0⟩ (-(c*x)) ∧ qEncloses ⟨-err.hi,0⟩ 0 := by
  have e := q_mul hc (q_upper (q_valid hb))
  have top := (mul_le_mul_of_nonneg_left hb.2 hc0).trans e.2
  have nonneg := mul_nonneg hc0 hx
  exact ⟨q_valid e,q_negErr top nonneg,q_omitErr (nonneg.trans top)⟩

theorem matched (v : Valid k) (p : Profile) (hi : i<count k) (supp : Support a)
    (sp : Spans a k i) (hj : j<headSize) : Matches k i j (sample a j) := by
  let s := segments[j]!
  let l := (faces k i)[s.l]!
  let r := (faces k i)[s.u]!
  let C := curvatureRatio orders[s.l]! (j+1) orders[s.u]! orders[s.prior]!
  have desc := p.shape ⟨j,hj⟩
  simp only [segmentTest,decide_eq_true_eq,Nat.add_sub_cancel] at desc
  change s.l<64 ∧ s.u<64 ∧ s.prior<64 ∧
    (if s.l=s.u then orders[s.l]! = j+1 else
      orders[s.prior]! < orders[s.l]! ∧ orders[s.l]! < j+1 ∧ j+1<orders[s.u]! ∧
      s.fromLeft=orders[s.u]!-(j+1) ∧ s.fromRight=j+1-orders[s.l]! ∧
      s.length=orders[s.u]!-orders[s.l]! ∧ qEncloses s.curvature C) at desc
  obtain ⟨il,iu,ip,desc⟩ := desc
  have left : faceHigh l D ≤ room j := by
    refine (p.high v hi il).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact Nat.cast_le.mpr (le_max_left _ _)
  have right : faceHigh r D ≤ room j := by
    refine (p.high v hi iu).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact Nat.cast_le.mpr (le_max_right _ _)
  obtain ⟨ll,hl⟩ := v.knots hi sp il
  obtain ⟨lr,hr⟩ := v.knots hi sp iu
  have posL := (v.strict hi il).1
  have posR := (v.strict hi iu).1
  change Matches k i j (interpolated a s)
  by_cases same : s.l=s.u
  · rw [if_pos same] at desc
    rw [interpolated,if_pos same]
    exact ⟨_,_,lookup_exact k i j rfl il desc,posL,left,supp.nonneg _ il,ll.1,hl⟩
  rw [if_neg same] at desc
  obtain ⟨pl,lh,hu,A,B,L,curv⟩ := desc
  have len : 0<s.length := L ▸ Nat.sub_pos_of_lt (lh.trans hu)
  have al : 0<s.fromLeft := A ▸ Nat.sub_pos_of_lt hu
  have ar : 0<s.fromRight := B ▸ Nat.sub_pos_of_lt lh
  have sum : s.fromLeft+s.fromRight=s.length := by omega
  have x := chord_contains len ll lr
  have y := chord_contains len hl hr
  have y0 := chord_pos len al ar posL posR
  have y1 := chord_le len sum left right
  have c0 := curvature_nonneg (p:=orders[s.prior]!) lh hu
  obtain ⟨good,u,w⟩ := correction curv c0 (v.knots hi sp ip).2 (v.strict hi ip).1.le
  have high := q_add y w
  rw [add_zero] at high
  have low := q_add x u
  rw [←sub_eq_add_neg] at low
  obtain ⟨ehi,elo⟩ := chord_sec k i j il iu ip lh hu A B L
  refine ⟨_,_,lookup_between k i j rfl il iu ip pl lh hu,?_⟩
  rw [ehi,elo,interpolated,if_neg same,if_pos good]
  exact ⟨y0,y1,q_capped_nonneg high,q_capped_lower low,
    q_capped high y0.le (y1.trans (p.room_le_one hj))⟩

end TrackPanels

