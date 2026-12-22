module
public import SPAnalysis.FeatureTableFacts
import all SPAnalysis.FeatureTableFacts
public import SPAnalysis.Products
import all SPAnalysis.Products
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped Interval
namespace SPA.Global

private def divided (h : ℕ) (p : List ℝ) := p.mapIdx fun i x => x/((i+h+1:ℕ):ℝ)

private theorem divided_cons (h : ℕ) (a : ℝ) (p : List ℝ) :
    divided h (a::p)=a/(h+1:ℕ)::divided (h+1) p := by
  simp only [divided,List.mapIdx_cons,Nat.zero_add]
  congr 1
  have shift (i : ℕ) : i + 1 + h + 1 = i + (h + 1) + 1 := by omega
  simp only [shift]

private theorem poly_cont (p : List ℝ) : Continuous fun t => polynomialValue t p := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem primitive_integral (p : List ℝ) (b : ℝ) (h : ℕ) :
    (∫ t in (0:ℝ)..b,t^h*polynomialValue t p)=b^(h+1)*polynomialValue b (divided h p) := by
  induction p generalizing h with
  | nil => simp [polynomialValue,divided]
  | cons a xs ih =>
    have e (t : ℝ) : t^h*polynomialValue t (a::xs)=a*t^h+t^(h+1)*polynomialValue t xs := by
      rw [polynomialValue,pow_succ]; ring
    have pcon : Continuous fun t : ℝ => t^(h+1)*polynomialValue t xs :=
      (continuous_id.pow _).mul (poly_cont xs)
    simp_rw [e,intervalIntegral.integral_add (f:=fun t : ℝ => a*t^h) (g:=fun t => t^(h+1)*polynomialValue t xs)
      ((continuous_const.mul (continuous_id.pow h)).intervalIntegrable ..) (pcon.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,integral_pow,ih,divided_cons,polynomialValue]
    simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_succ]
    rw [pow_succ b (h+1)]; ring

private theorem divided_boxes (h : ℕ) {p : List I} {xs : List ℝ} (hpx : List.Forall₂ I.Contains p xs) :
    List.Forall₂ I.Contains (p.mapIdx (fun i v => overNat v (i+h+1))) (divided h xs) := by
  induction hpx generalizing h with
  | nil => exact .nil
  | cons h0 _ ih =>
    simpa only [List.mapIdx_cons,divided_cons,Nat.zero_add,
      show ∀ i : ℕ,i+1+h+1=i+(h+1)+1 by intro i; omega] using
      List.Forall₂.cons (I.contains_overNat h0 (Nat.succ_pos h)) (ih (h+1))

private theorem horner_box {v : I} {t : ℝ} (ht : v.Contains t) {p : List I} {xs : List ℝ}
    (hpx : List.Forall₂ I.Contains p xs) :
    (p.foldr (fun c a => add c (mul v a)) zero).Contains (polynomialValue t xs) := by
  induction hpx with
  | nil => simpa [zero,polynomialValue] using I.contains_whole 0
  | cons hh _ ih => exact I.contains_add hh (I.contains_mul ht ih)

theorem checked_primitive {p : ThreeBox.Box} {xs : List ℝ} (hp : List.Forall₂ I.Contains p.toList xs)
    {v : I} {t : ℝ} (ht : v.Contains t) :
    (primitive (p.mapIdx (fun i c => overNat c (i+1))) v).Contains (∫ u in (0:ℝ)..t,polynomialValue u xs) := by
  have h := primitive_integral xs t 0
  simp only [pow_zero,one_mul,zero_add,pow_one] at h
  rw [h,primitive]
  apply I.contains_mul ht
  have hp' := divided_boxes 0 hp
  rw [←Array.foldr_toList,Array.toList_mapIdx]
  simpa only [Nat.add_zero] using horner_box ht hp'

theorem checked_cell_average (n d : ℕ) (r : Fin d) {a b : ℝ} (a0 : 0≤a) (ab : a≤b) {lo hi : I}
    (l : lo.Contains a) (u : hi.Contains b) :
    let row := (features n d)[r.val]!.mapIdx (fun i c => overNat c (i+1))
    (scale (sub (primitive row hi) (primitive row lo)) mesh).Contains
      ((mesh:ℝ)*∫ t in a..b,gramFeature n (r.val+1) t) := by
  let xs := rowReals n (r.val+1)
  have hp := checked_feature_coefficients n d r
  have diff := I.contains_sub (checked_primitive hp u) (checked_primitive hp l)
  have eqn := intervalIntegral.integral_add_adjacent_intervals ((poly_cont xs).intervalIntegrable (μ:=volume) 0 a)
    ((poly_cont xs).intervalIntegrable (μ:=volume) a b)
  have vals : (∫ t in a..b, polynomialValue t xs)=∫ t in a..b,gramFeature n (r.val+1) t := by
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t ht => row_value n r.val (a0.trans_lt (by rw [uIoc_of_le ab] at ht; exact ht.1))
  have e : (∫ t in (0:ℝ)..b,polynomialValue t xs)-(∫ t in (0:ℝ)..a, polynomialValue t xs)=
      ∫ t in a..b, gramFeature n (r.val+1) t := by linarith only [eqn,vals]
  rw [←e,mul_comm (mesh:ℝ)]; exact I.contains_scale diff mesh

end SPA.Global
