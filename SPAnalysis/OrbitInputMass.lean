module
public import CertifiedDecision
public import SPAnalysis.OrbitInputTrace
import all SPAnalysis.OrbitInputTrace
public meta import SPAnalysis.OrbitInputTrace
public import SPAnalysis.OrbitDomain
import all SPAnalysis.OrbitDomain
public meta import SPAnalysis.OrbitDomain
@[expose] public section


noncomputable section
namespace SPA.Global
open SurveyPropagation ThreeBox Grid Set
open scoped NNReal
set_option maxRecDepth 8000

private theorem recip_flags (u : I) (good : ok (recipPos u)=true) : ok u=true ∧ 0<u.lo := by
  by_contra bad
  have h : (ok u && decide (u.lo>0))≠true := fun q => bad ⟨(Bool.and_eq_true_iff.mp q).1,of_decide_eq_true (Bool.and_eq_true_iff.mp q).2⟩
  rw [recipPos,if_neg h] at good; contradiction

private theorem pos_exp_from_sub (a u : I) (good : ok (sub a u)=true) : ok u=true := by
  by_contra! h
  have inv : ¬u.lo≤u.hi := by simpa [ok] using h
  simp [sub,neg,add,invalid,ok,inv] at good

/-- Each passing orbit box gives a bound on the infinite warning tail, the
actual exponential field moment and the inverse moment after one update. -/
theorem input_mass {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    {d : Domain} (D : DomainFacts k i d) {b : Box} {v : InputBox} (tr : InputTrace b d v)
    {x : SurveyPropagation.Law} (mx : MomentBox b x) (fin : finiteInverse x) (cap : inverseMoment x≤(groupCap k:ℝ)) :
    (SurveyPropagation.moment x 256)^(k-2)/2*(inverseMoment x-∑ j ∈ Finset.range (256+1),SurveyPropagation.moment x j)≤value v.tail ∧
    Real.exp ((countRate k t.toNNReal:ℝ)*Common.warningTail k x)≤5 ∧
    finiteInverse (update k (by omega) t.toNNReal x) ∧ inverseMoment (update k (by omega) t.toNNReal x)≤(groupCap k:ℝ) := by
  let T := inputTail b d tr.lo
  let L := ∑ j ∈ Finset.range 256,(denseCell b j).lower
  let P := ∑ j ∈ Finset.range 256,if j=0 then 0 else (denseCell b j).upper^(k-1)
  have pref := prefix_enclosures mx (d.k-1) 256 (by decide) tr.sum_ok
  rw [D.same_k] at pref
  let top := (b[63]!).upper
  have back : b.back! = b[63]! := by simp [Array.back!,tr.length]
  have tailBox : T.Contains (top^(k-2)*((groupCap k:ℝ)-1-L)/2) := by
    have last := mx 63 (by decide)
    have u := endpoint_upper b[63]! (I.valid_of_contains last)
    have o : one.Contains (1:ℝ) := by simpa [one] using I.contains_whole 1
    have z := I.contains_overNat (I.contains_mul (I.contains_powI u (k-2)) (I.contains_sub (I.contains_sub D.cap o) pref.1)) (by decide : 0<2)
    simpa only [T,inputTail,back,D.same_k,show k-1-1=k-2 by omega] using! z
  have actual_tail := orbit_tail_bound (k:=k) (by omega) fin cap mx
  have bound : (∑' j : ℕ,(SurveyPropagation.moment x (256+j+1))^(k-1))≤T.upper := by
    apply actual_tail.trans
    exact le_trans (le_of_eq (by dsimp only [top,L]; ring)) tailBox.2
  have upperTail := endpoint_upper T (I.valid_of_contains tailBox)
  have tail_coarse := coarse_contains (I.upper_mem (I.valid_of_contains tailBox))
  have budget := orbit_tail_budget (k:=k) (by omega) fin cap mx
  have budget' := budget.trans (le_trans (le_of_eq (by dsimp only [top,L]; ring)) tailBox.2)
  refine ⟨tr.tail ▸ budget'.trans tail_coarse.2,?_⟩
  let R := inputRate d
  let lam := R.upper/2
  let ρ := countRate k t.toNNReal
  have rate : R.Contains (t*k) := domain_rate hk i D ht
  have tpos := density_pos k (by omega) t (domain_of_region hk i ht)
  have lh : (inputLambda d).Contains lam := I.contains_overNat (endpoint_upper R (I.valid_of_contains rate)) (by decide : 0<2)
  have rr : (ρ:ℝ)≤lam := by
    dsimp only [ρ,countRate,lam]
    push_cast; rw [Real.coe_toNNReal _ tpos.le]
    linarith only [rate.2,mul_comm t (k:ℝ)]
  let F := inputF d tr.ps T
  have fOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tr.boundedF).1).1
  have flags := recip_flags _ fOK
  have arg := I.contains_neg (I.contains_mul lh (I.contains_add pref.2 upperTail))
  have fbox : F.Contains (Real.exp (lam*(P+T.upper))) := by
    have reciprocal := I.contains_recipPos (I.contains_expNeg arg flags.1) flags.2
    simpa only [Real.exp_neg,inv_inv] using! reciprocal
  have f5 := I.real_lt_of_below fbox (I.contains_whole 5) tr.boundedF
  have mass := orbit_warning_sum (k:=k) (by omega) fin mx bound
  have ew : Real.exp ((ρ:ℝ)*Common.warningTail k x)≤Real.exp (lam*(P+T.upper)) :=
    Real.exp_le_exp.mpr (mul_le_mul rr mass (tsum_nonneg (fun j => pow_nonneg (moment_nonneg _ _) _)) (ρ.coe_nonneg.trans rr))
  refine ⟨ew.trans (by simpa using f5.le), (inverse_update k (by omega) t.toNNReal x fin).1,?_⟩
  let V := inputInv b d F
  have vOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tr.boundedInv).1).1
  have denOK := pos_exp_from_sub _ _ vOK
  have first := mx 0 (by decide)
  have ord : orders[0]! = 1 := by record_decision
  rw [ord] at first
  have topI := I.contains_powI (endpoint_upper b[0]! (I.valid_of_contains first)) (k-1)
  have depr := I.contains_expNeg (I.contains_neg (I.contains_mul lh topI)) (by simpa only [D.same_k] using denOK)
  have oo : one.Contains (1:ℝ) := by simpa [one] using I.contains_whole 1
  have vc : V.Contains ((1:ℝ)+Real.exp (lam*(P+T.upper))-Real.exp (-(lam*(b[0]!).upper^(k-1)))) := by
    simpa only [V,inputInv,D.same_k] using I.contains_sub (I.contains_add oo fbox) depr
  have bo : below V (inverseCap d.k)=true := tr.boundedInv
  rw [D.same_k] at bo
  have endcap := I.real_lt_of_below vc D.cap bo
  have compare := mul_le_mul rr (pow_le_pow_left₀ (moment_nonneg x 1) first.2 (k-1))
    (pow_nonneg (moment_nonneg _ _) _) (ρ.coe_nonneg.trans rr)
  have small := Real.exp_le_exp.mpr (neg_le_neg compare)
  rw [(inverse_update k (by omega) t.toNNReal x fin).2]
  change 1+Real.exp ((ρ:ℝ)*Common.warningTail k x) - Real.exp (-(ρ:ℝ)*(SurveyPropagation.moment x 1)^(k-1))≤_
  rw [neg_mul]; linarith only [ew,endcap,small]

end SPA.Global
