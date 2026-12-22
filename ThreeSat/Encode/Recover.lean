module
public import ThreeSat.Encode.Plans
import all ThreeSat.Encode.Plans
@[expose] public section


/-! Reconstruction and the order ambiguity after the classes are erased. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

namespace Page
variable {A B K : Type} {n m : ℕ} {D : Plan A B K}
    {x y : Page A B n m} {f : Text n m}


theorem places_eq (h : x.extraR = y.extraR) : left x.order = left y.order := by
  ext q
  replace h := congrFun h q
  by_cases hx : q ∈ left x.order <;> by_cases hy : q ∈ left y.order <;>
    simp [extraR,hx,hy] at h ⊢

theorem same_partial (h : x.extraL D = y.extraL D) {v : Fin n} (hv : x.vars v ≠ y.vars v) :
    v ∉ (x.missingL D).image Prod.fst := by
  intro hi
  have he := congrFun h v
  rw [extraL,if_pos hi,extraL] at he
  split at he
  · exact hv (Option.some.inj he)
  · contradiction

theorem Fits.saturated (hx : x.Fits D) (hf : x.Extends D f) {v : Fin n}
    (h : v ∉ (x.missingL D).image Prod.fst) :
    x.deg D v = hist (fun q => (f q).1) (left x.order) v := by
  have he : hist Prod.fst (x.missingL D) v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp',hp''⟩ := mem_cell.mp hp
    exact h (mem_image.mpr ⟨_,hp',hp''⟩)
  rw [hx.histogram hf,Pi.sub_apply] at he
  have hh := (hx.filled hf).feasible.2
  rw [hist_bank] at hh
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp he) (hh v)

theorem deg_eq (hx : x.Fits D) (hy : y.Fits D) (hf : x.Extends D f) (hg : y.Extends D f)
    (h : x.extraL D = y.extraL D) (hr : x.extraR = y.extraR) : x.deg D = y.deg D := by
  funext v
  by_cases hv : x.vars v = y.vars v
  · exact congrArg D.width hv
  rw [hx.saturated hf (same_partial h hv),hy.saturated hg (same_partial h.symm (Ne.symm hv)),
    places_eq hr]

theorem recover (hd : D.Readable) (hx : x.Fits D) (hy : y.Fits D)
    (hf : x.Extends D f) (hg : y.Extends D f) (he : x.extras D = y.extras D)
    (ho : x.order = y.order) : x = y := by
  obtain ⟨hfl,hpr⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := Prod.mk.inj hpr
  let R (a a' : A) := ∃ v, x.vars v = a ∧ y.vars v = a'
  let S (b b' : B) := ∃ c, x.clauses c = b ∧ y.clauses c = b'
  have H := hd R S (by
    rintro a a' ⟨v,rfl,rfl⟩
    by_cases hv : x.vars v = y.vars v
    · exact .inl hv
    refine .inr ⟨congrFun (deg_eq hx hy hf hg hl hr) v,?_,?_⟩
    · have h := congrFun hfl v
      by_cases h₁ : D.terminal (x.vars v) <;> by_cases h₂ : D.terminal (y.vars v) <;>
        simp [flags,h₁,h₂] at h ⊢
    intro i hi
    have hu : (v,i) ∈ right x.order := by
      by_contra hn
      letI : DecidableEq (Socket n) := fun x y => Classical.propDecidable (x = y)
      exact same_partial hl hv (mem_image_of_mem Prod.fst
        (show (v,i) ∈ x.missingL D from mem_sdiff.mpr ⟨mem_bank.mpr hi,hn⟩))
    obtain ⟨q,hq⟩ := right_some.mp hu
    have hq' := ho ▸ hq
    refine ⟨congrArg Prod.snd ((hf _ _ hq).symm.trans (hg _ _ hq')),_,_,q.2,
      ⟨q.1,rfl,rfl⟩,hx.matchTag _ _ hq,hy.matchTag _ _ hq'⟩) (by
    rintro b b' ⟨c,rfl,rfl⟩
    by_cases hc : x.clauses c = y.clauses c
    · exact .inl hc
    right
    intro j
    have hu : (c,j) ∈ left x.order := by
      by_contra hn
      have h := congrFun hr (c,j)
      simp only [extraR,← ho,hn,↓reduceIte,Option.some.injEq] at h
      exact hc h
    obtain ⟨p,hp⟩ := left_some.mp hu
    have hp' := ho ▸ hp
    exact ⟨_,_,p.2,⟨p.1,rfl,rfl⟩,hx.width hp,hy.width hp',hx.matchTag _ _ hp,hy.matchTag _ _ hp'⟩)
  have he₁ : x.vars = y.vars := funext fun v => H.1 _ _ ⟨v,rfl,rfl⟩
  have he₂ : x.clauses = y.clauses := funext fun c => H.2 _ _ ⟨c,rfl,rfl⟩
  cases x; cases y
  rw [mk.injEq]
  exact ⟨he₁,he₂,ho⟩

def options (x : Page A B n m) (D : Plan A B K) (f : Text n m) :=
  batch (fun q => (f q).1) Prod.fst (left x.order) (bank (x.deg D))
    (hist (fun q => (f q).1) (left x.order))

theorem options_le (hx : x.Fits D) (hf : x.Extends D f) :
    (x.options D f).card ≤ fact (x.deg D) := by
  have hh := (hx.filled hf).feasible.2
  rw [hist_bank] at hh
  rw [options,full_card,hist_bank,fact]
  exact prod_le_prod' fun v _ => (Nat.descFactorial_eq_div (hh v)).le.trans (Nat.div_le_self _ _)

theorem options_mem (hx : x.Fits D) (hy : y.Fits D)
    (hf : x.Extends D f) (hg : y.Extends D f) (he : x.extras D = y.extras D) :
    y.order ∈ x.options D f := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj (Prod.mk.inj he).2
  rw [options,places_eq hr,deg_eq hx hy hf hg hl hr]
  exact mem_batch.mpr (hy.filled hg)

end Page
end ThreeSat.Encode
