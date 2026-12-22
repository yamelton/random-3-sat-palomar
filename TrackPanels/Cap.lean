module
public import TrackPanels.Loops
import all TrackPanels.Loops
@[expose] public section


/-! The order-wise bound in the probe follows from the construction of
the upper endpoints. It also holds for the default box on failed input. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open PanelChecks (Panel Panels)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem bindOk {α β} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp h

private theorem guardOk {α} {cond : Prop} [Decidable cond] {x : Option α} {y : α}
    (h : (do guard cond; x) = some y) : cond ∧ x = some y := by
  by_cases hc : cond
  · exact ⟨hc,by simpa [guard,hc] using h⟩
  · simp [guard,hc] at h

private theorem runOk {S : Type} (P : ℕ → S → Prop)
    (step : ℕ → S → Option (ForInStep S))
    (next : ∀ i s y, P i s → step i s = some y → ∃ z, y = .yield z ∧ P (i+1) z)
    (i n : ℕ) {s out : S} (p : P i s)
    (e : forIn (m:=Option) (List.range' i n 1) s step = some out) :
    P (i+n) out := by
  induction n generalizing s i with
  | zero =>
    have : s = out := by simpa using e
    subst out
    exact p
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons] at e
    obtain ⟨y,h,e⟩ := bindOk e
    obtain ⟨z,rfl,p⟩ := next i s y p h
    rw [show i+(n+1)=i+1+n by omega]
    exact ih (i+1) p e

private theorem familyLoopK (k : ℕ) (data : Panels) (start width den n : ℕ)
    (ds : Array Domain) (e : familyLoop k data start width den n = some ds) :
    ∀ d ∈ ds, d.k = k := by
  unfold familyLoop at e
  obtain ⟨_,e⟩ := guardOk e
  rw [bind_pure,Std.Legacy.Range.forIn_eq_forIn_range'] at e
  let P := fun (_ : ℕ) (s : Array Domain) => ∀ d ∈ s, d.k = k
  refine runOk P (familyStep k data start width den) ?_ _ _ (by simp [P]) e
  intro i s y hs hy
  unfold familyStep at hy
  obtain ⟨_,hy⟩ := guardOk hy
  obtain ⟨⟨b,t⟩,_,hy⟩ := bindOk hy
  obtain ⟨_,hy⟩ := guardOk hy
  have eq := (Option.some.inj hy).symm
  refine ⟨_,eq,?_⟩
  intro d hd
  rcases Array.mem_push.mp hd with hd | rfl
  · exact hs d hd
  · rfl

theorem familyK {k : ℕ} {ds : Array Domain} (e : panelFamily k = some ds)
    (i : ℕ) (hi : i < ds.size) : ds[i]!.k = k := by
  rw [getElem!_pos ds i hi]
  have h : ∀ d ∈ ds, d.k = k := by
    rw [family_eq] at e
    obtain ⟨data,_,e⟩ := bindOk e
    unfold parsed at e
    by_cases hk : k=3
    · rw [if_pos hk] at e
      exact familyLoopK _ _ _ _ _ _ _ e
    · rw [if_neg hk] at e
      exact familyLoopK _ _ _ _ _ _ _ e
  exact h ds[i] (Array.getElem_mem hi)

private theorem ceil_bound (a b : ℤ) (hb : 0 < b) :
    ceilDiv a b * b < a + b := by
  have t := Int.lt_ediv_add_one_mul_self (-a) hb
  rw [add_mul,one_mul] at t
  rw [ceilDiv,neg_mul]
  omega

private theorem cap_int (h : ℕ) (hh : h ≤ headSize) (v : I) :
    (upperPt (capHead (inverseCap 3) h v)).hi * (h:ℤ) ≤ 2*unit := by
  have nonneg : 0 ≤ 2*unit := by decide
  have hv : (boundOf (inverseCap 3) h).hi * (h:ℤ) ≤ 2*unit := by
    by_cases h0 : h=0
    · simp [h0,nonneg]
    by_cases h1 : h=1
    · subst h
      decide
    rw [boundOf,if_neg h1,overNat]
    split
    · have hpos : (0:ℤ) < 2*(h:ℤ) := by omega
      push_cast
      have q := ceil_bound (sub (inverseCap 3) one).hi (2*(h:ℤ)) hpos
      rw [mul_left_comm] at q
      have ub : (sub (inverseCap 3) one).hi + 2*(headSize:ℤ) ≤ 4*unit := by decide
      omega
    · change 0 * (h:ℤ) ≤ _
      simpa using nonneg
  unfold upperPt
  split
  · simp only [capHead,minI]
    split
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Int.natCast_nonneg h)).trans hv
    · simpa [invalid] using nonneg
  · simpa [invalid] using nonneg

private def B (j : ℕ) (v : I) := v.hi * ((j:ℤ)+1) ≤ 2*unit

private theorem cap_loop {hull : Box} {s : Heads}
    (e : forIn (m:=Option) [1:headSize+1] initHeads (headStep (inverseCap 3) hull) = some s)
    (j : ℕ) (hj : j < headSize) : B j s.1[j]! := by
  let P (i : ℕ) (t : Heads) := t.1.size+1=i ∧ ∀ l < t.1.size, l < headSize → B l t.1[l]!
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  have next (i : ℕ) (t : Heads) (y : ForInStep Heads) (ht : P i t)
      (hy : headStep (inverseCap 3) hull i t = some y) : ∃ z, y = .yield z ∧ P (i+1) z := by
    obtain ⟨sz,old⟩ := ht
    unfold headStep at hy
    obtain ⟨_,hy⟩ := guardOk hy
    refine ⟨_,(Option.some.inj hy).symm,?_⟩
    refine ⟨by simp [sz],?_⟩
    intro l hl head
    rw [getElem!_pos _ l hl]
    simp only [Array.size_push] at hl
    by_cases lt : l < t.1.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos _ l lt]
      exact old l lt head
    have eq : l=t.1.size := by omega
    subst l
    rw [Array.getElem_push_eq]
    unfold B
    rw [←Nat.cast_add_one,sz]
    exact cap_int i (by omega) _
  have ok := runOk P _ next _ _ (by simp [P,initHeads]) e
  have h : s.1.size=headSize := by
    have sz := ok.1
    simp [Std.Legacy.Range.size] at sz
    omega
  exact ok.2 j (h ▸ hj) hj

private theorem cap_group {ds : Array Domain} {i n : ℕ} {b : MomentBounds}
    (pd : panelFamily 3 = some ds) (g : boundsGroup ds i n = some b)
    (j : ℕ) (hj : j<headSize) : B j b.upper[j]! := by
  rw [group_eq] at g
  obtain ⟨h,g⟩ := guardOk g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hull,_,g⟩ := bindOk g
  obtain ⟨s,e,g⟩ := bindOk g
  rw [familyK pd i (by omega)] at e
  unfold finishGroup at g
  obtain ⟨_,g⟩ := guardOk g
  rw [← Option.some.inj g]
  exact cap_loop e j hj

private theorem cap_panel (i j : ℕ) (hj : j<headSize) :
    B j (panelBounds 3 i).upper[j]! := by
  unfold panelBounds
  cases h : groupBox 3 i with
  | none =>
    change B j (#[] : Array I)[j]!
    rw [getElem!_neg _ j (by simp)]
    change (0:ℤ)*_ ≤ 2*unit
    rw [zero_mul]
    decide
  | some b =>
    unfold groupBox at h
    obtain ⟨ds,pd,g⟩ := bindOk h
    exact cap_group pd g j hj

theorem passed098 :
    decide (((List.range headSize).all fun j => decide
      (qHi (panelBounds 3 33).upper[j]! * ((j:ℚ)+1) ≤ 2)) = true) = true := by
  apply decide_eq_true
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  unfold qHi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast I.int_unit_pos : (0:ℚ)<unit)]
  have w := cap_panel 33 j (List.mem_range.mp hj)
  unfold B at w
  exact_mod_cast w

#print axioms passed098
end TrackPanels
