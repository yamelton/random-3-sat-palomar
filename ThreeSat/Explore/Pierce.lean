module
public import ThreeSat.Matching.Pop
import all ThreeSat.Matching.Pop
@[expose] public section


/-! Conditional on a prescribed edge of the wiring, the remaining matching
is uniform in the reduced pools. The edge probability is exact. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore
variable {A B I : Type} [Fintype I]
    {a : A → I} {b : B → I} {s : Finset A} {t : Finset B}
    {p : A} {q : B} {i : I} {m : I → ℕ} {r : Edges A B}

omit [Fintype I] in
theorem hist_remove {a : A → I} (hp : p ∈ s) (ha : a p = i) :
    hist a (s.erase p) + unitCount i = hist a s := by
  subst i
  exact funext (erase_hist _ hp)

theorem puncture_count (hp : p ∈ s) (hq : q ∈ t) (ha : a p = i) (hb : b q = i) :
    (batch a b (s.erase p) (t.erase q) m).card * (hist a s i * hist b t i) =
      (batch a b s t (m + unitCount i)).card * (m i + 1) := by
  have H (f : A → I) (x : A) (hx : x ∈ s) (he : f x = i) :
      ways (hist f (s.erase x)) m * hist f s i = ways (hist f s) (m + unitCount i) := by
    have hu := ways_extend (hist f s) (unitCount i) m
    rw [← hist_remove hx he,add_tsub_cancel_right,ways_unit,add_comm (unitCount i) m,
      hist_remove hx he] at hu
    exact hu
  have G : ways (hist b (t.erase q)) m * hist b t i = ways (hist b t) (m + unitCount i) := by
    have hu := ways_extend (hist b t) (unitCount i) m
    rw [← hist_remove hq hb,add_tsub_cancel_right,ways_unit,add_comm (unitCount i) m,
      hist_remove hq hb] at hu
    exact hu
  apply Nat.eq_of_mul_eq_mul_right (fact_pos m)
  rw [mul_right_comm _ _ (fact m),batch_count,mul_right_comm _ _ (fact m),mul_assoc _ (fact m),
    ← fact_succ,batch_count,← H a p hp ha,← G]
  ring

theorem puncture_room (hp : p ∈ s) (hq : q ∈ t) (ha : a p = i) (hb : b q = i)
    (h : (batch a b s t (m + unitCount i)).Nonempty) :
    (batch a b (s.erase p) (t.erase q) m).Nonempty := by
  obtain ⟨hl,hr⟩ := exists_batch.mp h
  rw [← hist_remove hp ha] at hl
  rw [← hist_remove hq hb] at hr
  exact exists_batch.mpr ⟨le_of_add_le_add_right hl,le_of_add_le_add_right hr⟩

omit [Fintype I] in
theorem erase_ok (h : Fills a b s t (m + unitCount i) r) (he : (p,q) ∈ r) (ha : a p = i) :
    Fills a b (s.erase p) (t.erase q) m (r.erase (p,q)) := by
  have hh := (h.remove (mem_part.mpr ⟨he,ha⟩)).1
  refine ⟨⟨?_,hh.first,hh.second⟩,hh.agree,hh.count⟩
  intro f hf
  obtain ⟨hn,hr⟩ := mem_erase.mp hf
  obtain ⟨hl,hr'⟩ := mem_product.mp (h.inside hr)
  exact mem_product.mpr ⟨mem_erase.mpr ⟨fun h₀ => hn (h.first hr he h₀),hl⟩,
    mem_erase.mpr ⟨fun h₀ => hn (h.second hr he h₀),hr'⟩⟩

omit [Fintype I] in
theorem close_ok (hp : p ∈ s) (hq : q ∈ t) (ha : a p = i) (hb : b q = i)
    (h : Fills a b (s.erase p) (t.erase q) m r) :
    Fills a b s t (m + unitCount i) (insert (p,q) r) ∧ (p,q) ∉ r := by
  have hh : Fills a b s t m r :=
    ⟨⟨h.inside.trans (product_subset_product (erase_subset _ _) (erase_subset _ _)),h.first,h.second⟩,
      h.agree,h.count⟩
  have hx : (p,q) ∈ choices a b s t i r := by
    rw [mem_choices]
    refine ⟨mem_product.mpr ⟨?_,?_⟩,ha,hb⟩
    · exact mem_sdiff.mpr ⟨hp,fun hn => notMem_erase _ _ (h.left_subset hn)⟩
    · exact mem_sdiff.mpr ⟨hq,fun hn => notMem_erase _ _ (h.right_subset hn)⟩
  exact ⟨(hh.restore hx).1,fresh (mem_choices.mp hx).1⟩


theorem linked (hp : p ∈ s) (hq : q ∈ t) (ha : a p = i) (hb : b q = i)
    (h : (batch a b s t (m + unitCount i)).Nonempty) (f : Edges A B → ℝ) :
    (Law.draw (batch a b s t (m+unitCount i))).E (fun r => ind ((p,q) ∈ r) * f r) =
      ((m i:ℝ)+1) / ((hist a s i:ℝ)*hist b t i) *
      (Law.draw (batch a b (s.erase p) (t.erase q) m)).E (fun r => f (insert (p,q) r)) := by
  let S := batch a b s t (m + unitCount i)
  let U := batch a b (s.erase p) (t.erase q) m
  have hn := puncture_room hp hq ha hb h
  have hj : ∑ r ∈ S, ind ((p,q) ∈ r) * f r = ∑ r ∈ U, f (insert (p,q) r) := by
    simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter]
    refine sum_nbij' (fun r => r.erase (p,q)) (insert (p,q)) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      exact mem_batch.mpr (erase_ok (mem_batch.mp hr) he ha)
    · intro r hr
      exact mem_filter.mpr ⟨mem_batch.mpr (close_ok hp hq ha hb (mem_batch.mp hr)).1,
        mem_insert_self _ _⟩
    · exact fun _ hr => insert_erase (mem_filter.mp hr).2
    · exact fun _ hr => erase_insert (close_ok hp hq ha hb (mem_batch.mp hr)).2
    · exact fun _ hr => congrArg f (insert_erase (mem_filter.mp hr).2).symm
  have h₁ : 0 < (U.card:ℝ) := by exact_mod_cast hn.card_pos
  have h₂ : 0 < (S.card:ℝ) := by exact_mod_cast h.card_pos
  have hc : (U.card:ℝ) * (hist a s i * (hist b t i:ℝ)) = S.card * ((m i:ℝ)+1) := by
    exact_mod_cast puncture_count (m := m) hp hq ha hb
  have h₃ : 0 < (hist a s i:ℝ)*(hist b t i:ℝ) := by
    exact pos_of_mul_pos_right (hc.symm ▸ mul_pos h₂ (by positivity)) h₁.le
  have he : ((m i:ℝ)+1) / ((hist a s i:ℝ)*hist b t i) = (U.card:ℝ)/S.card := by
    rw [div_eq_div_iff h₃.ne' h₂.ne',mul_comm,← hc]
  rw [Law.E_draw h,Law.E_draw hn,hj,he]
  change _ / (S.card:ℝ) = _ * (_ / (U.card:ℝ))
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ h₁.ne']

theorem linked_at [da : DecidableEq A] [db : DecidableEq B]
    (hp : p ∈ s) (hq : q ∈ t) (ha : a p = i) (hb : b q = i) (hi : 0 < m i)
    (h : (batch a b s t m).Nonempty) (f : Edges A B → ℝ) :
    (Law.draw (batch a b s t m)).E (fun r => ind ((p,q) ∈ r) * f r) =
      (m i:ℝ) / ((hist a s i:ℝ)*hist b t i) *
      (Law.draw (batch a b (s.erase p) (t.erase q) (m - unitCount i))).E
        (fun r => f (insert (p,q) r)) := by
  have ea : da = fun x y => Classical.propDecidable (x = y) :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have eb : db = fun x y => Classical.propDecidable (x = y) :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst da db
  let k := m - unitCount i
  have he : k + unitCount i = m := tsub_add_cancel_of_le (by
    intro j
    by_cases hj : i = j
    · subst j; simpa [unitCount] using! hi
    · simp [unitCount,hj])
  have hg := linked (m := k) hp hq ha hb (by rw [he]; exact h) f
  have hk : m i = k i + 1 := by simpa [unitCount] using congrFun he.symm i
  rw [he] at hg
  rw [hg,hk,Nat.cast_add,Nat.cast_one]

end ThreeSat.Explore
