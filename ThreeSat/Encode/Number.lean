module
public import ThreeSat.Encode.Plans
import all ThreeSat.Encode.Plans
@[expose] public section


/-! A uniformly random allocation of public classes to integer labels,
with a fixed bijection within the ranks of each class. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A : Type} [Fintype A] [Nonempty A] {n : ℕ}

def shuffle (n : ℕ) (u : A → ℕ) : Law (Fin n → A) :=
  Law.draw (labels (fun _ => ()) (fun _ => ()) univ u)

omit [Nonempty A] in
theorem shuffle_eq {u : A → ℕ} (h : ∑ a, u a = n) :
    hist (fun _ : Fin n => ()) univ = collect (fun _ => ()) u := by
  ext x
  simp [hist,cell,collect,h]

theorem shuffle_H {u : A → ℕ} (h : ∑ a, u a = n) :
    (shuffle n u).H = log (n.factorial:ℝ) - log (fact u) := by
  rw [shuffle,labels_entropy (shuffle_eq h)]
  simp [fact,hist,cell]

theorem shuffle_pos {u : A → ℕ} (h : ∑ a, u a = n) {c : Fin n → A}
    (hc : 0 < (shuffle n u).atom c) : hist c univ = u :=
  (mem_labels.mp ((Law.draw_pos (labels_exist.mpr (shuffle_eq h)) _).mp hc)).count

omit [Nonempty A]
variable (c : Fin n → A) [NeZero n]

theorem num_exists : ∃ f : A × ℕ → Fin n,
    (∀ v ∈ bank (hist c univ), c (f v) = v.1) ∧ Set.InjOn f (bank (hist c univ)) := by
  have hh : (batch Prod.fst c (bank (hist c univ)) univ
      (hist Prod.fst (bank (hist c univ)))).Nonempty := by
    rw [exists_batch,hist_bank]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨r,hr⟩ := hh
  have hj := mem_batch.mp hr
  have hm (v) (hv : v ∈ bank (hist c univ)) := mate_in (r := r) (x := v)
    (by rw [hj.all_left]; exact hv)
  refine ⟨mate r,fun v hv => (hj.agree _ (hm v hv)).symm,?_⟩
  intro v hv v' hv' he
  exact congrArg Prod.fst (hj.second (hm _ hv) (hm _ hv') he)

def number := (num_exists c).choose

structure Numbers (u : A → ℕ) : Prop where
  active : ∀ v ∈ bank u, c (number c v) = v.1
  inj : Set.InjOn (number c) (bank u)
  full : ∀ i, ∃ v ∈ bank u, number c v = i

variable {c} {u : A → ℕ}

theorem numbers (hc : hist c univ = u) : Numbers c u := by
  subst u
  obtain ⟨ha,hb⟩ := (num_exists c).choose_spec
  change Set.InjOn (number c) (bank (hist c univ)) at hb
  refine ⟨ha,hb,?_⟩
  have he : (bank (hist c univ)).image (number c) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hb,← total_hist Prod.fst (bank _),hist_bank,total_hist]
  intro i
  exact mem_image.mp (show i ∈ (bank (hist c univ)).image (number c) by rw [he]; exact mem_univ _)

def locate (c : Fin n → A) (i : Fin n) : A × ℕ := (numbers (c := c) rfl).full i |>.choose

theorem locate_mem (hc : hist c univ = u) (i : Fin n) :
    locate c i ∈ bank u ∧ number c (locate c i) = i := by
  rw [← hc]
  exact ((numbers (c := c) rfl).full i).choose_spec

theorem locate_ok (hc : hist c univ = u) (i : Fin n) :
    locate c i ∈ bank u ∧ number c (locate c i) = i ∧ (locate c i).1 = c i := by
  obtain ⟨ha,hb⟩ := locate_mem hc i
  exact ⟨ha,hb,((numbers hc).active _ ha).symm.trans (congrArg c hb)⟩

theorem locate_num (hc : hist c univ = u) {v} (hv : v ∈ bank u) :
    locate c (number c v) = v :=
  (numbers hc).inj (locate_ok hc _).1 hv (locate_ok hc _).2.1

end ThreeSat.Encode
