module
public import ThreeSat.Explore.Many
import all ThreeSat.Explore.Many
@[expose] public section


/-! Composition rules at a fixed star. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


def Site (F : L.V → Scene L R → Prop) (y : L.X) (s : Finset ℕ) (p : ℝ) :=
  ∀ (J : Job L R) (b : ℝ), J.Limit b → (J.attach F y s).Limit (b*p)

variable {y : L.X} {s t : Finset ℕ} {p : ℝ} {F G : L.V → Scene L R → Prop}

theorem reduce_ready {d : Desk L R} {J : Job L R} {a : J.A} {v : L.V}
    (h : (J.attach G y t).Ready d (a,v)) (hs : s ⊆ t) :
    (J.attach F y s).Ready d (a,v) := by
  have he : group (L := L) v s ⊆ group (L := L) v t := image_mono _ hs
  exact ⟨⟨h.ok.1,h.ok.2.1,h.ok.2.2.mono_left he⟩,
    h.left.mono (union_subset_union he (Subset.refl _)),h.right⟩

theorem Site.change (h : Site F y s p) (hs : s ⊆ t)
    (he : ∀ v z, z.1.1 v = y → (F v z ↔ G v z)) : Site G y t p := by
  intro J b hj α l N D hr u hu
  refine (h _ _ hj hr u (hu.mono fun _ hz => reduce_ready hz hs)).congr' ?_
  filter_upwards [hu] with z hz
  change (D z).raw.E _ = (D z).raw.E _
  apply Law.E_congr
  intro g
  exact congrArg ind (propext (and_congr_right (fun _ =>
    he (u z).2 ((D z).scene g) hz.ok.2.1)))

theorem Site.neg (h : Site F y s p) : Site (fun v z => ¬F v z) y s (1-p) := by
  intro J b hj α l N D hr u hu
  have hh := hj hr (fun z => (u z).1) (hu.mono fun _ hz => hz.before)
  have he := h J b hj hr u (hu.mono fun _ hz => reduce_ready hz (Subset.refl _))
  rw [mul_sub,mul_one]
  refine (hh.sub he).congr ?_
  exact fun z => (diff_and (D z).law (J.test (u z).1) (F (u z).2)).symm

theorem yes (L R : Face P) (y : L.X) (s : Finset ℕ) :
    Site (L := L) (R := R) (fun _ _ => True) y s 1 := by
  intro J b hj α l N D hr u hu
  rw [mul_one]
  refine (hj hr (fun z => (u z).1) (hu.mono fun _ hz => hz.before)).congr ?_
  intro z
  apply Law.E_congr
  intro w
  simp [Job.attach]

theorem no (L R : Face P) (y : L.X) (s : Finset ℕ) :
    Site (L := L) (R := R) (fun _ _ => False) y s 0 := by
  simpa only [not_true_eq_false,sub_self] using (yes L R y s).neg

variable {V : Test L R} {a : P.I → ℝ}

theorem Local.site (h : Local V a) (y : L.X) (s : Finset ℕ) :
    Site (every V s) y s (∏ j ∈ s, a (L.S.tag y j)) :=
  fun _ _ hj => h.all hj y s

theorem Local.any (h : Local V a) (y : L.X) (s : Finset ℕ) :
    Site (L := L) (fun v z => ∃ j ∈ s, V (v,j) z) y s
      (1-∏ j ∈ s, (1-a (L.S.tag y j))) := by
  apply (h.neg.site y s).neg.change (Subset.refl _)
  intro v z _
  simp [every]

theorem Branch.site {p : L.X → ℕ → ℝ} (h : Branch V p) (y : L.X) {j : ℕ}
    (hj : j ∈ slots L y) :
    Site (L := L) (fun v => V (v,j)) y ((slots L y).erase j) (p y j) :=
  fun _ _ hb => h _ _ hb y j hj

end ThreeSat.Explore
