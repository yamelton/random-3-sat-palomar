module
public import ThreeSat.Explore.Job
import all ThreeSat.Explore.Job
@[expose] public section


/-! Products of success probabilities for disjoint pending ports.
They may belong to a single vertex. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


theorem diff_and {A : Type} (U : Law A) (f g : A → Prop) :
    U.mass (fun x => f x ∧ ¬g x) =
      U.mass f - U.mass (fun x => f x ∧ g x) := by
  rw [Law.mass,Law.mass,Law.mass,← Law.E_sub]
  apply Law.E_congr
  intro x
  by_cases h : f x <;> by_cases he : g x <;> simp [h,he]

variable {F : Test L R} {p : P.I → ℝ} {J : Job L R} {b : ℝ} {i : P.I}
    {d : Desk L R} {a : J.A} {v : L.V} {s : Finset ℕ} {y : L.X}

def every (F : Test L R) (s : Finset ℕ) (v : L.V) (z : Scene L R) :=
  ∀ j ∈ s, F (v,j) z

theorem Local.neg (h : Local F p) :
    Local (fun q z => ¬F q z) (fun i => 1-p i) := by
  intro J b hj i α l N D hr u hu
  have hh := hj hr (fun z => (u z).1) (hu.mono fun _ hz => hz.previous)
  have he := h J b hj i hr u (hu.mono fun _ hz => ⟨hz.ok,hz.left,hz.right⟩)
  rw [mul_sub,mul_one]
  refine (hh.sub he).congr ?_
  intro z
  exact (diff_and (D z).law (J.test (u z).1) (F (u z).2)).symm

theorem front {j : ℕ} (hj : j ∉ s)
    (h : (J.attach (every F (insert j s)) y (insert j s)).Ready d (a,v)) :
    ((J.attach (every F s) y s).add F (L.S.tag y j)).Ready d ((a,v),(v,j)) := by
  have hg : group (L := L) v (insert j s) = insert (v,j) (group (L := L) v s) := image_insert ..
  obtain ⟨ha,he,hd⟩ := h.ok
  rw [hg,disjoint_insert_left] at hd
  refine ⟨⟨⟨ha,he,hd.2⟩,?_,?_⟩,?_,h.right⟩
  · simp only [Job.attach,mem_union,mem_group]
    exact not_or.mpr ⟨fun h => hj h.2,hd.1⟩
  · change L.S.tag (d.marks.1 v) j = _
    rw [he]
  · have hh := h.left
    simp only [Job.add,Job.attach,hg,insert_union] at hh ⊢
    exact hh

theorem Local.all (h : Local F p) (hj : J.Limit b) (y : L.X) (s : Finset ℕ) :
    (J.attach (every F s) y s).Limit (b * ∏ j ∈ s, p (L.S.tag y j)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro α l N D hr u hu
    rw [prod_empty,mul_one]
    refine (hj hr (fun z => (u z).1) (hu.mono fun _ hz => hz.before)).congr ?_
    intro z
    apply Law.E_congr
    intro w
    simp [Job.attach,every]
  | @insert j s hj ih =>
    intro α l N D hr u hu
    rw [prod_insert hj,mul_left_comm,mul_comm (p _)]
    refine (h _ _ ih (L.S.tag y j) hr (fun z => (((u z).1,(u z).2),((u z).2,j)))
      (hu.mono fun _ hz => front hj hz)).congr ?_
    intro z
    apply Law.E_congr
    intro w
    simp only [Job.attach,Job.add,every,forall_mem_insert,and_assoc]
    exact congrArg ind (propext (and_congr_right (fun _ => and_comm)))

end ThreeSat.Explore
