module
public import ThreeSat.Model.VertexPublic
import all ThreeSat.Model.VertexPublic
@[expose] public section


/-! The retained pins, the old public object and the positions of
the former partners are all readable from the public input. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


theorem clear_equal {p q : T.Mark} (v : T.L.V) (xs : List T.V)
    (h : Pin.read T.mark xs p = Pin.read T.mark xs q) :
    Pin.read T.mark xs (clearLeft v p) = Pin.read T.mark xs (clearLeft v q) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have H : T.mark i p = T.mark i q ∧ Pin.read T.mark xs p = Pin.read T.mark xs q :=
      List.cons.inj h
    change T.mark i (clearLeft v p) :: _ = T.mark i (clearLeft v q) :: _
    apply congrArg₂ List.cons _ (ih H.2)
    rcases i with y|y
    · have he : p.1 y = q.1 y := Sum.inl.inj H.1
      by_cases hy : y = v
      · simp [mark,clearLeft,setAt,hy]
      · simp [mark,clearLeft,setAt,hy,he]
    · exact H.1

theorem decoded {x y : T.Record} (hx : T.slack x.1) (hy : T.slack y.1)
    (a : T.L.A) (he : T.showAll x = T.showAll y) :
    ((T.postStar a x,T.matched a x.1 x.2.2.2),T.starItem a x) =
    ((T.postStar a y,T.matched a y.1 y.2.2.2),T.starItem a y) := by
  have H := Prod.mk.inj he
  have hg := Prod.mk.inj H.1
  have hm := Prod.mk.inj hg.2
  have hs := Prod.mk.inj H.2
  have hp := Prod.mk.inj hs.2
  have hl : T.last a x.1 = T.last a y.1 := by rw [last,last,Face.endRank,Face.endRank,hg.1]
  have hw : T.matched a x.1 x.2.2.2 = T.matched a y.1 y.2.2.2 := by
    simp only [matched,hp.1,hl]
  have h₀ : T.summary (T.after (T.picked a x.1 x.2.2) x.1) =
      T.summary (T.after (T.picked a y.1 y.2.2) y.1) := by
    rw [T.after_summary hx,T.after_summary hy]
    simp only [picked,hg.1,hm.1,publicSize,hm.2,hw]
  have h₁ : Pin.read T.mark x.2.1 x.2.2.1 = Pin.read T.mark y.2.1 y.2.2.1 := hp.2
  rw [hs.1] at h₁
  have h₂ := T.clear_equal (T.last a y.1) y.2.1 h₁
  rw [hw]
  simp only [postStar,starItem,showAll,showPins,dropStar,splitStar,cutLeft,h₀,hl,hs.1,hp.1,h₂]

variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices} {a : T.L.A}

theorem vertex_evidence (h : (T.vertex P G I a).Correct) {y : T.Record}
    (hy : 0 < (T.vertex P G I a).law.atom y) :
    G y.1 ∧ T.slack y.1 ∧ 0 < (T.law y.1).atom y.2.2 := by
  obtain ⟨hp,hq⟩ := (h.law_pos y).mp hy
  have hs := T.trim_pos hp.2
  exact ⟨hs.1,hs.2.1,((Law.prod_pos I (T.law y.1) _).mp hq).2⟩

theorem vertex_start (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (a : T.L.A) :
    (T.vertex P G I a).law.map T.showAll =
      ((T.vertex P G I a).B.map Prod.fst).bind (T.view I) := by
  let S := T.vertex P G I a
  have he : S.B.map Prod.fst = P.bias S.g := Law.joint_fst _ S.K
  change _ = (S.B.map Prod.fst).bind _
  rw [he]
  apply Law.ext
  intro f
  simp only [Sample.law,vertex,Law.E_map,Law.E_joint,Law.E_bind,view,record]
  rfl

theorem vertex_public (h : (T.vertex P G I a).Correct) :
    (T.vertex P G I a).Public T.showAll Prod.snd T.showAll (fun _ => ()) T.code
      (T.vertexUniform a) (fun _ => 0) (T.vertexLog a) := by
  refine ⟨T.vertex_start _ _ _ _,by rw [Law.condH_const,Law.E_const],?_,?_⟩
  · intro y hy
    obtain ⟨_,hs,hz⟩ := T.vertex_evidence h hy
    exact (T.vertex_invoice a hs hz).1
  · intro y hy
    obtain ⟨_,hs,hz⟩ := T.vertex_evidence h hy
    rw [add_zero]
    exact (T.vertex_invoice a hs hz).2

theorem vertex_gap (h : (T.vertex P G I a).Correct) {b : ℕ}
    (hb : ∀ x, 0 < P.atom x → T.fitsBox b x) (ho : ∀ x, G x → T.holes x) :
    (T.vertex P G I a).gap (T.H I b) ≤
      (T.vertex P G I a).expense T.showAll Prod.snd (T.vertexUniform a) -
      (T.vertex P G I a).law.E (T.vertexLog a) +
      (T.vertex P G I a).spill (T.view I) := by
  refine Sample.gap_le h (T.vertex_public h) ?_ ?_
  · intro y hy
    have hh := ((h.law_pos y).mp hy).1
    have hx := hb _ hh.1
    obtain ⟨hg,hs,_⟩ := T.vertex_evidence h hy
    have ht : T.fitsBox b ((T.vertex P G I a).next y) :=
      fun j => (Nat.sub_le _ _).trans (hx j)
    have he : T.room ((T.vertex P G I a).next y) :=
      T.post_room hs (ho y.1 hg) (T.picked a y.1 y.2.2)
    rw [T.H_eq hx hs.2.1,T.H_eq ht he,cost,cost,add_sub_add_right_eq_sub]
    rfl
  · intro x y hx hy he
    exact T.decoded (T.vertex_evidence h hx).2.1 (T.vertex_evidence h hy).2.1 a (Prod.mk.inj he).1


end Template
end ThreeSat.Model
