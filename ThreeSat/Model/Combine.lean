module
public import ThreeSat.Model.Balance
import all ThreeSat.Model.Balance
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The signed sum of actual public entropy increments. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def vertexTerm (G : T.Profile → Prop) (h : T.Profile → ℝ) (a : T.L.A) (x : T.Profile) :=
  ∑ w : T.L.Row a, T.posStar G ⟨a,w⟩ x * (h x - h (T.after w x))

def edgeTerm (G : T.Profile → Prop) (h : T.Profile → ℝ) (k : T.P.K) (x : T.Profile) :=
  ∑ i : T.P.Colour k, T.posEdge G ⟨k,i⟩ x * (h x - h (dec (T.e i) x))

theorem main_decomp (G : T.Profile → Prop) (h : T.Profile → ℝ) (x : T.Profile) :
    T.mainCost G h x =
      (∑ a, T.vertexTerm G h a x) +
      (∑ a, T.flip.vertexTerm G h a x) - ∑ k, T.edgeTerm G h k x := by
  rw [mainCost,bundle,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [weight,primary,steps,Sum.elim_inl,Sum.elim_inr,price,inc_zero,neg_mul,
    sum_neg_distrib,sub_eq_add_neg,add_assoc]
  rfl

variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices}
  {a : T.L.A} {k : T.P.K} {b : ℕ}

def starFee (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (a : T.L.A) :=
  (T.vertex P G I a).expense T.showAll Prod.snd (T.vertexUniform a)
def edgeFee (P : Law T.Profile) (G : T.Profile → Prop) (I : T.Indices) (k : T.P.K) :=
  (T.edge P G I k).expense T.showAll (fun _ => ()) (T.edgeUniform k)

theorem vertex_term (h : (T.vertex P G I a).Correct) (hb : ∀ x, 0 < P.atom x → T.fitsBox b x)
    (ho : ∀ x, G x → T.holes x) :
    P.E (T.vertexTerm G (T.H I b) a) ≤ (T.vertex P G I a).b *
    (T.starFee P G I a - (T.vertex P G I a).law.E (T.vertexLog a) +
      (T.vertex P G I a).spill (T.view I)) := by
  exact (Sample.weighted h (T.H I b)).symm.le.trans
    (mul_le_mul_of_nonneg_left (T.vertex_gap h hb ho) h.positive.le)

theorem edge_term (h : (T.edge P G I k).Correct) (hb : ∀ x, 0 < P.atom x → T.fitsBox b x) :
    P.E (T.edgeTerm G (T.H I b) k) = (T.edge P G I k).b *
    (T.edgeFee P G I k + (T.edge P G I k).spill (T.view I)) := by
  exact (Sample.weighted h (T.H I b)).symm.trans (congrArg (_ * ·) (T.edge_gap h hb))

def starCharge (W : Window T.C) (I : ℕ → T.Indices) (a : T.L.A) (b : ℕ) :=
  (T.drawVertex W I a b).b / W.N b * T.starFee (W.weights b) (W.keep b) (I b) a
def edgeCharge (W : Window T.C) (I : ℕ → T.Indices) (k : T.P.K) (b : ℕ) :=
  (T.drawEdge W I k b).b / W.N b * T.edgeFee (W.weights b) (W.keep b) (I b) k
def starError (W : Window T.C) (I : ℕ → T.Indices) (a : T.L.A) (b : ℕ) :=
  let D := T.drawVertex W I a b
  D.b / W.N b * D.spill (T.view (I b)) - D.b / W.N b * D.law.E (T.vertexLog a)
def edgeError (W : Window T.C) (I : ℕ → T.Indices) (k : T.P.K) (b : ℕ) :=
  (T.drawEdge W I k b).b / W.N b * (T.drawEdge W I k b).spill (T.view (I b))

def charges (W : Window T.C) (I : ℕ → T.Indices) (b : ℕ) :=
  (∑ a, T.starCharge W I a b) + (∑ a, T.flip.starCharge W (T.reversePins ∘ I) a b) -
  (∑ k, T.edgeCharge W I k b)

def residual (W : Window T.C) (I : ℕ → T.Indices) (b : ℕ) :=
  (∑ a, T.starError W I a b) + (∑ a, T.flip.starError W (T.reversePins ∘ I) a b) -
  (∑ k, T.edgeError W I k b)

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem vertex_estimate (I : ℕ → T.Indices) (a : T.L.A) :
    ∀ᶠ b in atTop,
    (W.weights b).E (T.vertexTerm (W.keep b) (T.H (I b) b) a) / W.N b ≤
      T.starCharge W I a b + T.starError W I a b := by
  filter_upwards [h.vertex_correct I a,eventually_across.mp h.scales.holes,
    W.size.top.eventually (eventually_gt_atTop 0)] with b hb ho ht
  have H := T.vertex_term (b := b) hb (fun _ hx => profile_cap hx) ho
  refine (div_le_div_of_nonneg_right H ht.le).trans_eq ?_
  unfold starCharge starError drawVertex
  ring

theorem edge_estimate (I : ℕ → T.Indices) (k : T.P.K) :
    ∀ᶠ b in atTop,
    (W.weights b).E (T.edgeTerm (W.keep b) (T.H (I b) b) k) / W.N b =
      T.edgeCharge W I k b + T.edgeError W I k b := by
  filter_upwards [h.edge_correct I k] with b hb
  rw [T.edge_term hb (fun _ hx => profile_cap hx)]
  unfold edgeCharge edgeError drawEdge
  ring

theorem aggregate_estimate (I : ℕ → T.Indices) :
    ∀ᶠ b in atTop,
    (W.weights b).E (T.mainCost (W.keep b) (T.H (I b) b)) / W.N b ≤
      T.charges W I b + T.residual W I b := by
  filter_upwards [eventually_all.mpr (h.vertex_estimate I),
    eventually_all.mpr (h.flip.vertex_estimate (T.reversePins ∘ I)),
    eventually_all.mpr (h.edge_estimate I)] with b h₁ h₂ h₃
  have h₄ := sum_le_sum (s := univ) (fun a _ => h₁ a)
  have h₅ := sum_le_sum (s := univ) (fun a _ => h₂ a)
  have h₆ := sum_congr (s₁ := univ) rfl (fun k _ => h₃ k)
  simp only [Function.comp_apply,T.flip_H,sum_add_distrib] at h₄ h₅ h₆
  have he : T.mainCost (W.keep b) (T.H (I b) b) = fun x =>
      (∑ a, T.vertexTerm (W.keep b) (T.H (I b) b) a x) +
      (∑ a, T.flip.vertexTerm (W.keep b) (T.H (I b) b) a x) -
      ∑ k, T.edgeTerm (W.keep b) (T.H (I b) b) k x := funext (T.main_decomp _ _)
  rw [he,Law.E_sub,Law.E_add,Law.E_sum,Law.E_sum,Law.E_sum]
  simp only [sub_div,add_div,sum_div,charges,residual]
  linarith only [h₄,h₅,h₆]

end Runs

end Template
end ThreeSat.Model
