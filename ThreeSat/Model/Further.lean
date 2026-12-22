module
public import ThreeSat.Model.Observe
import all ThreeSat.Model.Observe
@[expose] public section


/-! Query one further socket after observing the partners. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
namespace Template.Insertion

variable {T : Template} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

def extra (W : Window T.C) (b : ℕ) (g : T.Public) (u : T.Kind) (s : J → T.Slot) :=
  (T.query u g).E fun p => T.decorrelation W b g (Law.adjoin s p)

def shiftAt (W : Window T.C) (b : ℕ) (u : T.Kind) (w : T.Public × I) :=
  (T.query u w.1).E fun p => (D.remote W b p w).tv (T.message W b w.1 p)

omit [Fintype Y] in
theorem extra_bound (W : Window T.C) (b : ℕ) (g : T.Public) (u : T.Kind) (s : J → T.Slot) :
    extra W b g u s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.E_nonneg _ (fun _ => (Law.tv_range _ _).1),Law.E_le _ fun _ _ => (Law.tv_range _ _).2⟩

omit [Fintype Y] in
theorem joint_extra (W : Window T.C) (b : ℕ) (g : T.Public) (u : T.Kind) :
    (T.queries D.kind g).E (extra W b g u) =
    (T.queries (Law.adjoin D.kind u) g).E (T.decorrelation W b g) := by
  have he : (fun i => T.query (Law.adjoin D.kind u i) g) =
      Law.adjoin (fun j => T.query (D.kind j) g) (T.query u g) := by
    funext i; cases i <;> rfl
  unfold queries
  rw [he,Law.E_adjoin]
  rfl

omit [Fintype Y] in
theorem extra_tv (W : Window T.C) (b : ℕ) (g : T.Public) (i : I) (s : T.Slot) :
    ((D.product W b g).map (fun w => (D.lab g i w, T.colour s w.2))).tv
      ((D.compare W b g i).prod ((D.product W b g).map (fun w => T.colour s w.2))) ≤
        T.decorrelation W b g (Law.adjoin (D.pick g i) s) := by
  let M := T.posterior W b g
  let p := D.pick g i
  have he : (fun j => T.colour (Law.adjoin p s j)) =
      Law.adjoin (fun j => T.colour (p j)) (T.colour s) := by
    funext j; cases j <;> rfl
  rw [decorrelation,he,Law.dependence_adjoin]
  let X := M.map fun z => (T.marksAt p z,T.colour s z)
  let Y' := (Law.tensor (D.msgs W b g i)).prod (M.map (T.colour s))
  let a (z : Y × (J → T.P.I) × T.P.I) := ((z.1,z.2.1),z.2.2)
  have hc : (D.product W b g).map (fun w => T.colour s w.2) = M.map (T.colour s) := by
    change ((D.prior.prod M).map Prod.snd).map _ = _
    rw [Law.prod_snd]
  have hb : (D.compare W b g i).prod (M.map (T.colour s)) = (D.prior.prod Y').map a := by
    apply Law.ext
    intro f
    simp only [compare,Y',Law.E_prod,Law.E_map,a]
  rw [hc,hb]
  have hh := D.prior.tv_prod D.prior X Y'
  rw [Law.tv_self,zero_add] at hh
  exact ((D.prior.prod X).tv_map (D.prior.prod Y') a).trans hh

variable {D}

theorem Good.stable (h : D.Good W b δ) (g : T.Public) (hg : 0 < (T.seen W b).atom g)
    (s : T.Slot) :
    (D.actual W b g).E (fun i => (D.remote W b s (g,i)).tv (T.message W b g s)) ≤
      2*(δ + 2*D.bound*(D.uniform g).E (fun i =>
        T.decorrelation W b g (Law.adjoin (D.pick g i) s))) := by
  have hn := zero_le_one.trans D.toRequest.one_le
  have H := (h.partners _ hg).stable hn (D.compare W b g) (fun _ w => T.colour s w.2)
  have hc : (D.product W b g).map (fun w => T.colour s w.2) = T.message W b g s := by
    change ((D.product W b g).map Prod.snd).map _ = _
    rw [product,Law.prod_snd]; rfl
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (Law.E_mono _ fun i => D.extra_tv W b g i s) (mul_nonneg (by norm_num) hn)) _) (by norm_num))
  rw [hc] at H ⊢
  exact H

theorem Good.stable_mean (h : D.Good W b δ) (u : T.Kind) (g : T.Public)
    (hg : 0 < (T.seen W b).atom g) :
    (D.actual W b g).E (fun i => D.shiftAt W b u (g,i)) ≤
      2*(δ + 2*D.bound*((T.queries (Law.adjoin D.kind u) g).E
        (T.decorrelation W b g) + δ)) := by
  have H := (T.query u g).E_mono (h.stable g hg)
  rw [Law.E_comm,Law.E_scale,Law.E_add,Law.E_const,Law.E_scale,(T.query u g).E_comm (D.uniform g)] at H
  have hm := (((D.uniform g).map (D.pick g)).test_le (T.queries D.kind g)
    (extra W b g u) (extra_bound W b g u)).trans (h.distinct g hg)
  rw [← D.joint_extra]
  have hn := zero_le_one.trans D.toRequest.one_le
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hm) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)) _) (by norm_num))

theorem AccurateLimit.stable (h : D.AccurateLimit) (hw : T.Runs W ε) (u : T.Kind) :
    Tendsto (fun b => (D.joint W b).E (D.shiftAt W b u)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := h.rate hw
  have H := (hr.add (((hw.independence (Law.adjoin D.kind u)).add hr).const_mul
    (2*D.bound))).const_mul 2
  simp only [zero_add,mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [hg] with b hb
  have hn : 0 ≤ (D.joint W b).E (D.shiftAt W b u) :=
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1
  rw [Real.norm_eq_abs,abs_of_nonneg hn,joint,Law.E_joint]
  have he := (T.seen W b).E_mono_pos (hb.stable_mean u)
  simp only [Law.E_scale,Law.E_add,Law.E_const] at he
  exact he


end Template.Insertion
end ThreeSat.Model
