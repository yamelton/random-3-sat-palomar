module
public import ThreeSat.Model.Expose
import all ThreeSat.Model.Expose
@[expose] public section


/-! Conditional law of the old hidden record and the inserted tuple,
given the old public data and the chosen partners. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
namespace Template.Insertion

variable {T : Template} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

def joint (W : Window T.C) (b : ℕ) :=
  (T.seen W b).joint (D.actual W b)
def post (W : Window T.C) (b : ℕ) (g : T.Public) (i : I) :=
  Cavity.after (D.product W b g) D.kernelAt i
def forecast (W : Window T.C) (b : ℕ) (f : Y → T.P.I) (p : T.Public × I) :=
  (D.post W b p.1 p.2).map (fun w => f w.1)
def remote (W : Window T.C) (b : ℕ) (s : T.Slot) (p : T.Public × I) :=
  (D.post W b p.1 p.2).map (fun w => T.colour s w.2)
def hidden (w : Y × T.Record × I) := (w.1,w.2.1)

omit [Fintype J] [Fintype Y] in
theorem observed_eq (W : Window T.C) (b : ℕ) :
    (D.draw W b).map (fun w => (expose (T := T) w,hidden (T := T) w)) =
      (D.joint W b).joint fun p => D.post W b p.1 p.2 := by
  apply Law.ext
  intro f
  rw [Law.E_map,disintegrate,Law.E_joint,joint,Law.E_joint]
  apply Law.E_congr_pos
  intro g hg
  have he : (D.product W b g).E (fun w =>
      (D.kernelAt w).E (fun i => f ((T.showAll w.2,i),w))) =
      (D.product W b g).E (fun w => (D.kernelAt w).E (fun i => f ((g,i),w))) := by
    apply Law.E_congr_pos
    rintro ⟨y,z⟩ hw
    obtain ⟨_,rfl⟩ := posterior_cases hg ((Law.prod_pos _ _ (y,z)).mp hw).2
    rfl
  change (D.product W b g).E (fun w =>
      (D.kernelAt w).E (fun i => f ((T.showAll w.2,i),w))) = _
  rw [he]
  have H := ((D.product W b g).joint D.kernelAt).cond_E Prod.snd
    (fun i w => f ((g,i), w.1))
  rw [Law.joint_snd,Law.E_joint] at H
  exact H.symm

omit [Fintype J] [Fintype Y] in
theorem conditional {p : T.Public × I} (hp : 0 < (D.joint W b).atom p) :
    ((D.draw W b).fiber (expose (T := T)) p).map (hidden (T := T)) = D.post W b p.1 p.2 := by
  apply Law.atom_ext
  intro w
  apply mul_left_cancel₀ hp.ne'
  have H := (D.draw W b).fiber_map (expose (T := T)) (hidden (T := T)) p w
  rw [D.observed_eq,(D.joint W b).joint_atom,D.exposed] at H
  exact H

omit [Fintype J] [Fintype Y] in
theorem post_repr {w : Y × T.Record × I} (hw : 0 < (D.draw W b).atom w) :
    ((D.draw W b).post (expose (T := T)) w).map (hidden (T := T)) =
      D.post W b (T.showAll w.2.1) w.2.2 := by
  have he := hw.trans_le ((D.draw W b).atom_le_map (expose (T := T)) w)
  rw [D.exposed] at he
  exact D.conditional he

def target (W : Window T.C) (b : ℕ) (f : Y → T.P.I) (p : T.Public × I) :=
  (D.predict (D.msgs W b p.1 p.2)).map f

variable {D} {r : ℕ → ℝ}

theorem Good.predict (h : D.Good W b δ) (f : Y → T.P.I) (g : T.Public)
    (hg : 0 < (T.seen W b).atom g) :
    (D.actual W b g).E (fun i =>
      (D.forecast W b f (g,i)).tv (D.target W b f (g,i))) ≤
        2*(δ + 2*D.bound*D.gap W b g) := by
  have hp := (h.partners _ hg).predict (zero_le_one.trans D.toRequest.one_le)
    (D.compare W b g) (fun _ s => f s.1)
  have he (i : I) :
      (tilt (D.compare W b g i) D.check).map (fun s => f s.1) =
        D.target W b f (g,i) := by
    rw [target,← D.toRequest.forecast]
    rfl
  simp_rw [he] at hp
  exact hp

theorem AccurateLimit.predict (h : D.AccurateLimit) (hw : T.Runs W ε) (f : Y → T.P.I) :
    Tendsto (fun b => (D.joint W b).E (fun p =>
      (D.forecast W b f p).tv (D.target W b f p))) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := h.rate hw
  have he := (Good.error hw hr hg).const_mul 2
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hg] with b hb
  have hn := (D.joint W b).E_nonneg (fun p =>
    ((D.forecast W b f p).tv_range (D.target W b f p)).1)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,joint,Law.E_joint]
  have H := (T.seen W b).E_mono_pos (hb.predict f)
  simp only [Law.E_scale,Law.E_add,Law.E_const] at H
  exact H


end Template.Insertion
end ThreeSat.Model
