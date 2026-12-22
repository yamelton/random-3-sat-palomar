module
public import ThreeSat.Model.Queries
import all ThreeSat.Model.Queries
@[expose] public section


/-!
A finite family of requests. A vertex requests the colours of all its
matched sockets. An edge requests the same colour twice. We use the
same score and Bayesian update on any empirical array, even when its
barycentre differs slightly from the limiting proportions.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity

namespace Palette

def inverse (P : Palette) (i : P.I) := P.mass (P.f i) / P.e i
theorem inverse_pos (P : Palette) (i : P.I) : 0 < P.inverse i :=
  div_pos (P.pos _) (P.active i).1

end Palette

namespace Template

structure Request (T : Template) (J Y : Type) where
  prior : Law Y
  kind : J → T.Kind
  ask : Y → J → T.P.I
  correct : ∀ y j, T.P.f (ask y j) = (kind j).2

namespace Request
variable {T : Template} {J Y : Type} [Fintype J] (D : T.Request J Y)

def weight (y : Y) := ∏ j, T.P.inverse (D.ask y j)
def check (w : Y × (J → T.P.I)) := ind (w.2 = D.ask w.1) * D.weight w.1
def likelihood (q : J → T.Msg) (y : Y) :=
  (∏ j, (q j).atom (D.ask y j)) * D.weight y
def Z (q : J → T.Msg) := D.prior.E (D.likelihood q)
def predict (q : J → T.Msg) := tilt D.prior (D.likelihood q)
def reference (Q : T.Array) := Law.tensor (fun j => Q (D.kind j))
def score (Q : T.Array) := (D.reference Q).E (fun q => phi (D.Z q))
def update (Q : T.Array) (f : Y → T.P.I) (ψ : T.Msg → ℝ) :=
  (D.reference Q).E (fun q => D.Z q * ψ ((D.predict q).map f))

theorem weight_pos (y : Y) : 0 < D.weight y :=
  prod_pos fun _ _ => T.P.inverse_pos _

theorem check_nn (w : Y × (J → T.P.I)) : 0 ≤ D.check w :=
  mul_nonneg (ind_nonneg _) (D.weight_pos _).le

theorem likelihood_nn (q : J → T.Msg) (y : Y) : 0 ≤ D.likelihood q y :=
  mul_nonneg (prod_nonneg fun _ _ => Law.atom_nn _ _) (D.weight_pos _).le

theorem Z_nn (q : J → T.Msg) : 0 ≤ D.Z q := D.prior.E_nonneg (D.likelihood_nn q)

theorem check_mean (q : J → T.Msg) (y : Y) :
    (Law.tensor q).E (fun c => D.check (y,c)) = D.likelihood q y := by
  rw [likelihood,← Law.tensor_atom]
  simp only [check,Law.atom,Law.mass,Law.E_mul]

theorem independent (q : J → T.Msg) :
    (D.prior.prod (Law.tensor q)).E D.check = D.Z q := by
  rw [Law.E_prod,Z]
  exact Law.E_congr _ (D.check_mean q)

theorem forecast (q : J → T.Msg) :
    (tilt (D.prior.prod (Law.tensor q)) D.check).map Prod.fst = D.predict q := by
  have he := D.independent q
  rcases (D.Z_nn q).eq_or_lt with h|h
  · have hf := he.trans h.symm
    rw [predict,tilt,tilt,dif_neg (by rw [hf]; simp),dif_neg (by
      change ¬(_ ∧ 0 < D.Z q)
      rw [← h]; simp),Law.prod_fst]
  ext k
  apply mul_left_cancel₀ h.ne'
  rw [← he,Law.E_map,tilt_eq _ D.check_nn,he,predict,Z,tilt_eq _ (D.likelihood_nn _),
    Law.E_prod]
  simp only [Law.E_mul,check_mean]

theorem reference_empirical (W : Window T.C) (b : ℕ) (g : T.Public) :
    D.reference (T.empirical W b g) =
      (T.queries D.kind g).map (fun s j => T.message W b g (s j)) :=
  (Law.tensor_map _ (fun _ => T.message W b g)).symm

variable [Fintype Y]

def bound := 1 + ∑ y, D.weight y

theorem one_le : 1 ≤ D.bound :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => (D.weight_pos _).le)

theorem weight_le (y : Y) : D.weight y + 1 ≤ D.bound := by
  rw [bound,add_comm]
  exact add_le_add_right (single_le_sum (f := D.weight)
    (fun _ _ => (D.weight_pos _).le) (mem_univ y)) _

theorem check_range (w : Y × (J → T.P.I)) : D.check w ∈ Set.Icc (0:ℝ) D.bound :=
  ⟨D.check_nn w, (mul_le_of_le_one_left (D.weight_pos _).le (ind_le _)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (D.weight_le _))⟩

theorem Z_range (q : J → T.Msg) : D.Z q ∈ Set.Icc (0:ℝ) D.bound :=
  ⟨D.Z_nn _,by rw [← independent]; exact Law.E_le _ fun w _ => (D.check_range w).2⟩

theorem phi_le {x B : ℝ} (hB : 1 ≤ B) (hx : x ∈ Set.Icc (0:ℝ) B) :
    |phi x| ≤ 1 + B*log B := by
  have hn := mul_nonneg (zero_le_one.trans hB) (log_nonneg hB)
  apply abs_le.mpr
  constructor
  · have H := phi_support zero_lt_one hx.1
    rw [log_one] at H
    linarith only [H,hx.1,hn]
  · have hu : log x ≤ log B := by
      rcases hx.1.eq_or_lt with h|h
      · rw [← h,log_zero]; exact log_nonneg hB
      exact log_le_log h hx.2
    exact (mul_le_mul_of_nonneg_left hu hx.1).trans
      ((mul_le_mul_of_nonneg_right hx.2 (log_nonneg hB)).trans
        (le_add_of_nonneg_left zero_le_one))

def ceiling := 1 + D.bound * log D.bound
theorem ceiling_nn : 0 ≤ D.ceiling :=
  add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans D.one_le) (log_nonneg D.one_le))

theorem score_bound (Q : T.Array) : |D.score Q| ≤ D.ceiling :=
  (Law.E_abs _ _).trans (Law.E_le _ fun q _ => phi_le D.one_le (D.Z_range q))

theorem update_bound (Q : T.Array) (f : Y → T.P.I) {ψ : T.Msg → ℝ}
    (hψ : ∀ q, |ψ q| ≤ 1) : |D.update Q f ψ| ≤ D.bound := by
  refine (Law.E_abs _ _).trans <| Law.E_le _ fun q _ => ?_
  rw [abs_mul,abs_of_nonneg (D.Z_nn _)]
  exact (mul_le_of_le_one_right (D.Z_nn _) (hψ _)).trans (D.Z_range q).2

end Request


end Template
end ThreeSat.Model
