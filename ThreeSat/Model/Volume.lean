module
public import ThreeSat.Model.Law
import all ThreeSat.Model.Law
public import ThreeSat.Model.Scaling
import all ThreeSat.Model.Scaling
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Face
variable {P : Palette} (L : Face P)

def volume (n : Vec L.X) := ∑ x, n x * L.S.width (L.S.classOf x)
def bound := ∑ x, L.S.width (L.S.classOf x)
def massVolume := ∑ x, L.d x * (L.S.width (L.S.classOf x) : ℝ)

theorem volume_eq (n : Vec L.X) : (L.sockets n).card = L.volume n := by
  obtain ⟨p,hp⟩ := labels_exist.mpr (L.vertex_counts n)
  have he := L.S.palette _ (mem_labels.mp hp)
  rw [← total_hist (L.S.colour p),sockets,he]
  simp only [Side.pools]
  rw [sum_comm]
  simp only [← mul_sum,Side.row,total_hist,card_range,volume]

theorem volume_le {n : Vec L.X} {N : ℕ} (hn : ∀ i, n i ≤ N) :
    (L.sockets n).card ≤ N * L.bound := by
  rw [volume_eq,volume,bound,mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hn i)

theorem volume_mean {α : Type} (P' : Law α) (f : α → Vec L.X) (c : ℝ)
    (hf : ∀ x, P'.E (fun y => (f y x:ℝ)) = c * L.d x) :
    P'.E (fun y => ((L.sockets (f y)).card:ℝ)) = c * L.massVolume := by
  simp only [volume_eq,volume,Nat.cast_sum,Nat.cast_mul,Law.E_sum,Law.E_mul,hf,
    massVolume,mul_sum,mul_assoc]

end Face

namespace Template
variable (T : Template)

def Vmax := T.L.bound + T.R.bound
def income := (T.L.massVolume + T.R.massVolume) * log (Fintype.card T.P.I)
def fitsBox (b : ℕ) (x : T.Profile) := ∀ i, x i ≤ b^8
def H (I : T.Indices) (b : ℕ) (x : T.Profile) :=
  if T.fitsBox b x ∧ T.room x then T.cost I x else 0

theorem H_eq {I : T.Indices} {b : ℕ} {x : T.Profile} (hx : T.fitsBox b x) (h : T.room x) :
    T.H I b x = T.cost I x := if_pos ⟨hx,h⟩

theorem low (I : T.Indices) (b : ℕ) (x : T.Profile) :
    -T.budget I ≤ T.H I b x := by
  rw [H]
  split
  next h => linarith only [(T.cost_bounds I x).1,(T.loss_bounds h.2).1]
  next =>
    exact neg_nonpos.mpr (mul_nonneg (I.E_nonneg fun _ => Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.X))))

theorem high (I : T.Indices) (b : ℕ) (x : T.Profile) :
    T.H I b x ≤ ((T.s x).card + ((T.t x).card:ℝ)) * log (Fintype.card T.P.I) := by
  rw [H]
  split
  next h => exact (T.cost_bounds I x).2.trans (T.loss_bounds h.2).2
  next => exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.P.I)))

theorem volume {b : ℕ} {x : T.Profile} (hx : T.fitsBox b x) :
    (T.s x).card + (T.t x).card ≤ b^8 * T.Vmax := by
  rw [Vmax,Nat.mul_add]
  exact Nat.add_le_add (T.L.volume_le (fun i => hx (T.l i))) (T.R.volume_le (fun i => hx (T.r i)))

theorem bounded {I : ℕ → T.Indices} {D : ℝ} (hd : 0 ≤ D)
    (hI : ∀ᶠ b in atTop, T.budget (I b) ≤ D*(b:ℝ)^8) :
    Window.bounded (fun b => T.H (I b) b) := by
  have hp : 0 ≤ log (Fintype.card T.P.I) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.P.I))
  refine ⟨D + T.Vmax*log (Fintype.card T.P.I),by positivity,?_⟩
  filter_upwards [hI] with b hb x
  apply abs_le.mpr
  refine ⟨le_trans (neg_le_neg (hb.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity)))) (T.low _ _ _),?_⟩
  by_cases hx : T.fitsBox b x
  · have hs : (T.s x).card + ((T.t x).card:ℝ) ≤ (b:ℝ)^8 * T.Vmax := by exact_mod_cast T.volume hx
    refine (T.high _ _ _).trans ((mul_le_mul_of_nonneg_right hs hp).trans ?_)
    nlinarith only [mul_nonneg hd (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 8)]
  · rw [H,if_neg (mt And.left hx)]
    positivity

theorem H_mean {v : T.C → ℝ} (hv : valid v) (I : T.Indices) (b : ℕ) {a : ℝ}
    (hl : ∀ x, v (T.l x) = a * T.L.d x) (hr : ∀ x, v (T.r x) = a * T.R.d x) :
    (profile (b^8) v).E (T.H I b) ≤ (b:ℝ)^8 * a * T.income := by
  have h₁ := T.L.volume_mean (profile (b^8) v) T.n ((b:ℝ)^8*a)
    (fun x => by
      change (profile (b^8) v).E (fun y => (y (T.l x):ℝ)) = _
      rw [Scale.mean hv,hl,Nat.cast_pow,mul_assoc])
  have h₂ := T.R.volume_mean (profile (b^8) v) T.k ((b:ℝ)^8*a)
    (fun x => by
      change (profile (b^8) v).E (fun y => (y (T.r x):ℝ)) = _
      rw [Scale.mean hv,hr,Nat.cast_pow,mul_assoc])
  refine ((profile (b^8) v).E_mono (T.high I b)).trans_eq ?_
  rw [Law.E_mul,Law.E_add]
  unfold s t income
  rw [h₁,h₂]
  ring

end Template
end ThreeSat.Model
