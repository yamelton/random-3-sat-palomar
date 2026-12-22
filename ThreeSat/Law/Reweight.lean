module
public import ThreeSat.Law.Slice
import all ThreeSat.Law.Slice
@[expose] public section


/-! Reweighting finite measures and collecting disintegrations. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ Ξ : Type*}

theorem joint_pos (P : Law Ω) (K : Ω → Law Γ) (z : Ω × Γ) :
    0 < (P.joint K).atom z ↔ 0 < P.atom z.1 ∧ 0 < (K z.1).atom z.2 := by
  rcases z with ⟨x,y⟩
  rw [P.joint_atom,mul_pos_iff,or_iff_left]
  exact fun h => (P.atom_nn _).not_gt h.1

theorem prod_pos (P : Law Ω) (Q : Law Γ) (z : Ω × Γ) :
    0 < (P.prod Q).atom z ↔ 0 < P.atom z.1 ∧ 0 < Q.atom z.2 :=
  P.joint_pos _ _

theorem atom_bind_pos (P : Law Ω) (K : Ω → Law Γ) (y : Γ) :
    0 < (P.bind K).atom y ↔ ∃ x, 0 < P.atom x ∧ 0 < (K x).atom y := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (P.E_le hn)
  · rintro ⟨x,hx,hy⟩
    exact ((P.joint_pos K (x,y)).mpr ⟨hx,hy⟩).trans_le ((P.joint K).atom_le_map Prod.snd _)

theorem map_congr (P : Law Ω) {f g : Ω → Γ}
    (h : ∀ x, 0 < P.atom x → f x = g x) : P.map f = P.map g :=
  Law.ext fun k => P.E_congr_pos fun x hx => congrArg k (h x hx)

theorem entropy_mono (P : Law Ω) (f : Ω → Γ) (g : Ω → Δ)
    (h : ∀ x y, 0 < P.atom x → 0 < P.atom y → f x = f y → g x = g y) :
    P.entropy g ≤ P.entropy f := by
  rw [entropy_eq,entropy_eq]
  apply E_mono_pos
  intro x hx
  refine neg_le_neg (Real.log_le_log (hx.trans_le (P.atom_le_map f x)) ?_)
  exact P.E_mono_pos fun y hy => ind_mono (h y x hy hx)

theorem H_const (P : Law Ω) (c : Γ) : P.entropy (fun _ => c) = 0 := by
  simp [entropy_eq,atom,mass]

theorem condH_const (P : Law Ω) (f : Ω → Γ) (c : Δ) :
    P.condH f (fun _ => c) = 0 := by
  simp [condH,H_const]

def bias (P : Law Ω) (g : Ω → ℝ) :=
  if h : (∀ x, 0 ≤ g x) ∧ 0 < P.E g then P.restrict g h.1 h.2 else P

variable {P : Law Ω} {g : Ω → ℝ}

theorem bias_E (hn : ∀ x, 0 ≤ g x) (hb : 0 < P.E g) (f : Ω → ℝ) :
    P.E g * (P.bias g).E f = P.E fun x => g x * f x := by
  rw [bias,dif_pos ⟨hn,hb⟩,restrict]
  exact mul_div_cancel₀ _ hb.ne'

theorem bias_pos (hn : ∀ x, 0 ≤ g x) (hb : 0 < P.E g) (x : Ω) :
    0 < (P.bias g).atom x ↔ 0 < P.atom x ∧ 0 < g x := by
  rw [← mul_pos_iff_of_pos_left hb,atom,mass,bias_E hn hb]
  simp_rw [mul_comm (g _) (ind _)]
  rw [P.indicator x g,mul_pos_iff,or_iff_left]
  exact fun h => (P.atom_nn _).not_gt h.1

variable [Fintype Γ] {w : Ω → Γ} {f : Ω → Δ} {Q : Γ → Law Δ} {p : Γ → ℝ}

theorem sum_slices
    (h : ∀ j, P.Slice (fun x => w x = j) f (p j) (Q j)) (k : Γ × Δ → ℝ) :
    P.E (fun x => k (w x,f x)) = ∑ j, p j * (Q j).E fun y => k (j,y) := by
  simp_rw [← fun j => h j (fun y => k (j,y))]
  rw [← P.E_sum]
  apply P.E_congr
  intro x
  simp [ind]

theorem join_slices
    (h : ∀ j, P.Slice (fun x => w x = j) f (p j) (Q j)) :
    P.map (fun x => (w x,f x)) = (P.map w).joint Q := by
  apply Law.ext
  intro k
  rw [E_map,sum_slices h,E_joint,E_full]
  apply sum_congr rfl
  intro j _
  rw [P.map_atom,(h j).prob]

theorem Slice.event {E F : Ω → Prop} {g : Ω → Δ} {R : Law Δ} {a : ℝ}
    (h : P.Slice E g a R)
    (he : ∀ x, 0 < P.atom x → (E x ↔ F x)) : P.Slice F g a R := by
  intro k
  rw [← h k]
  exact P.E_congr_pos fun x hx => by rw [he x hx]

end ThreeSat.Discrete.Law
