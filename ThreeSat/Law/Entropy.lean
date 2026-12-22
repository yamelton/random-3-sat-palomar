module
public import ThreeSat.Law.Given
import all ThreeSat.Law.Given
@[expose] public section


/-! Discrete entropy and conditioning. All logarithms are natural. -/

open OAI.DilutedSpinGlass Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ : Type*} (P Q : Law Ω)

def AC := ∀ x, 0 < P.atom x → 0 < Q.atom x
def KL := P.E fun x => log (P.atom x / Q.atom x)
def H := P.E fun x => -log (P.atom x)
def entropy (f : Ω → Γ) := (P.map f).H
def condH (f : Ω → Γ) (g : Ω → Δ) :=
  (P.map f).E fun y => (P.fiber f y).entropy g

theorem AC.map {P Q : Law Ω} (h : P.AC Q) (f : Ω → Γ) : (P.map f).AC (Q.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (P.atom_map_pos f y).mp hy
  exact (h x hx).trans_le (Q.atom_le_map f x)

theorem H_nn : 0 ≤ P.H :=
  P.E_ge fun x hx => neg_nonneg.mpr (Real.log_nonpos hx.le (P.atom_le x))

theorem KL_eq (h : P.AC Q) : P.KL Q = P.E (fun x => -log (Q.atom x)) - P.H := by
  rw [KL,H,← E_sub]
  exact P.E_congr_pos (fun x hx => by rw [Real.log_div hx.ne' (h x hx).ne']; ring)

theorem KL_nn (h : P.AC Q) : 0 ≤ P.KL Q := by
  have he (x : Ω) : P.atom x - Q.atom x ≤ P.atom x * log (P.atom x/Q.atom x) := by
    rcases (P.atom_nn x).eq_or_lt with h₀|hp
    · rw [← h₀,zero_mul,zero_sub]
      exact neg_nonpos.mpr (Q.atom_nn _)
    have hq := h x hp
    have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [← inv_div,Real.log_inv] at hl
    have ht := mul_le_mul_of_nonneg_left hl hp.le
    rw [inv_div,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at ht
    linarith
  have hh : ∑ x ∈ P.support, Q.atom x ≤ 1 := by
    rw [← Q.total]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact (Q.mem _).mpr (h x ((P.mem _).mp hx))
    · exact fun _ _ _ => Q.atom_nn _
  rw [KL,E_eq]
  have hi := sum_le_sum (s := P.support) fun x _ => he x
  rw [sum_sub_distrib,P.total] at hi
  exact (sub_nonneg.mpr hh).trans hi

theorem H_le_log {s : Finset Ω} (hs : P.support ⊆ s) : P.H ≤ log #s := by
  have he : 0 < (#s:ℝ) := by
    have hn : P.support.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      simpa [he] using P.total
    exact_mod_cast card_pos.mpr (hn.mono hs)
  have ht (x : Ω) (hx : x ∈ P.support) :
      P.atom x * -log (P.atom x) ≤ P.atom x * log #s + (1/#s - P.atom x) := by
    have hp := (P.mem x).mp hx
    have hl := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr he) hp)
    rw [Real.log_div (one_div_pos.mpr he).ne' hp.ne',one_div,Real.log_inv] at hl
    have hh := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub _ (_ / _) _,mul_div_cancel₀ _ hp.ne',mul_one,← one_div] at hh
    linarith
  have hi := Finset.sum_le_sum ht
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,P.total] at hi
  have hb : (#P.support:ℝ)*(1/(#s:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one he]
    exact_mod_cast card_le_card hs
  rw [H,E_eq]
  linarith only [hi,hb]

theorem H_bound [Fintype Ω] : P.H ≤ log (Fintype.card Ω) := P.H_le_log (subset_univ _)

theorem entropy_eq (f : Ω → Γ) :
    P.entropy f = P.E (fun x => -log ((P.map f).atom (f x))) := rfl

theorem mono_info (f : Ω → Γ) : P.entropy f ≤ P.H :=
  P.E_mono_pos fun x hx =>
    neg_le_neg (Real.log_le_log hx (P.atom_le_map f x))

theorem condH_eq (f : Ω → Γ) (g : Ω → Δ) :
    P.condH f g = P.E (fun x => -log (((P.post f x).map g).atom (g x))) :=
  P.cond_E f (fun y x => -log (((P.fiber f y).map g).atom (g x)))

theorem chain (f : Ω → Γ) (g : Ω → Δ) :
    P.entropy (fun x => (f x,g x)) = P.entropy f + P.condH f g := by
  rw [entropy_eq,entropy_eq,condH_eq,← E_add]
  apply E_congr_pos
  intro x hx
  rw [P.post_atom f g hx,Real.log_div
    (hx.trans_le (P.atom_le_map (fun t => (f t,g t)) x)).ne'
    (hx.trans_le (P.atom_le_map f x)).ne']
  ring

theorem condH_nn (f : Ω → Γ) (g : Ω → Δ) : 0 ≤ P.condH f g :=
  (P.map f).E_nonneg fun _ => H_nn _

theorem condH_bound [Fintype Δ] (f : Ω → Γ) (g : Ω → Δ) :
    P.condH f g ≤ log (Fintype.card Δ) :=
  (P.map f).E_le fun _ _ => H_bound _

theorem entropy_congr (f : Ω → Γ) (g : Ω → Δ)
    (h : ∀ x y, 0 < P.atom x → 0 < P.atom y → (f x = f y ↔ g x = g y)) :
    P.entropy f = P.entropy g := by
  apply P.E_congr_pos
  intro x hx
  have he : (P.map f).atom (f x) = (P.map g).atom (g x) :=
    P.E_congr_pos fun y hy => congrArg ind (propext (h y x hy hx))
  dsimp only
  rw [he]

end ThreeSat.Discrete.Law
