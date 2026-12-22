module
public import ThreeSat.Stencil.Bounds
import all ThreeSat.Stencil.Bounds
@[expose] public section


/-! A class of functions with uniform control in every logarithmic patch. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil
set_option exponentiation.threshold 1024

structure Smooth (f : ℝ → ℂ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  ext : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ p : Patch, ∀ z ∈ closedBall (0:ℂ) 1,
    ‖F (p.atC z)‖ ≤ M) ∧ (∀ x : ℝ, F x = f x)

namespace Smooth
variable {f g : ℝ → ℂ} {M N : ℝ}

theorem mono (h : Smooth f M) (hle : M ≤ N) : Smooth f N := by
  obtain ⟨F,hd,hb,hr⟩ := h.ext
  exact ⟨h.pos.trans hle,F,hd,fun p z hz => (hb p z hz).trans hle,hr⟩

theorem done (h : Smooth f M) (hle : M ≤ Stencil.B) : Admits f :=
  ⟨(h.mono hle).ext⟩

theorem const (a : ℂ) : Smooth (fun _ => a) ‖a‖ :=
  ⟨norm_nonneg _,fun _ => a,differentiable_const _,fun _ _ _ => le_rfl,fun _ => rfl⟩

theorem mul (h : Smooth f M) (k : Smooth g N) :
    Smooth (fun x => f x * g x) (M*N) := by
  obtain ⟨F,hd,hb,hr⟩ := h.ext
  obtain ⟨G,he,hc,hs⟩ := k.ext
  exact ⟨mul_nonneg h.pos k.pos,fun z => F z * G z,hd.mul he,fun p z hz =>
    (norm_mul _ _).trans_le (mul_le_mul (hb _ _ hz) (hc _ _ hz) (norm_nonneg _) h.pos),
    fun x => by dsimp only; rw [hr,hs]⟩

theorem scale (h : Smooth f M) (a : ℂ) : Smooth (fun x => a * f x) (‖a‖*M) :=
  (const a).mul h

theorem sub (h : Smooth f M) (k : Smooth g N) :
    Smooth (fun x => f x - g x) (M+N) := by
  obtain ⟨F,hd,hb,hr⟩ := h.ext
  obtain ⟨G,he,hc,hs⟩ := k.ext
  exact ⟨add_nonneg h.pos k.pos,fun z => F z - G z,hd.sub he,fun p z hz =>
    (norm_sub_le _ _).trans (add_le_add (hb _ _ hz) (hc _ _ hz)),fun x => by dsimp only; rw [hr,hs]⟩

theorem sum {α : Type*} (s : Finset α) {v : α → ℝ → ℂ} {m : α → ℝ}
    (h : ∀ i ∈ s, Smooth (v i) (m i)) :
    Smooth (fun x => ∑ i ∈ s, v i x) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    have hv := h i (mem_insert_self ..)
    have hw := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨F,hd,hb,hr⟩ := hv.ext
    obtain ⟨G,he,hc,hs⟩ := hw.ext
    simp only [sum_insert hi]
    exact ⟨add_nonneg hv.pos hw.pos,fun z => F z + G z,hd.add he,fun p z hz =>
      (norm_add_le _ _).trans (add_le_add (hb _ _ hz) (hc _ _ hz)),fun x => by dsimp only; rw [hr,hs]⟩

theorem powers (n : ℕ) :
    Smooth (fun x => (((1-exp (-x)):ℝ):ℂ)^n) 1 := by
  refine ⟨zero_le_one,fun z => (1-Complex.exp (-z))^n,by fun_prop,fun p z hz => ?_,fun x => ?_⟩
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (p.disk hz)
  · push_cast; rfl

theorem wave {b : ℂ} {m : ℝ} (hb : 0 ≤ b.re)
    (hu : b.re/2 + |b.im| ≤ m) :
    Smooth (fun x => Complex.exp (-(x:ℂ)*b)) (exp m) := by
  refine ⟨(exp_pos _).le,fun z => Complex.exp (-z*b),by fun_prop,fun p z hz => ?_,fun x => rfl⟩
  obtain ⟨h₁,h₂⟩ := p.spans hz
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im]
  refine exp_le_exp.mpr ?_
  have hi := (le_abs_self ((p.atC z).im*b.im)).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) h₂))
  linarith only [hi,hu,mul_le_mul_of_nonneg_right h₁ hb]

theorem waveR {b : ℝ} (hb : b ∈ Icc (0:ℝ) 4) :
    Smooth (fun x => (exp (-x*b):ℂ)) 9 := by
  have hw := wave (b:=(b:ℂ)) (m:=2) hb.1
    (by rw [Complex.ofReal_re,Complex.ofReal_im,abs_zero]; linarith [hb.2])
  have he : exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [exp_pos 1,Real.exp_one_lt_d9]
  simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg] using hw.mono he

theorem entropy : Smooth (fun x => ((x*exp (-x):ℝ):ℂ)) 9 := by
  refine ⟨by norm_num,fun z => z*Complex.exp (-z),by fun_prop,fun p z hz => ?_,fun x => ?_⟩
  · obtain ⟨h₁,h₂⟩ := p.spans hz
    rw [norm_mul,Complex.norm_exp,Complex.neg_re]
    let w := p.atC z
    have hu : ‖w‖ ≤ w.re+2 := by
      have hh := Complex.norm_le_abs_re_add_abs_im w
      dsimp [w] at *
      rcases le_total (p.atC z).re 0 with h|h
      · rw [abs_of_nonpos h] at hh; linarith
      · rw [abs_of_nonneg h] at hh; linarith
    have hv : w.re+2 ≤ exp (w.re+1) := by linarith only [Real.add_one_le_exp (w.re+1)]
    calc ‖w‖*exp (-w.re) ≤ exp (w.re+1)*exp (-w.re) :=
           mul_le_mul_of_nonneg_right (hu.trans hv) (exp_pos _).le
         _ ≤ 9 := by rw [← exp_add,show w.re+1+-w.re=1 by ring]; linarith [Real.exp_one_lt_d9]
  · push_cast; rfl
end Smooth

end ThreeSat.Packet
