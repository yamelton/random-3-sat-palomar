module
public import ThreeSat.Binary.Scalar
import all ThreeSat.Binary.Scalar
@[expose] public section


/-! The two marginals of a coupled update. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

open ThreeSat.Path

def fire (F : Frame) (b : Bool) (P : Law Rate) :=
  (F.tip b).bind fun v => (Network.iid v.rest P).map (send b v)

def route (F : Frame) (b : Bool) (P : Law Couple) :=
  (F.tip b).bind fun v => (Network.iid v.rest P).map
    fun p => (send b v (fun i => (p i).1),send b v (fun i => (p i).2))

def effort (P : Law Couple) := P.E fun z => |z.1.val - z.2.val|

theorem iid_local [Inhabited Ω] [Inhabited Γ] (s : Finset ℕ) (P : Law Ω) (g : Ω → Γ)
    (f : Row Γ → ℝ) (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    (Network.iid s P).E (fun u => f (fun i => g (u i))) =
      (Network.iid s (P.map g)).E f := by
  unfold Network.iid
  rw [← Law.batch_map s (fun _ => P) (fun _ => g),Law.E_map]
  exact Law.E_congr _ fun u => hf _ _ fun _ hi => (Law.trim_val (fun i => g (u i)) hi).symm

theorem iid_send [Inhabited Ω] (b : Bool) (P : Law Ω) (g : Ω → Rate) (v : Focus)
    (f : Rate → ℝ) :
    (Network.iid v.rest P).E (fun u => f (send b v (fun i => g (u i)))) =
      (Network.iid v.rest (P.map g)).E (fun p => f (send b v p)) :=
  iid_local v.rest P g (fun p => f (send b v p))
    (fun _ _ h => congrArg f (send_congr h b))

theorem route_fst (F : Frame) (b : Bool) (P : Law Couple) :
    (route F b P).map Prod.fst = fire F b (P.map Prod.fst) := by
  apply Law.ext
  intro f
  simp only [route,fire,Law.E_map,Law.E_bind]
  exact Law.E_congr _ fun v => iid_send b P Prod.fst v f

theorem route_snd (F : Frame) (b : Bool) (P : Law Couple) :
    (route F b P).map Prod.snd = fire F b (P.map Prod.snd) := by
  apply Law.ext
  intro f
  simp only [route,fire,Law.E_map,Law.E_bind]
  exact Law.E_congr _ fun v => iid_send b P Prod.snd v f

theorem transfer_eq [Inhabited Ω] (F : Frame) (b : Bool) (R : Law (Box Ω)) :
    transfer F b R = fire F b (R.map Box.x) := by
  apply Law.ext
  intro f
  simp only [transfer,fire,Law.E_map,Law.E_bind]
  exact Law.E_congr _ fun v => iid_send b R Box.x v f

theorem and_eq [Inhabited Ω] (F : Frame) (R : Law (Box Ω)) :
    (conjunction F R).map Box.x = fire F false (R.map Box.x) := (transfer_eq _ _ _)

theorem inverse_fst (s : Finset ℕ) (P : Law Couple) :
    (Network.iid s P).E (fun p => inverse s (fun i => (p i).1)) =
      (P.map Prod.fst).E invGap ^ s.card := by
  simp only [inverse,Network.iid,Law.E_map]
  rw [Law.batch_prod _ _ (fun _ (z : Couple) => invGap z.1),prod_const]

theorem discrep (s : Finset ℕ) (P : Law Couple) :
    (Network.iid s P).E (fun p => discrepancy s (fun i => (p i).1) (fun i => (p i).2)) =
      (s.card:ℝ) * effort P := by
  simp only [Survey.val,Survey.discrepancy,Network.iid]
  rw [Law.batch_sum _ (fun _ (z : Couple) => |z.1.val-z.2.val|),sum_const,nsmul_eq_mul]
  rfl

theorem effort_route {S : Scheme} {B : ℝ} (hb : Bounded S B) (b : Bool) (P : Law Couple)
    (h : (P.map Prod.fst).E invGap ≤ 5) {t : ℝ} (ht : 0 < t) :
    effort (route S.toFrame b P) ≤ t*(3*(B*effort P))+B/t := by
  have hn : 0 ≤ effort P := Law.E_nonneg _ fun _ => abs_nonneg _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb.rest b) hn) (by norm_num)) ht.le)
    (div_le_div_of_nonneg_right (hb.given b) ht.le))
  rw [effort,route,Law.E_bind,← Law.E_mul,← Law.E_scale,← Law.E_scale,← Law.E_div,← Law.E_add]
  apply Law.E_mono_pos
  intro v hv
  have he := (Network.iid v.rest P).E_mono fun p =>
    send_error (Ready.of_tip hv) (fun i => (p i).1) (fun i => (p i).2) ht
  rw [Law.E_add,Law.E_scale,Law.E_scale,discrep,Law.E_div,inverse_fst] at he
  refine he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ ht.le))
  exact (pow_le_pow_left₀ (Law.E_nonneg _ fun _ => (ip _).le) h _).trans
    (pow_le_pow_right₀ (by norm_num) (card_erase_le.trans_eq (card_range _)))

theorem and_cap (F : Frame) (P : Law Rate) :
    (fire F false P).E invGap ≤ P.E invGap := by
  rw [fire,Law.E_bind]
  apply Law.E_le
  intro v hv
  have h := Ready.of_tip hv
  obtain ⟨i,hi⟩ := h.rest
  refine le_trans (b := (Network.iid v.rest P).E (fun p => invGap (p i))) ?_
    (Law.batch_choose _ hi _).le
  rw [Law.E_map]
  apply Law.E_mono
  intro p
  refine inv_anti₀ (sub_pos.mpr (p i).2.2) (sub_le_sub_left ?_ _)
  rw [send_false h,← mul_prod_erase _ _ hi]
  exact mul_le_of_le_one_right (p i).2.1
    (ok_prod (s := v.rest.erase i) (f := Survey.val p) (fun _ _ => rate_valid _)).2

end ThreeSat.Binary
