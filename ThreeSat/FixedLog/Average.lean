module
public import ThreeSat.FixedLog.Accuracy
import all ThreeSat.FixedLog.Accuracy
public import ThreeSat.Reference.Pair
import all ThreeSat.Reference.Pair
public import ThreeSat.Reference.Tensor
import all ThreeSat.Reference.Tensor
@[expose] public section


/-! The integer errors for a single and a double rule. -/
open Set Filter Finset Real
open scoped Classical Topology

namespace ThreeSat.FixedLog

open ThreeSat.Quadrature


open ThreeSat.Reference
noncomputable section

def eps : ℝ := 400000/prec

theorem error' {e : ℕ} (he : e ≤ 310) {x : ℤ} (hx : 0 < x) (hu : x ≤ 2^e) :
    |-log ((x:ℝ)/2^e) - (fixed e x:ℝ)/prec| ≤ eps := by
  rw [sub_div' prec_real.ne',abs_div,abs_of_pos prec_real,mul_comm _ (prec:ℝ)]
  exact div_le_div_of_nonneg_right (error he hx hu) prec_real.le

theorem total_eq (L : Rule) (f : ℤ → ℤ) :
    total L f = (L.map fun p => p.2*f p.1).sum := by
  have he (R : Rule) (c : ℤ) :
      R.foldl (fun s p => s+p.2*f p.1) c = c+(R.map fun p => p.2*f p.1).sum := by
    induction R generalizing c with
    | nil => simp
    | cons p R ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  simpa only [zero_add,total] using he L 0

theorem total_mass (L : Rule) : total L (fun _ => 1) = mass L := by simp [total_eq,mass]

theorem avg {f : ℝ → ℝ} {g : ℤ → ℤ} {D : ℤ} {C : ℝ} {L : Rule} (hm : 0 < mass L)
    (h : ∀ p ∈ L, 0 ≤ p.2 ∧ |f (p.1/D)-(g p.1:ℝ)/C| ≤ eps) :
    |Propagation.average D L f - (total L g:ℝ)/(C*mass L)| ≤ eps := by
  have he (R : Rule) (hr : ∀ p ∈ R, p ∈ L) :
      |eval D R f - (total R g:ℝ)/C| ≤ eps*(mass R:ℝ) := by
    induction R with
    | nil => simp [total_eq,mass]
    | cons p R ih =>
      have hp := h p (hr p (List.mem_cons_self ..))
      have hw : (0:ℝ) ≤ p.2 := by exact_mod_cast hp.1
      rw [eval_cons,show total (p::R) g = p.2*g p.1+total R g by simp [total_eq],
        show mass (p::R) = p.2+mass R by simp [mass],Int.cast_add,Int.cast_add,
        Int.cast_mul,add_div,add_sub_add_comm,mul_add, mul_div_assoc,← mul_sub]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun _ hx => hr _ (List.mem_cons_of_mem _ hx))))
      rw [abs_mul,abs_of_nonneg hw,mul_comm eps]
      exact mul_le_mul_of_nonneg_left hp.2 hw
  have hp : (0:ℝ) < mass L := by exact_mod_cast hm
  rw [Propagation.average,← div_div,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact he L (fun _ => id)

def approxC (L : Rule) := (clause L:ℝ)/(prec*mass L:ℝ)
def approxV (Q : Rule) := (site Q:ℝ)/((prec:ℝ)*mass Q*mass Q)

theorem clause_error {L : Rule} (h : OnMsg (square*Reference.unit) L) (hp : 0 < mass L) :
    |Propagation.average (square*Reference.unit) L (fun x => -log (1-x)) - approxC L| ≤ eps := by
  have hh : square*Reference.unit = 2^195 := by norm_num [square,Reference.unit]
  rw [hh] at h ⊢
  refine avg (g:=fun x => fixed 195 (2^195-x)) hp (fun p hx => ?_)
  obtain ⟨a,b,c⟩ := h p hx
  refine ⟨c,?_⟩
  have he := error' (e:=195) (x:=2^195-p.1) (by decide)
    (sub_pos.mpr b) (sub_le_self _ a)
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at he ⊢
  rw [sub_div,div_self (by positivity)] at he
  exact he

set_option exponentiation.threshold 400 in
theorem site_error {Q : Rule} (h : Good Q) :
    |twice Q Reference.cost - approxV Q| ≤ eps := by
  have hr (p : Point) (hp : p ∈ Q) : 0 < p.1 ∧ p.1 ≤ den := by
    have hh := h.loc hp
    have hd : (0:ℝ) < den := by exact_mod_cast den_pos
    exact ⟨Int.cast_pos.mp ((div_pos_iff_of_pos_right hd).mp hh.1),
      Int.cast_le.mp ((div_le_one hd).mp hh.2)⟩
  refine avg (f:=fun a => Propagation.average den Q (Reference.cost a))
    (g:=fun x => total Q fun y => fixed 308 (2^154*(x+y)-x*y)) h.1 (fun p hp => ?_)
  refine ⟨(h.2 p hp).2.2,avg h.1 (fun q hq => ⟨(h.2 q hq).2.2,?_⟩)⟩
  obtain ⟨a,b⟩ := hr p hp
  obtain ⟨c,d⟩ := hr q hq
  have hd := den_pos
  let k := den*(p.1+q.1)-p.1*q.1
  have hsq : (2:ℤ)^308 = den*den := by norm_num [den]
  have hl : 0 < k := by unfold k; nlinarith [mul_nonneg a.le (sub_nonneg.mpr d)]
  have hu : k ≤ 2^308 := by
    rw [hsq]; unfold k
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]
  have he := error' (by decide : 308 ≤ 310) hl hu
  have heq : Stability.norm (p.1/den) (q.1/den) = (k:ℝ)/2^308 := by
    have hs : (2:ℝ)^308 = (den:ℝ)*den := by exact_mod_cast hsq
    have hpos : (0:ℝ) < den := by exact_mod_cast hd
    rw [hs,Stability.norm]
    unfold k
    push_cast
    field_simp
  rw [Reference.cost,heq]
  exact he

end
end ThreeSat.FixedLog
