module
public import ThreeSat.Channel.Net
import all ThreeSat.Channel.Net
@[expose] public section


/-! A partition of unity with support in the prescribed balls. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 


structure Cover (T : Template) (r : ℝ) where
  positive : 0 < r
  sites : Finset T.Msg
  covers : ∀ q : T.Msg, ∃ p ∈ sites, q.tv p < r/2

namespace Cover
variable {r : ℝ} (C : Cover T r)

def bumps (q : T.Msg) (p : C.sites) := max (r-q.tv p.val) 0
def total (q : T.Msg) := ∑ p, C.bumps q p
theorem bumps_nn (q : T.Msg) (p : C.sites) : 0 ≤ C.bumps q p := le_max_right _ _
theorem total_ge (q : T.Msg) : r/2 ≤ C.total q := by
  obtain ⟨p,hp,he⟩ := C.covers q
  exact le_trans (b := C.bumps q ⟨p,hp⟩) (le_trans (by linarith only [he]) (le_max_left _ _))
    (single_le_sum (f := C.bumps q) (fun _ _ => C.bumps_nn q _) (mem_univ _))
theorem total_pos (q : T.Msg) : 0 < C.total q := (half_pos C.positive).trans_le (C.total_ge _)

theorem bumps_diff (q q' : T.Msg) (p : C.sites) :
    C.bumps q p - C.bumps q' p ≤ q.tv q' := by
  have hh := q'.tv_triangle q p.val
  rw [q'.tv_comm q] at hh
  rw [sub_le_iff_le_add,bumps]
  exact max_le (by unfold bumps; linarith only [hh,le_max_left (r-q'.tv p.val) 0])
    (add_nonneg (q.tv_range q').1 (C.bumps_nn _ _))

theorem total_diff (q q' : T.Msg) :
    C.total q - C.total q' ≤ C.sites.card * q.tv q' := by
  rw [total,total,← sum_sub_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] using
    sum_le_sum (s := univ) (fun p _ => C.bumps_diff q q' p)

def choose (q : T.Msg) := Law.weighted (univ : Finset C.sites)
  (fun p => C.bumps q p / C.total q)
  (fun _ => div_nonneg (C.bumps_nn _ _) (C.total_pos _).le)
  (by rw [← sum_div]; exact div_self (C.total_pos q).ne')

theorem prob (q : T.Msg) (p : C.sites) :
    (C.choose q).atom p = C.bumps q p / C.total q := by
  change (∑ x : C.sites, C.bumps q x / C.total q * ind (x=p)) = _
  simp [ind]

theorem spread (q : T.Msg) (p : C.sites) (hp : 0 < (C.choose q).atom p) :
    q.tv p.val ≤ r := by
  rw [C.prob] at hp
  have he := (lt_div_iff₀ (C.total_pos q)).mp hp
  rw [zero_mul] at he
  exact (sub_pos.mp (lt_of_lt_of_le he (by
    unfold bumps at *
    rw [max_eq_left (le_of_not_gt (fun hn => by rw [max_eq_right hn.le] at he; exact lt_irrefl _ he))]))).le

def slope := (1+(C.sites.card:ℝ)) / (r/2)

theorem atom_diff (q q' : T.Msg) (p : C.sites) :
    (C.choose q).atom p - (C.choose q').atom p ≤ C.slope * q.tv q' := by
  have hp := (C.choose q').atom_nn p
  have hu := (C.choose q').atom_le p
  have hh := mul_le_mul_of_nonneg_left (C.total_diff q' q) hp
  rw [q'.tv_comm q,mul_sub] at hh
  have he : (C.choose q').atom p * C.total q' = C.bumps q' p := by
    rw [C.prob,div_mul_cancel₀ _ (C.total_pos _).ne']
  have ht := C.bumps_diff q q' p
  have hv := (q.tv_range q').1
  refine le_trans (b := ((1+(C.sites.card:ℝ))*q.tv q')/C.total q) ?_ ?_
  · rw [le_div_iff₀ (C.total_pos _),sub_mul,C.prob q,div_mul_cancel₀ _ (C.total_pos _).ne']
    linarith only [hh,he,ht,mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg C.sites.card) hv) hu]
  · rw [slope,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (half_pos C.positive) (C.total_ge q)

def test (p : C.sites) : T.Test where
  eval q := (C.choose q).atom p
  lip := C.slope
  nn := div_nonneg (by positivity) (half_pos C.positive).le
  bound q := by rw [abs_of_nonneg (Law.atom_nn _ _)]; exact Law.atom_le _ _
  diff q q' := abs_le.mpr ⟨by
    rw [neg_le,neg_sub,q.tv_comm]; exact C.atom_diff _ _ _,C.atom_diff _ _ _⟩

end Cover

end ThreeSat.Channel

