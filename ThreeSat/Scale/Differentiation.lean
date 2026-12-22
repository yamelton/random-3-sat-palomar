module
public import ThreeSat.Scale.Profile
import all ThreeSat.Scale.Profile
@[expose] public section


open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Scale
variable {ι : Type*} [Fintype ι]

def generator (h : Vec ι → ℝ) (x : Vec ι) := ∑ i, part i h x

theorem grow_generator (i : ι) (h : Vec ι → ℝ) :
    generator h ∘ inc i = fun x => generator (h ∘ inc i) x + (h (inc i x) - h x) := by
  funext x
  simp [generator,part_grow,sum_add_distrib]

def along (v : ι → ℝ) (t : ℝ) := fun i => t * v i

omit [Fintype ι] in
theorem valid_along {v : ι → ℝ} (hv : valid v) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    valid (along v t) :=
  fun i => ⟨mul_nonneg ht.1 (hv i).1,mul_le_one₀ ht.2 (hv i).1 (hv i).2⟩

omit [Fintype ι] in
theorem run_along (l : List ι) (v : ι → ℝ) (i : ι) (h : Vec ι → ℝ) (hv : valid v) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (run (along v t) (i::l)).E h =
      t*v i*(run (along v t) l).E (h ∘ inc i) + (1-t*v i)*(run (along v t) l).E h :=
  run_E (valid_along hv ht) _ _ _

def poly (v : ι → ℝ) : List ι → (Vec ι → ℝ) → ℝ → ℝ
  | [],h,_ => h 0
  | i::l,h,t => t*v i * poly v l (h ∘ inc i) t + (1-t*v i) * poly v l h t

variable {v : ι → ℝ} {t : ℝ}

omit [Fintype ι] in
theorem poly_eval (hv : valid v) (ht : t ∈ Set.Icc (0:ℝ) 1) (l : List ι) (h : Vec ι → ℝ) :
    poly v l h t = (run (along v t) l).E h := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih => rw [poly,run_along l _ _ _ hv ht,ih,ih]

theorem derivative (hv : valid v) (ht : t ∈ Set.Ioc (0:ℝ) 1) (l : List ι) (h : Vec ι → ℝ) :
    HasDerivAt (poly v l h) ((run (along v t) l).E (generator h) / t) t := by
  induction l generalizing h with
  | nil =>
    have he : generator h 0 = 0 := by simp [generator,part]
    simpa [run,he,poly] using hasDerivAt_const t (h 0)
  | cons i l ih =>
    have hx : HasDerivAt (fun z : ℝ => z*v i) (v i) t := by
      simpa using (hasDerivAt_id' t).mul_const (v i)
    have H := (hx.fun_mul (ih (h ∘ inc i))).add ((hx.const_sub 1).fun_mul (ih h))
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    refine H.congr_deriv ?_
    rw [poly_eval hv ht',poly_eval hv ht',run_along _ _ _ _ hv ht',grow_generator,
      Law.E_add,Law.E_sub]
    have hn := ht.1.ne'
    change _ = (t*v i*((run (along v t) l).E (generator (h ∘ inc i)) +
      ((run (along v t) l).E (h ∘ inc i) - (run (along v t) l).E h)) +
      (1-t*v i)*(run (along v t) l).E (generator h)) / t
    field_simp
    ring

theorem slope (hv : valid v) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ) (h : Vec ι → ℝ) :
    ∃ t ∈ Set.Ioo a 1, (profile N v).E h =
      (profile N (along v a)).E h + (1-a)*(profile N (along v t)).E (generator h)/t := by
  have H (t : ℝ) (ht : t ∈ Set.Icc a 1) :=
    derivative hv (show t ∈ Set.Ioc (0:ℝ) 1 from ⟨ha.1.trans_le ht.1,ht.2⟩) (trials ι N) h
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (poly v (trials ι N) h)
    (fun z => (run (along v z) (trials ι N)).E (generator h)/z) ha.2
    (fun z hz => (H z hz).continuousAt.continuousWithinAt)
    (fun z hz => H z (Set.Ioo_subset_Icc_self hz))
  rw [poly_eval hv (Set.right_mem_Icc.mpr zero_le_one),
    poly_eval hv (Set.Ioo_subset_Icc_self ha),show along v 1 = v by ext; simp [along]] at he
  refine ⟨t,ht,?_⟩
  have he' := (eq_div_iff (sub_pos.mpr ha.2).ne').mp he
  rw [div_mul_eq_mul_div,mul_comm _ (1-a)] at he'
  unfold profile
  linarith only [he']

end ThreeSat.Scale
