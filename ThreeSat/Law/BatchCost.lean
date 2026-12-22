module
public import ThreeSat.Law.BatchJoint
import all ThreeSat.Law.BatchJoint
public import ThreeSat.Law.BatchInsert
import all ThreeSat.Law.BatchInsert
public import ThreeSat.Channel.Entropy
import all ThreeSat.Channel.Entropy
@[expose] public section


/-! Entropy and relative entropy of a labelled family of observations. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {ι Ω Γ Y : Type*} [DecidableEq ι] [Inhabited Ω] [Inhabited Γ] [Inhabited Y]
    {s t : Finset ι} {i j : ι}

theorem H_batch (s : Finset ι) (P : ι → Law Ω) :
    (batch s P).H = ∑ i ∈ s, (P i).H := by
  refine Eq.trans ?_ (batch_sum (s := s) P (fun i x => -log ((P i).atom x)))
  apply E_congr_pos
  intro x hx
  rw [batch_atom P (padded hx),log_prod,sum_neg_distrib]
  exact fun _ hi => (batch_pos hx hi).ne'

theorem H_iid (s : Finset ι) (P : Law Ω) :
    (batch s (fun _ => P)).H = s.card * P.H := by rw [H_batch,sum_const,nsmul_eq_mul]

theorem batch_ac {P Q : ι → Law Ω} (h : ∀ i ∈ s, (P i).AC (Q i)) :
    (batch s P).AC (batch s Q) := fun _ hx =>
  batch_iff.mpr ⟨padded hx,fun i hi => h i hi _ (batch_pos hx hi)⟩

theorem batch_KL {P Q : ι → Law Ω} (h : ∀ i ∈ s, (P i).AC (Q i)) :
    (batch s P).KL (batch s Q) = ∑ i ∈ s, (P i).KL (Q i) := by
  have he := batch_sum (s := s) P (fun i x => log ((P i).atom x / (Q i).atom x))
  refine Eq.trans ?_ he
  apply E_congr_pos
  intro x hx
  rw [batch_atom P (padded hx),batch_atom Q (padded hx),← prod_div_distrib,log_prod]
  exact fun i hi => div_ne_zero (batch_pos hx hi).ne' (h i hi _ (batch_pos hx hi)).ne'

theorem batch_const (s : Finset ι) (x : ι → Ω) :
    batch s (fun i => pure (x i)) = pure (trim s x) := by
  apply Law.ext
  intro f
  rw [E_pure,← (batch s (fun i => pure (x i))).E_const (f (trim s x))]
  apply Law.E_congr_pos
  intro y hy
  exact congrArg f ((padded hy).ext (padded_trim _ _) fun i hi => by
    rw [trim_val _ hi]
    have he := batch_pos hy hi
    by_contra hn
    simp [atom,mass,Ne.symm hn] at he)

end ThreeSat.Discrete.Law
