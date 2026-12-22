module
public import ThreeSat.Law.Pinning
import all ThreeSat.Law.Pinning
public import ThreeSat.Law.Discrimination
import all ThreeSat.Law.Discrimination
@[expose] public section


/-!
Pins decorrelate a bounded list of queries on average. A query may
report any chosen function of the pinned variable.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

namespace Law
variable {Ω Γ ι : Type*}

theorem sequence_map (Q : ι → Law Ω) (f : ι → Ω → Γ) (xs : List ι) :
    (sequence Q xs).map (List.zipWith f xs) = sequence (fun i => (Q i).map (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    apply Law.ext
    intro g
    simp only [sequence,E_map,E_bind,List.zipWith]
    apply E_congr
    intro y
    exact congrArg (fun R : Law (List Γ) => R.E (fun ys => g (f i y::ys))) ih

end Law

namespace Pin
variable {Ω Γ ι K L : Type*} (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K) (R : Law ι)

def variation (us : List ι) := (actual P X us).tv (independent P X us)

theorem variation_nonneg (us : List ι) : 0 ≤ variation P X us :=
  (Law.tv_range _ _).1

theorem variation_project (f : ι → K → L) (us : List ι) :
    variation P (fun i x => f i (X i x)) us ≤ variation P X us := by
  have he := Law.tv_map (actual P X us) (independent P X us) (List.zipWith f us)
  have hc : List.zipWith f us ∘ read X us = read (fun i x => f i (X i x)) us := by
    clear he
    funext x
    induction us with
    | nil => rfl
    | cons i us ih =>
      change f i (X i x) :: _ = f i (X i x) :: _
      exact congrArg (List.cons _) ih
  rw [actual,Law.map_map,hc,independent,Law.sequence_map] at he
  exact he

theorem variation_sq (us : List ι) : variation P X us ^ 2 ≤ discrepancy P X us :=
  Law.pinsker _ _ (dominated P X us)

def average (T k : ℕ) [NeZero T] := (pins R T).E (fun xs => (R.draws k).E fun ys =>
  P.E fun x => variation (P.post (observe G X xs) x) X ys)

theorem mean_variation [Fintype K] (T k : ℕ) [NeZero T] :
    average P G X R T k ^ 2 ≤ k^2*log (Fintype.card K)/T := by
  refine le_trans ?_ (pinning_post P G X R T k)
  apply le_trans (Law.E_sq _ _)
  apply Law.E_mono
  intro xs
  apply le_trans (Law.E_sq _ _)
  apply Law.E_mono
  intro ys
  refine le_trans (P.E_sq _) ?_
  exact P.E_mono fun x => variation_sq _ _ _

theorem projected [Fintype K] (T k : ℕ) [NeZero T] (f : ι → K → L) :
    ((pins R T).E (fun xs => (R.draws k).E fun ys => P.E fun x =>
      variation (P.post (observe G X xs) x) (fun i z => f i (X i z)) ys)) ^ 2 ≤
        k^2*log (Fintype.card K)/T := by
  apply le_trans _ (mean_variation P G X R T k)
  apply pow_le_pow_left₀
  · exact Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => P.E_nonneg fun _ =>
      variation_nonneg _ _ _
  · exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => P.E_mono fun _ =>
      variation_project _ _ _ _

end Pin
end ThreeSat.Discrete
