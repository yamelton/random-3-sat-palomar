module
public import ThreeSat.Law.Batch
import all ThreeSat.Law.Batch
@[expose] public section


/-! Isolating a distinguished socket in a random array. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {ι Ω Γ Y : Type*} [DecidableEq ι] [Inhabited Ω] [Inhabited Γ] [Inhabited Y]
    {s t : Finset ι} {i j : ι}

open Function

theorem Padded.update {x : ι → Ω} (h : Padded s x) (hi : i ∈ s) (a : Ω) :
    Padded s (Function.update x i a) := by
  intro j hj
  rw [update_of_ne (show j ≠ i by rintro rfl; contradiction),h _ hj]

theorem Padded.extend {x : ι → Ω} (h : Padded (s.erase i) x) (hi : i ∈ s) (a : Ω) :
    Padded s (Function.update x i a) :=
  Padded.update (fun j hj => h j (fun h => hj (mem_of_mem_erase h))) hi a

theorem trim_erase_update (s : Finset ι) (i : ι) (x : ι → Ω) (z : Ω) :
    trim (s.erase i) (Function.update x i z) = trim (s.erase i) x :=
  trim_congr fun _ h => update_of_ne (mem_erase.mp h).1 _ _

theorem Padded.restore {x : ι → Ω} (h : Padded s x) (i : ι) :
    Function.update (trim (s.erase i) x) i (x i) = x := by
  funext j
  by_cases he : j = i
  · rw [he,update_self]
  rw [update_of_ne he]
  by_cases hj : j ∈ s
  · rw [trim_val x (mem_erase.mpr ⟨he,hj⟩)]
  · rw [trim_out _ (fun h => hj (mem_of_mem_erase h)),h _ hj]

theorem batch_split (P : ι → Law Ω) (hi : i ∈ s) :
    (batch s P).map (fun x => (trim (s.erase i) x,x i)) =
      (batch (s.erase i) P).prod (P i) := by
  symm
  apply atom_rigid
  rintro ⟨x,y⟩ h
  have hx := padded ((prod_pos _ _ _).mp h).1
  let z := update x i y
  have he : (trim (s.erase i) z,z i) = (x,y) := by
    unfold z; rw [trim_erase_update,hx.trim_eq,update_self]
  have hh := atom_le_map (batch s P) (fun u => (trim (s.erase i) u,u i)) z
  rw [he,batch_atom _ (hx.extend hi y),← mul_prod_erase _ _ hi] at hh
  rw [prod_atom,batch_atom _ hx,mul_comm]
  refine le_trans (le_of_eq ?_) hh
  rw [update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])

theorem batch_remove (P : ι → Law Ω) (hi : i ∈ s) :
    ((batch (s.erase i) P).prod (P i)).map (fun z => update z.1 i z.2) = batch s P := by
  rw [← batch_split P hi,map_map]
  exact (batch s P).map_congr (fun _ hx => (padded hx).restore i)

theorem E_isolate (P : ι → Law Ω) (hi : i ∈ s) (f : (ι → Ω) → ℝ) :
    (batch s P).E f = (batch (s.erase i) P).E fun x => (P i).E fun z => f (update x i z) := by
  rw [← batch_remove P hi]; rfl

theorem E_drop (P : ι → Law Ω) (hi : i ∈ s) (f : (ι → Ω) → Ω → ℝ) :
    (batch s P).E (fun x => f (trim (s.erase i) x) (x i)) =
      (batch (s.erase i) P).E fun x => (P i).E (f x) :=
  congrArg (fun Q => Law.E Q (Function.uncurry f)) (batch_split P hi)

end ThreeSat.Discrete.Law
