module
public import ThreeSat.Law.Batch
import all ThreeSat.Law.Batch
@[expose] public section


/-! Independent conditional samples commute with independent products. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {ι Ω Γ Y : Type*} [DecidableEq ι] [Inhabited Ω] [Inhabited Γ] [Inhabited Y]
    {s t : Finset ι} {i j : ι}

theorem batch_bind (s : Finset ι) (P : ι → Law Ω) (K : ι → Ω → Law Γ) :
    (batch s P).bind (fun x => batch s (fun i => K i (x i))) =
      batch s (fun i => (P i).bind (K i)) := by
  apply atom_rigid
  intro y hy
  obtain ⟨x,_,hx⟩ := (atom_bind_pos _ _ y).mp hy
  have hh := padded hx
  rw [bind_atom,batch_atom _ hh]
  simp_rw [fun x : ι → Ω => batch_atom (fun i => K i (x i)) hh]
  exact (batch_prod s P (fun i z => (K i z).atom (y i))).le

theorem batch_joint (s : Finset ι) (P : ι → Law Ω) (K : ι → Ω → Law Γ) :
    (batch s P).joint (fun x => batch s (fun i => K i (x i))) =
      (batch s (fun i => (P i).joint (K i))).map
        (fun z => (fun i => (z i).1,fun i => (z i).2)) := by
  let f (z : ι → Ω × Γ) := (fun i => (z i).1,fun i => (z i).2)
  have he : Function.Injective f :=
    fun z w h => funext fun i => Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  symm
  apply atom_rigid
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (atom_map_pos _ _ _).mp hz
  have ha : Padded s (fun i => (u i).1) := fun i hi => congrArg Prod.fst (padded hu i hi)
  have hb : Padded s (fun i => (u i).2) := fun i hi => congrArg Prod.snd (padded hu i hi)
  rw [atom_inj _ he,batch_atom _ (padded hu)]
  rw [joint_atom,batch_atom _ ha,batch_atom _ hb,← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun _ _ => joint_atom _ _ _ _)

theorem batch_product (s : Finset ι) (P : ι → Law Ω) (Q : ι → Law Γ) :
    (batch s P).prod (batch s Q) =
      (batch s (fun i => (P i).prod (Q i))).map
        (fun z => (fun i => (z i).1,fun i => (z i).2)) := batch_joint _ _ (fun i _ => Q i)

end ThreeSat.Discrete.Law
