module
public import ThreeSat.Binary.Bridge
import all ThreeSat.Binary.Bridge
@[expose] public section


/-! Adding independent public data to a channel averages its
information over the public data. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

variable {Z : Type}

theorem split_info (P : Law Y) (Q : Law Ω) (K : Y → Ω → Law Γ) :
    info P (fun y => Q.joint (K y)) =
    Q.E (fun u => info P (fun y => K y u)) := by
  have he : P.bind (fun y => Q.joint (K y)) = Q.joint (fun u => P.bind (fun y => K y u)) := by
    apply Law.ext
    intro f
    simp only [Law.E_bind,Law.E_joint]
    exact Law.E_comm _ _ _
  rw [info_eq,he,Law.joint_H]
  simp only [Law.joint_H,Law.E_add,Law.E_const,info_eq,Law.E_sub]
  rw [Law.E_comm P]
  ring

theorem reveal_pair {M : Type} (P : Law Y) (A : Y → Law Z) (Q : Law Ω) (K : Y → Ω → Law Γ)
    (l : Ω × Γ → M) (hl : ∀ u v z w, 0 < Q.atom u → 0 < Q.atom v →
      l (u,z) = l (v,w) → (u,z) = (v,w)) :
    info P (fun y => (A y).prod ((Q.joint (K y)).map l)) =
    Q.E (fun u => info P (fun y => (A y).prod (K y u))) := by
  let f (z : Ω × Z × Γ) := (z.2.1,l (z.1,z.2.2))
  have he (y : Y) : (A y).prod ((Q.joint (K y)).map l) =
      (Q.joint fun u => (A y).prod (K y u)).map f := by
    apply Law.ext
    intro g
    simp only [Law.E_map,Law.E_joint,Law.E_prod,f]
    exact Law.E_comm _ _ _
  simp_rw [he]
  refine Eq.trans (info_map P (fun y => Q.joint fun u => (A y).prod (K y u)) f ?_)
    (split_info P Q (fun y u => (A y).prod (K y u)))
  rintro i j ⟨u,x,z⟩ ⟨v,y,w⟩ hu hv h
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hl u v z w ((Law.joint_pos _ _ _).mp hu).1
    ((Law.joint_pos _ _ _).mp hv).1 he)
  rfl

variable [Inhabited Ω] [Inhabited Γ] [Inhabited Z]

def pack (s : Finset ℕ) (l : Ω × Γ → Z) (z : Row Ω × Row Γ) :=
  Law.trim s (fun i => l (z.1 i,z.2 i))

theorem pack_law (s : Finset ℕ) (Q : ℕ → Law Ω) (K : ℕ → Ω → Law Γ)
    (l : Ω × Γ → Z) :
    ((Law.batch s Q).joint (fun u => Law.batch s (fun i => K i (u i)))).map (pack s l) =
      Law.batch s (fun i => ((Q i).joint (K i)).map l) := by
  rw [Law.batch_joint]
  exact Law.batch_map s (fun i => (Q i).joint (K i)) (fun _ => l)

theorem reveal_batch (s : Finset ℕ) (P : Law Y) (Q : ℕ → Law Ω)
    (K : Y → ℕ → Ω → Law Γ) (l : Ω × Γ → Z)
    (hl : ∀ i ∈ s, ∀ u v z w, 0 < (Q i).atom u → 0 < (Q i).atom v →
      l (u,z) = l (v,w) → (u,z) = (v,w)) :
    info P (fun y => Law.batch s fun i => ((Q i).joint (K y i)).map l) =
    (Law.batch s Q).E (fun u => info P fun y => Law.batch s fun i => K y i (u i)) := by
  let T (y : Y) (u : Row Ω) := Law.batch s fun i => K y i (u i)
  simp_rw [← pack_law s Q _ l]
  refine Eq.trans (info_map P (fun y => (Law.batch s Q).joint (T y)) (pack s l) ?_)
    (split_info P (Law.batch s Q) T)
  rintro i j ⟨u,z⟩ ⟨v,w⟩ hu hv h
  obtain ⟨hu,hz⟩ := (Law.joint_pos _ _ _).mp hu
  obtain ⟨hv,hw⟩ := (Law.joint_pos _ _ _).mp hv
  have he (k) (hk : k ∈ s) : (u k,z k) = (v k,w k) := by
    apply hl k hk _ _ _ _ (Law.batch_pos hu hk) (Law.batch_pos hv hk)
    simpa only [pack,Law.trim_val _ hk] using congrFun h k
  exact Prod.ext ((Law.padded hu).ext (Law.padded hv) fun k hk => (Prod.mk.inj (he k hk)).1)
    ((Law.padded hz).ext (Law.padded hw) fun k hk => (Prod.mk.inj (he k hk)).2)

end ThreeSat.Binary

