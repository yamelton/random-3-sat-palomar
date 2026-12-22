module
public import ThreeSat.Network.Recode
import all ThreeSat.Network.Recode
@[expose] public section


/-! Reconstruction of a recoded tree observation, inductively. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Explore
variable {M O : Type} {G : Plant} {L : G.I → Law O} {K : Kernel M}

namespace Code
variable (C : Code G L K) {b : Bool}

theorem restore {x y : G.X b} {i j : ℕ} (hi : i ∈ x.val.1.1.ports)
    (hj : j ∈ y.val.1.1.ports) (he : (G.port x i).val.1 = (G.port y j).val.1)
    (hf : (⟨x.val.1.1,i⟩ : Focus) = ⟨y.val.1.1,j⟩)
    (ht : Law.trim (x.val.1.1.ports.erase i) x.val.1.2 =
      Law.trim (y.val.1.1.ports.erase j) y.val.1.2) : x.val.1 = y.val.1 := by
  obtain ⟨hb,rfl⟩ := Focus.mk.inj hf
  apply Prod.ext hb
  have ha := (G.class_pos (G.labels_pos x).1).2.1
  have hc := (G.class_pos (G.labels_pos y).1).2.1
  rw [← hb] at hc ht
  apply ha.ext hc
  intro k hk
  by_cases h : k = i
  · subst k
    rw [G.val_port x hi,G.val_port y hj] at he
    simpa only [tag,key,outside] using congrArg (atSide (!b)) he
  have h₀ := congrFun ht k
  rwa [Law.trim_val _ (mem_erase.mpr ⟨h,hk⟩),Law.trim_val _ (mem_erase.mpr ⟨h,hk⟩)] at h₀

theorem same {a : G.A b} {x y : G.X b} (hx : G.visible x = a) (hy : G.visible y = a) (i : ℕ) (u v : (a.val.1.ports.erase i) → O)
    (hu : 0 < (Law.tensor (fun j : (a.val.1.ports.erase i) => L (G.port x j))).atom u)
    (hv : 0 < (Law.tensor (fun j : (a.val.1.ports.erase i) => L (G.port y j))).atom v)
    (h : C.pad _ u = C.pad _ v) : u = v := by
  subst a
  exact C.pad_inj x y (erase_subset _ _) (congrArg Subtype.val hy.symm) _ _ hu hv h

theorem restore_words (x y : G.X b) (i : ℕ)
    (hi : i ∈ x.val.1.1.ports) (he : x.val.1 = y.val.1)
    (u : (x.val.1.1.ports.erase i) → O) (v : (y.val.1.1.ports.erase i) → O)
    (hu : 0 < (Law.tensor (fun j : (x.val.1.1.ports.erase i) => L (G.port x j))).atom u)
    (hv : 0 < (Law.tensor (fun j : (y.val.1.1.ports.erase i) => L (G.port y j))).atom v)
    (h : C.pad _ u = C.pad _ v) :
    (⟨G.visible x,i,u⟩ : Wrap G b O) = ⟨G.visible y,i,v⟩ := by
  rcases x with ⟨⟨a,c⟩,hx⟩
  rcases y with ⟨⟨a',c'⟩,hy⟩
  change a = a' at he
  subst a'
  have hu' := C.pad_inj (b := b) ⟨(a,c),hx⟩ ⟨(a,c'),hy⟩
    (s := a.1.ports.erase i) (erase_subset _ _) rfl u v hu hv h
  subst v
  rfl

def step (b : Bool) : Code G (direction b L) (G.fire b K) where
  word := C.label b
  channel := C.expanded b
  separate := by
    intro i j he x y hx hy hg
    obtain ⟨⟨a,r⟩,ha,h₁⟩ := (Law.atom_bind_pos _ _ _).mp hx
    obtain ⟨⟨a',r'⟩,ha',h₂⟩ := (Law.atom_bind_pos _ _ _).mp hy
    obtain ⟨u,hu,rfl⟩ := (Law.atom_map_pos _ _ _).mp h₁
    obtain ⟨v,hv,rfl⟩ := (Law.atom_map_pos _ _ _).mp h₂
    obtain ⟨hr,hi⟩ := G.draw_pos ha
    obtain ⟨hr',hj⟩ := G.draw_pos ha'
    rw [← hi,← hj] at he
    obtain ⟨hf,ht,hw⟩ := Signal.node.inj hg
    have hh := restore hr hr' he hf ht
    have ee : r = r' := congrArg Focus.root hf
    subst r'
    exact C.restore_words a a' r hr hh u v hu hv hw

end Code
end ThreeSat.Network

