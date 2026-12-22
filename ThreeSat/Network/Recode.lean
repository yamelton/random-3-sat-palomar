module
public import ThreeSat.Network.Signals
import all ThreeSat.Network.Signals
public import ThreeSat.Network.Prior
import all ThreeSat.Network.Prior
@[expose] public section


/-! A recoding is deterministic. It is one-to-one when the edge
key is known. The image law is specified for each positive tag. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Explore
variable {M O : Type} {G : Plant} {L : G.I → Law O} {K : Kernel M}

structure Code (G : Plant) (L : G.I → Law O) (K : Kernel M) where
  word : O → Signal M
  channel : ∀ i, (L i).map word = K i.val
  separate : ∀ i j : G.I, i.val.1 = j.val.1 →
    ∀ x y, 0 < (L i).atom x → 0 < (L j).atom y → word x = word y → x = y

namespace Code
variable (C : Code G L K)

def pad (s : Finset ℕ) (u : s → O) := Law.pad s (fun j => C.word (u j))

theorem pad_at {s : Finset ℕ} (u : s → O) (i : s) : C.pad s u i = C.word (u i) :=
  Law.pad_val _ _

theorem compatible {b : Bool} (x : G.X b) {s : Finset ℕ} (hs : s ⊆ x.val.1.1.ports) :
    (Law.tensor (fun j : s => L (G.port x j))).map (C.pad s) =
      Law.batch s (fun j => K (tag G.depth b x j)) := by
  let f := fun _ : s => C.word
  change ((Law.tensor (fun j : s => L (G.port x j))).map (fun q j => f j (q j))).map
    (Law.pad s) = _
  rw [Law.tensor_map,Law.batch]
  have he (j : s) : (L (G.port x j)).map (f j) = K (tag G.depth b x j) := by
    unfold f
    rw [C.channel,G.val_port x (hs j.property)]
  simp_rw [he]

theorem pad_inj {b : Bool} (x y : G.X b) {s : Finset ℕ} (hs : s ⊆ x.val.1.1.ports)
    (he : x.val.1 = y.val.1) (u v : s → O)
    (hu : 0 < (Law.tensor (fun j : s => L (G.port x j))).atom u)
    (hv : 0 < (Law.tensor (fun j : s => L (G.port y j))).atom v)
    (h : C.pad s u = C.pad s v) : u = v := by
  have hp (z : G.X b) (w : s → O)
      (hw : 0 < (Law.tensor (fun j : s => L (G.port z j))).atom w) (i : s) :
      0 < (L (G.port z i)).atom (w i) := by
    rw [Law.tensor_atom] at hw
    exact (Law.atom_nn _ _).lt_of_ne fun h => hw.ne' (prod_eq_zero (mem_univ i) h.symm)
  funext i
  have hi := hs i.2
  have hi' : i.val ∈ y.val.1.1.ports := he ▸ hi
  refine C.separate _ _ ?_ _ _ (hp x u hu i) (hp y v hv i) ?_
  · rw [G.val_port x hi,G.val_port y hi']
    exact congrArg (fun a => key G.depth b a i) he
  rw [← C.pad_at,← C.pad_at,h]

end Code

abbrev Wrap (G : Plant) (b : Bool) (O : Type) :=
  Σ a : G.A b, Σ i : ℕ, (a.val.1.ports.erase i) → O

def bundle (b : Bool) (L : G.I → Law O) (x : Head (G.face b)) : Law (Wrap G b O) :=
  (Law.tensor (fun j : (x.1.val.1.1.ports.erase x.2) => L (G.port x.1 j))).map
    (fun u => ⟨G.visible x.1,x.2,u⟩)

def direction (b : Bool) (L : G.I → Law O) (i : G.I) :=
  (drawHead (G.face b) i).bind (bundle b L)

namespace Code
variable (C : Code G L K) (b : Bool)

def label (u : Wrap G b O) : Signal M :=
  let v : Focus := ⟨u.1.val.1,u.2.1⟩
  .node v (Law.trim v.rest u.1.val.2) (C.pad v.rest u.2.2)

theorem bundle_image (x : Head (G.face b)) :
    (bundle b L x).map (C.label b) = record G.depth b K (G.readHead x) := by
  let v := focus (G.readHead x)
  exact congrArg (fun p => Law.map p (Signal.node v (away (G.readHead x))))
    (C.compatible (b := b) x.1 (s := v.rest) (erase_subset _ _))

theorem expanded (i : G.I) : (direction b L i).map (C.label b) = G.fire b K i.val := by
  rw [Plant.fire,← G.drawn b i]
  apply Law.ext
  intro f
  apply Law.E_congr (drawHead (G.face b) i)
  intro x
  exact congrArg (fun p => Law.E p f) (C.bundle_image b x)

end Code
end ThreeSat.Network

