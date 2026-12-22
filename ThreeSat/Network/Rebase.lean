module
public import ThreeSat.Network.Reprice
import all ThreeSat.Network.Reprice
@[expose] public section


/-! Exact score conversion for raw tree signals. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

namespace Plant
variable {G : Plant} {L R : Kernel M} {A : Channel.Pair G.paint}

theorem left_price (C : Code G (A.kernel false) R) :
    Channel.stars G.model A = G.unit * G.starMI true R := by
  have he := G.face_sum true (fun a => info (G.colour true a) (G.starRead true R a))
  rw [show G.stock true = G.unit from mul_one G.unit] at he
  exact Eq.trans (sum_congr rfl fun a _ => congrArg ((G.face true).mass a * ·)
    (C.sound_info true a)) he

theorem right_price (C : Code G (A.kernel true) L) :
    Channel.stars G.model.flip A.reverse = G.stock false * G.starMI false L :=
  Eq.trans (sum_congr rfl fun a _ => congrArg ((G.face false).mass a * ·)
    (C.sound_info false a))
    (G.face_sum false (fun a => info (G.colour false a) (G.starRead false L a)))

theorem pair_product (k : G.K) (i : G.paint.Colour k) (A : Channel.Pair G.paint) :
    ((G.model.pairRequest k).signal A i).map (fun x => (x true,x false)) =
      (A.kernel true i.val).prod (A.kernel false i.val) := by
  apply Law.atom_ext
  rintro ⟨x,y⟩
  let f (z : (b : Bool) → A.obs b) := (z true,z false)
  have hf : Function.Injective f := by
    intro z w he
    exact funext fun b => by
      cases b
      · exact congrArg Prod.snd he
      · exact congrArg Prod.fst he
  let z : (b : Bool) → A.obs b := fun b => Bool.rec y x b
  refine Eq.trans (Law.atom_inj _ hf z) ?_
  change (Law.tensor (fun b => A.kernel b i.val)).atom z = _
  erw [Law.tensor_atom,Fintype.prod_bool,Law.prod_atom]

theorem edge_price (C : Code G (A.kernel true) L) (D : Code G (A.kernel false) R) :
    Channel.edges G.model A = G.volume * G.edgeMI L R := by
  refine Eq.trans ?_ (G.paint_sum (fun k => info (G.state k) (edgeRead L R k)))
  refine sum_congr rfl fun k _ => congrArg (G.paint.mass k * ·)
    (Eq.trans ?_ (C.pair_info D k))
  let V := (G.model.pairRequest k).toRequest
  have he := info_map (G.paint.prior k) (V.signal A)
    (fun x => (x true,x false)) (fun _ _ x y _ _ hh => by
      funext b
      cases b
      · exact congrArg Prod.snd hh
      · exact congrArg Prod.fst hh)
  dsimp only [V] at he
  erw [show (fun i => ((G.model.pairRequest k).signal A i).map (fun x => (x true,x false))) = _ from funext (fun i => G.pair_product k i A)] at he
  exact he.symm

theorem price (C : Code G (A.kernel true) L) (D : Code G (A.kernel false) R) :
    Channel.value G.model A = G.unit * G.totalMI L R := by
  erw [Channel.value,left_price D,right_price C,edge_price C D,stock,volume,totalMI]
  simp only [Frame.mass,Bool.false_eq_true,if_false]
  ring

variable (G)

def input (A : Channel.Pair G.paint) : Bool → Kernel (A.obs true ⊕ A.obs false)
  | true, i => (A.kernel true (G.tags.live i)).map (fun x => .leaf (.inl x))
  | false, i => (A.kernel false (G.tags.live i)).map (fun x => .leaf (.inr x))

def start (A : Channel.Pair G.paint) (b : Bool) :
    Code G (A.kernel b) (G.input A b) := by
  cases b
  · exact ⟨fun x => .leaf (.inr x),fun i => by rw [input,G.tags.live_val],
      fun _ _ _ _ _ _ _ h => Sum.inr.inj (Signal.leaf.inj h)⟩
  · exact ⟨fun x => .leaf (.inl x),fun i => by rw [input,G.tags.live_val],
      fun _ _ _ _ _ _ _ h => Sum.inl.inj (Signal.leaf.inj h)⟩

def iterCode (A : Channel.Pair G.paint) (n : ℕ) (b : Bool) :
    Code G (((Channel.step G.model)^[n] A).kernel b) (G.grow (G.input A) n b) := by
  induction n generalizing b with
  | zero => exact G.start A b
  | succ n ih =>
    erw [Function.iterate_succ_apply',grow]
    cases b
    · exact (ih true).step false
    · exact (ih false).step true

theorem expansion (A : Channel.Pair G.paint) (n m : ℕ) :
    Channel.value G.model (Channel.expand G.model n m A) = G.unit *
      G.totalMI (G.grow (G.input A) n true) (G.grow (G.input A) m false) :=
  price (G := G) (A := Channel.expand G.model n m A) (G.iterCode A n true) (G.iterCode A m false)

end Plant

end ThreeSat.Network
