module
public import ThreeSat.Network.Rebuild
import all ThreeSat.Network.Rebuild
@[expose] public section


/-! Passing from the conditional mutual information on each template
class to the corresponding expectation over the branching process. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Explore
variable {M O : Type} {G : Plant} {L : G.I → Law O} {K : Kernel M}

namespace Code
variable (C : Code G L K)

def sound {L : G.I → Law O} (b : Bool) (a : G.A b) (y : (G.face b).Tuple a) :=
  Law.tensor (fun j : a.val.1.ports => L (G.port y.val j))

theorem sound_eq (b : Bool) (a : G.A b) (y : (G.face b).Tuple a) :
    (sound (L := L) b a y).map (C.pad a.val.1.ports) =
      G.starRead b K a.val (G.readTuple y) := by
  have he : y.val.val.1 = a.val := congrArg (fun t : G.A b => t.val) y.property
  have hs : a.val.1.ports ⊆ y.val.val.1.1.ports := by rw [he]
  refine (C.compatible y.val hs).trans (Law.batch_congr fun j _ => ?_)
  rw [G.tuple_val]
  rfl

include C in
theorem sound_info (b : Bool) (a : G.A b) :
    info ((G.face b).prior a) (sound (L := L) b a) =
      info (G.colour b a) (G.starRead b K a) := by
  rw [← G.star_prior a,info_restrict]
  have he : (fun y => G.starRead b K a.val (G.readTuple (a := a) y)) =
      fun y => (sound (L := L) b a y).map (C.pad a.val.1.ports) :=
    funext fun y => (C.sound_eq b a y).symm
  rw [he,info_map]
  intro y z
  have hy : y.val.val.1 = a.val := congrArg (fun t : G.A b => t.val) y.property
  have hz : z.val.val.1 = a.val := congrArg (fun t : G.A b => t.val) z.property
  exact C.pad_inj y.val z.val (by rw [hy]) (hy.trans hz.symm)


variable {N : Type} {R : G.I → Law N} {J : Kernel M} (D : Code G R J)

include C D in
theorem pair_info (k : G.K) :
    info (G.paint.prior k) (fun i => (L i.val).prod (R i.val)) =
      info (G.state k) (Plant.edgeRead K J k) := by
  rw [← G.edge_prior k,info_restrict]
  let f := Prod.map C.word D.word
  have he (i : G.paint.Colour k) : Plant.edgeRead K J k.val (G.readColour i) =
      ((L i.val).prod (R i.val)).map f := by
    unfold Plant.edgeRead
    erw [← G.colour_val,← C.channel,← D.channel]
    rfl
  simp_rw [he]
  symm
  refine info_map _ _ _ ?_
  rintro i j ⟨x,u⟩ ⟨y,v⟩ hi hj he'
  have ht : i.val.val.1 = j.val.val.1 := by rw [G.colour_val,G.colour_val]
  obtain ⟨hx,hu⟩ := (Law.prod_pos _ _ _).mp hi
  obtain ⟨hy,hv⟩ := (Law.prod_pos _ _ _).mp hj
  exact Prod.ext (C.separate _ _ ht _ _ hx hy (congrArg Prod.fst he'))
    (D.separate _ _ ht _ _ hu hv (congrArg Prod.snd he'))

end Code

end ThreeSat.Network

