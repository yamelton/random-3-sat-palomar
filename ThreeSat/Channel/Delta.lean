module
public import ThreeSat.Channel.Incidence
import all ThreeSat.Channel.Incidence
@[expose] public section


/-! The mutual information representation of the Bethe cost.
Individual likelihood terms occur once at each end and cancel. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 


def stars (T : Template) (K : Pair T.P) :=
  ∑ a, T.L.mass a * (T.starRequest (T.L.full a)).info K

def edges (T : Template) (K : Pair T.P) :=
  ∑ k, T.P.mass k * (T.pairRequest k).info K

def contribution {P : Palette} (K : Pair P) (b : Bool) (i : P.I) :=
  (K.kernel b i).KL (K.marginal b (P.f i))

def flow {P : Palette} (K : Pair P) (b : Bool) :=
  ∑ i, P.e i * contribution K b i

theorem stars_info (T : Template) (K : Pair T.P) :
    (∑ a, T.L.mass a * (T.starRequest (T.L.full a)).score K.messages) +
      stars T K = flow K false := by
  rw [stars,← sum_add_distrib,flow,← signs T.L]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add,Template.Request.score_info]
  refine congrArg (T.L.mass a * ·) (Law.E_congr (T.L.prior a) fun y => ?_)
  refine sum_congr rfl fun j _ => ?_
  unfold contribution
  rw [← (T.starRequest (T.L.full a)).correct y j]
  rfl

theorem edge_info (T : Template) (K : Pair T.P) :
    (∑ k, T.P.mass k * (T.pairRequest k).score K.messages) +
      edges T K = flow K false + flow K true := by
  rw [edges,← sum_add_distrib,flow,flow,← sum_add_distrib]
  simp_rw [← mul_add]
  rw [← over_colours T.P (fun i => contribution K false i + contribution K true i)]
  refine sum_congr rfl fun k _ => ?_
  rw [Template.Request.score_info]
  refine congrArg (T.P.mass k * ·) (Law.E_congr (T.P.prior k) fun i => ?_)
  simp only [Fintype.sum_bool,contribution,i.property,Template.pairRequest]
  ring

def value (T : Template) (K : Pair T.P) :=
  edges T K - stars T K - stars T.flip K.reverse

theorem delta (T : Template) (K : Pair T.P) : T.delta K.messages = value T K := by
  rw [T.delta_eq,value,← Pair.reverse_messages]
  have hs := stars_info T.flip K.reverse
  change (∑ a, T.R.mass a * (T.flip.starRequest (T.R.full a)).score K.reverse.messages) +
    stars T.flip K.reverse = flow K true at hs
  linarith only [hs, stars_info T K, edge_info T K]

end ThreeSat.Channel
