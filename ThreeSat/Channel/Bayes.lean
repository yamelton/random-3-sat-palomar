module
public import ThreeSat.Channel.Score
import all ThreeSat.Channel.Score
@[expose] public section


/-! A channel has a possibly different observation type in each
orientation. The palette and the prior on each fibre are fixed. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 


variable {I A : Type}

def posterior (ν : Law I) (K : I → Law A) := (ν.bind K).map (after ν K)
def decoder (Q : Law (Law I)) : I → Law (Law I) := after Q id

theorem bayes (ν : Law I) (K : I → Law A) (a : A) (i : I) :
    (ν.bind K).atom a * (after ν K a).atom i = ν.atom i * (K i).atom a := by
  refine (after_eq ν K a (fun j => ind (j = i))).trans ?_
  rw [← ν.indicator i (fun j => (K j).atom a)]
  exact ν.E_congr fun j => mul_comm _ _

theorem swap_bayes (ν : Law I) (K : I → Law A) :
    (ν.bind K).joint (after ν K) = (ν.joint K).map Prod.swap := by
  apply Law.atom_ext
  rintro ⟨a,i⟩
  rw [Law.joint_atom,bayes]
  rw [joint_dummy (ν.joint K) i a,Law.joint_atom]
where
  joint_dummy (P : Law (I × A)) (i : I) (a : A) :
      (P.map Prod.swap).atom (a,i) = P.atom (i,a) :=
    P.atom_inj Prod.swap_injective (i,a)

theorem bary_posterior (ν : Law I) (K : I → Law A) :
    (posterior ν K).bind id = ν := by
  have he := congrArg (fun P : Law (A × I) => P.map Prod.snd) (swap_bayes ν K)
  dsimp only at he
  rw [Law.map_map] at he
  exact he.trans (ν.joint_fst _)

theorem close_decoder (Q : Law (Law I)) (ν : Law I) :
    let K := decoder Q
    Q.tv (ν.bind K) + Q.E (fun q => q.tv (after ν K q)) ≤ 3 * (Q.bind id).tv ν := by
  intro K
  have hh : (Q.joint id).tv ((ν.bind K).joint (after ν K)) ≤ (Q.bind id).tv ν := by
    rw [swap_bayes,← Law.tv_joint_base _ _ K]
    refine le_trans ?_ (Law.tv_map _ _ Prod.swap)
    have he : ((Q.bind id).joint K).map Prod.swap = Q.joint id := by
      unfold K decoder
      rw [swap_bayes,Law.map_map]
      rfl
    rw [he]
  have ha := Q.tv_posterior (ν.bind K) id (after ν K)
  have hb := (Q.joint id).tv_map ((ν.bind K).joint (after ν K)) Prod.fst
  rw [Law.joint_fst,Law.joint_fst] at hb
  exact (add_le_add hb ha).trans (by linarith only [hh])

structure Pair (P : Palette) where
  obs : Bool → Type
  kernel : (b : Bool) → P.I → Law (obs b)

namespace Pair
variable {P : Palette} (K : Pair P)
def reverse : Pair P where
  obs b := K.obs (!b)
  kernel b := K.kernel (!b)
def marginal (b : Bool) (k : P.K) := (P.refLaw k).bind (K.kernel b)
def guess (b : Bool) (k : P.K) := after (P.refLaw k) (K.kernel b)
def messages (u : Bool × P.K) := posterior (P.refLaw u.2) (K.kernel u.1)

theorem atom {b : Bool} {k : P.K} (i : P.I) (hi : P.f i = k) (a : K.obs b) :
    (K.marginal b k).atom a * (K.guess b k a).atom i * P.inverse i =
      (K.kernel b i).atom a := by
  rw [marginal,guess,bayes,Palette.refAtom,ind_true hi,one_mul,Palette.inverse,hi]
  have he := (P.active i).1
  have hp := P.pos k
  field_simp

theorem normalized (K : Pair T.P) (u : T.Kind) :
    T.bary K.messages u = T.P.refLaw u.2 := bary_posterior _ _

theorem reverse_messages (K : Pair T.P) :
    K.reverse.messages = T.reverseArray K.messages := rfl

end Pair
end ThreeSat.Channel
