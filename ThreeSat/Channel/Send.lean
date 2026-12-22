module
public import ThreeSat.Channel.Split
import all ThreeSat.Channel.Split
@[expose] public section


/-! Expand one side of the edge by one independent generation. The
new observation includes the public type and position of the receiving
socket and all the incoming observations on the other sockets. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

open ThreeSat.Explore
namespace ThreeSat.Channel

variable {T : Template} 

variable (T : Template) (K : Pair T.P)

abbrev Near (a : T.L.A) (j : ℕ) := (T.starRequest (T.L.skip a j)).toRequest
abbrev Output := Σ a : T.L.A, Σ j : ℕ, (Near T a j).Reading K

def order (y : T.L.X) (j : ℕ) : Law (Output T K) :=
  ((Near T (T.L.S.classOf y) j).signal K ⟨y,rfl⟩).map
    (fun x => ⟨_,j,x⟩)

def send (i : T.P.I) : Law (Output T K) :=
  (drawHead T.L i).bind (fun x => order T K x.1 x.2)

def guess (x : Output T K) : T.Msg :=
  (after (T.L.prior x.1) ((Near T x.1 x.2.1).signal K) x.2.2).map (T.tag x.1 x.2.1)

theorem order_eq (a : T.L.A) (j : ℕ) (y : T.L.Tuple a) :
    order T K y j = ((Near T a j).signal K y).map (fun x => ⟨a,j,x⟩) := by
  rcases y with ⟨y,rfl⟩
  rfl

theorem send_joint (k : T.P.K) (f : Output T K → T.P.I → ℝ) :
    T.P.mass k * (T.P.refLaw k).E (fun i => (send T K i).E (fun x => f x i)) =
      ∑ a, ∑ j ∈ T.L.all a, T.socketFee a j k *
        ((T.L.prior a).bind ((Near T a j).signal K)).E (fun x =>
          (guess T K ⟨a,j,x⟩).E (f ⟨a,j,x⟩)) := by
  simp only [send,Law.E_bind]
  rw [over_edge T.L k (fun i y j => (order T K y j).E (fun x => f x i))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ =>
    congrArg (T.socketFee a j k * ·) ?_
  simp_rw [order_eq,Law.E_map]
  exact disintegrate (T.L.prior a) ((Near T a j).signal K)
    (fun x y => f ⟨a,j,x⟩ (T.tag a j y))

theorem send_E (k : T.P.K) (f : Output T K → ℝ) :
    T.P.mass k * ((T.P.refLaw k).bind (send T K)).E f =
      ∑ a, ∑ j ∈ T.L.all a, T.socketFee a j k *
        ((T.L.prior a).bind ((Near T a j).signal K)).E (fun x => f ⟨a,j,x⟩) := by
  simpa only [Law.E_const] using! send_joint T K k (fun x _ => f x)

theorem post_send (k : T.P.K) :
    posterior (T.P.refLaw k) (send T K) =
      ((T.P.refLaw k).bind (send T K)).map (guess T K) := by
  apply posterior_of_guess
  intro f
  apply mul_left_cancel₀ (T.P.pos k).ne'
  rw [send_joint,send_E]

theorem update_send (k : T.P.K) (ψ : T.Test) :
    T.P.mass k * (posterior (T.P.refLaw k) (send T K)).E ψ.eval =
      T.need 0 k ψ K.messages := by
  rw [post_send,Law.E_map,send_E,Template.need]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j hj =>
    congrArg (T.socketFee a j k * ·) ?_
  rw [T.mix_zero hj]
  exact (Near T a j).update_obs K (T.tag a j) ψ.eval

end ThreeSat.Channel

