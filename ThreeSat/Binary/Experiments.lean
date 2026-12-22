module
public import ThreeSat.Binary.Reveal
import all ThreeSat.Binary.Reveal
@[expose] public section


/-! The clause update of a tied variable signal is exactly a
conjunction experiment with an observable extension. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

instance : Inhabited Inside := ⟨⟨default,default,default⟩⟩
variable {M : Type}

def encode (z : Inside × Row (Signal M)) := Signal.node z.1.v z.1.t z.2

namespace Construction
open ThreeSat.Path
variable (S : Scheme) (n : ℕ)

variable (L : Message M)

def primary (x : Hist) : Box (Signal M) :=
  ⟨S.estimate true n x,fun b => if b then L x .A else L x .B⟩
def experiments := (S.history true n).map (primary S n L)
def combined (u : Inside) := group u.v.rest (fun i => primary S n L (u.t i))

theorem base_rate : (experiments S n L).map Box.x = believed S n true := rfl

theorem top {L : Message M} (h : Tied L) (x : Hist) (s : State) :
    L x s = (primary S n L x).K (Survey.incoming false s) := by
  cases s
  · rfl
  · rfl
  · exact h x

theorem combined_rate {x : Hist} {u : Inside} (hu : 0 < (S.estimated n false x).atom u) :
    (combined S n L u).x = number false u := by
  obtain ⟨v,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hu
  rfl

theorem node_injective {x : Hist} (u v : Inside) (z w : Row (Signal M))
    (hu : 0 < (S.estimated n false x).atom u) (hv : 0 < (S.estimated n false x).atom v)
    (h : encode (u,z) = encode (v,w)) : (u,z) = (v,w) := by
  obtain ⟨⟨a,t,p⟩,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hu
  obtain ⟨⟨b,t',q⟩,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hv
  change Signal.node a t z = Signal.node b t' w at h
  obtain ⟨rfl,rfl,rfl⟩ := Signal.node.inj h
  rfl

theorem cl_in {L : Message M} (h : Tied L) (v : Focus) (t : Row Hist)
    (ht : Law.Padded v.rest t) (s : State) (x : Bits) :
    inbox L (Survey.pos false v t s x) =
    (output v.rest (fun i => primary S n L (t i)) x).map (Signal.node v t) := by
  change (Law.batch v.rest (fun j => L (t j) (patch false v s x j))).map
    (Signal.node v (Law.trim v.rest t)) = _
  rw [ht.trim_eq,output]
  apply congrArg (fun P => Law.map P (Signal.node v t))
  apply Law.batch_congr
  intro i hi
  rw [top S n h]
  have he : Survey.incoming false (patch false v s x i) = x i := by
    change Survey.incoming false (emit false v.board (plug v _ x) i) = x i
    rw [emit_into (mem_of_mem_erase hi),plug,Function.update_of_ne (Focus.other hi)]
  rw [he]

theorem cl_step {L : Message M} (h : Tied L) {x : Hist} {u : Inside}
    (hu : 0 < (S.estimated n false x).atom u) (s : State) :
    (step false u s).bind (inbox L) =
    ((combined S n L u).K (Survey.incoming true s)).map (Signal.node u.v u.t) := by
  obtain ⟨v,hv,rfl⟩ := (Law.atom_map_pos _ _ _).mp hu
  have ht := (S.arrival_pos (S.inside_pos hv)).2.1
  apply Law.ext
  intro f
  change (trials false v.v (S.guess true n v.t) (outgoing false s)).E
    (fun z => (inbox L (Survey.pos false v.v v.t s z)).E f) = _
  simp_rw [cl_in S n h v.v v.t ht]
  rfl

theorem advance {L : Message M} (h : Tied L) (x : Hist) (s : State) :
    Plant.advance false (S.H n) L x s =
    ((S.estimated n false x).joint (fun u =>
      (combined S n L u).K (Survey.incoming true s))).map encode := by
  apply Law.ext
  intro f
  simp only [Plant.advance,Scheme.H,advice,Law.E_bind,Law.E_map,Law.E_joint]
  refine Law.E_congr_pos (S.estimated n false x) fun u hu => ?_
  exact congrArg (fun P => Law.E P f) (cl_step S n h hu s)

theorem combined_dist :
    ((S.history false n).bind (S.estimated n false)).map (combined S n L) =
      conjunction S.toFrame (experiments S n L) := by
  apply Law.ext
  intro f
  rw [Law.E_map,Law.E_bind,estimated_mean]
  rw [conjunction,experiments,Law.E_bind]
  apply Law.E_congr
  intro v
  rw [Law.E_map]
  exact iid_local v.rest _ (primary S n L) (fun u => f (group v.rest u)) (by
    intro u w hw
    apply congrArg f
    have hu : product v.rest (rate u) = product v.rest (rate w) :=
      send_congr (v := v) (p := rate u) (q := rate w)
        (fun i hi => by rw [rate,hw i hi]; rfl) false
    have hb : base v.rest u = base v.rest w := by
      unfold base bits
      apply Law.batch_congr
      intro i hi
      simp only [Survey.val,rate,hw i hi]
    have hk : output v.rest u = output v.rest w := by
      funext z; unfold output
      apply Law.batch_congr
      intro i hi
      rw [hw i hi]
    unfold group selected
    rw [hb,hk,hu])

end Construction
end ThreeSat.Binary
