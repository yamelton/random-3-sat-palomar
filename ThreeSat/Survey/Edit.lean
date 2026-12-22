module
public import ThreeSat.Survey.Adjust
import all ThreeSat.Survey.Adjust
@[expose] public section


/-! A correction is applied only on the variable side. Each new
socket has exactly the desired marginal. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

structure Lift where
  kernel : Bool → Rate → Law Rate
  exact_cl : ∀ t, kernel false t = Law.pure t

def raw (b : Bool) (v : Focus) (p : Rates) := edge b (send b v p) (p v.root)

namespace Lift
variable (L : Lift)

def target (b : Bool) (v : Focus) (p : Rates) :=
  (L.kernel b (send b v p)).bind fun t => edge b t (p v.root)

def change (b : Bool) (a : Board) (p : Rates) (c : Configuration) :=
  Law.batch a.ports fun i => adjust (raw b ⟨a,i⟩ p) (L.target b ⟨a,i⟩ p) (c i)

def edit (b : Bool) (a : Board) (p : Rates) :=
  if b then (tuple b a p).bind (L.change b a p) else tuple b a p

def bill (b : Bool) (v : Focus) (p : Rates) := (raw b v p).tv (L.target b v p)

theorem target_cl (v : Focus) (p : Rates) : L.target false v p = raw false v p := by
  rw [target,L.exact_cl]; rfl

theorem edit_at {b : Bool} {v : Focus} (hv : Ready b v) (p : Rates) :
    (L.edit b v.board p).map (fun c => c v.root) = L.target b v p := by
  cases b
  · rw [L.target_cl]
    exact tuple_at hv p
  apply Law.ext
  intro f
  simp only [edit,if_true,Law.E_map,Law.E_bind,change,Law.batch_choose _ hv.fits]
  have he : (tuple true v.board p).map (fun c => c v.root) = raw true v p := tuple_at hv p
  exact congrArg (fun Q => Law.E Q f)
    (show ((tuple true v.board p).map (fun c => c v.root)).bind
      (adjust (raw true v p) (L.target true v p)) = L.target true v p by rw [he,adjust_target])

theorem edit_safe {a : Board} (ha : Good false a) (p : Rates)
    {c : Configuration} (hc : 0 < (L.edit false a p).atom c) : ∃ i ∈ a.ports, c i ≠ .A :=
  tuple_safe ha p hc

theorem edit_error {b : Bool} {a : Board} (ha : Good b a) (p : Rates) :
    (tuple b a p).tv (L.edit b a p) ≤ ∑ i ∈ a.ports, L.bill b ⟨a,i⟩ p := by
  cases b
  · rw [edit,if_neg (by decide),Law.tv_self]
    exact sum_nonneg fun _ _ => (Law.tv_range _ _).1
  let P := tuple true a p
  change P.tv (P.bind (L.change true a p)) ≤ _
  refine (P.tv_kernel Law.pure (L.change true a p)).trans ?_
  let f (i : ℕ) (s : State) :=
    (Law.pure s).tv (adjust (raw true ⟨a,i⟩ p) (L.target true ⟨a,i⟩ p) s)
  refine le_trans (b := P.E (fun c => ∑ i ∈ a.ports, f i (c i))) ?_ ?_
  · apply Law.E_mono_pos
    intro c hc
    obtain ⟨x,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
    have hh : Law.Padded a.ports (emit true a x) := Law.padded_trim _ _
    have ht := Law.batch_tv (s := a.ports) (fun i => Law.pure (emit true a x i))
      (fun i => adjust (raw true ⟨a,i⟩ p) (L.target true ⟨a,i⟩ p) (emit true a x i))
    rw [Law.batch_const,hh.trim_eq] at ht
    exact ht
  · rw [Law.E_sum]
    refine sum_le_sum fun i hi => ?_
    have ht : P.map (fun c => c i) = raw true ⟨a,i⟩ p := tuple_at (v := ⟨a,i⟩) ⟨hi,ha⟩ p
    change (P.map (fun c => c i)).E (f i) ≤ _
    rw [ht]
    exact adjust_cost _ _

theorem bill_le (b : Bool) (v : Focus) (p : Rates) :
    L.bill b v p ≤ (L.kernel b (send b v p)).E
      (fun t => (raw b v p).tv (edge b t (p v.root))) := by
  have he := (L.kernel b (send b v p)).tv_kernel (fun _ => raw b v p)
    (fun t => edge b t (p v.root))
  have hh : (L.kernel b (send b v p)).bind (fun _ => raw b v p) = raw b v p :=
    Law.ext fun _ => Law.E_const _ _
  rw [hh] at he
  exact he

end Lift
end ThreeSat.Survey

