module
public import TrackGrams.Frame
import all TrackGrams.Frame
public import TrackGrams.OptionSweep
import all TrackGrams.OptionSweep
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem ibox_eq {a b : I} (h : a.lo=b.lo) (g : a.hi=b.hi) : a=b := by
  cases a; cases b
  simp_all

def Frame.sigma (r : Frame) : I := ⟨r.sLo,r.sHi⟩
def Frame.tau (r : Frame) : I := ⟨r.tLo,r.tHi⟩
def Frame.rate (r : Frame) : I := ⟨r.rLo,r.rHi⟩
def Frame.meshError (r : Frame) : I := point r.error
def Frame.coords (r : Frame) : Box := row (fun i => point (digit r.active i)) r.dim

structure Conforms (u : Task) (r : Frame) (c : SpectralInput) : Prop where
  caps : u.caps=some c
  coords : u.active=some r.coords
  sigma : u.sigma=r.sigma
  tau : u.tau=r.tau
  rate : u.rate=r.rate
  capsOK : r.capsOK c=true
  guard : pos r.tau=true ∧ below r.tau r.sigma=true ∧ pos r.rate=true

theorem point_ok (x : ℤ) : ok (point x)=true := decide_eq_true le_rfl

theorem Frame.coords_size (r : Frame) : r.coords.size=r.dim := row_size _ _

theorem Frame.coords_get (r : Frame) {i : ℕ} (h : i < r.dim) :
    r.coords[i]! =(point (digit r.active i)) := row_get _ h

theorem Frame.active_eq {r : Frame} {a : Box} (h : r.activeOK a=true) : a=r.coords := by
  obtain ⟨hs,v⟩ := Bool.and_eq_true_iff.mp h
  have E : a.size=r.dim := of_decide_eq_true hs
  refine arr_eq (E.trans r.coords_size.symm) ?_
  intro i hi
  have H := of_decide_eq_true (List.all_eq_true.mp v i (List.mem_range.mpr (hi.trans_eq E)))
  rw [r.coords_get (hi.trans_eq E)]
  exact ibox_eq H.1 H.2

theorem Frame.caps_get {r : Frame} {c : SpectralInput} (h : r.capsOK c=true)
    {i : ℕ} (hi : i < 256) :
    c.upper[i]! = (digit r.high i:Int) ∧ c.lower[i]! = (digit r.low i:Int) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (List.mem_range.mpr hi))

theorem Frame.caps_end {r : Frame} {c : SpectralInput} (h : r.capsOK c=true) :
    c.tail=(r.tail:Int) ∧ c.meshError=r.meshError := by
  obtain ⟨a,b,d⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact ⟨a,ibox_eq b d⟩

theorem frame_accept {u : Task} {r : Frame} (h : frameAccept u r=true) :
    ∃ c, Conforms u r c := by
  unfold frameAccept at h
  split at h
  · rename_i c a E F
    obtain ⟨t,s⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp s
    obtain ⟨s₁,s₂,t₁,t₂,r₁,r₂⟩ := of_decide_eq_true b
    have S : u.sigma = r.sigma := ibox_eq s₁ s₂
    have T : u.tau = r.tau := ibox_eq t₁ t₂
    have R : u.rate = r.rate := ibox_eq r₁ r₂
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp t
    rw [Frame.active_eq q] at F
    refine ⟨c,E,F,S,T,R,p,?_⟩
    simp only [Task.guard,R,T,S,Bool.and_eq_true] at g
    exact ⟨g.1.1,g.1.2,g.2⟩
  · contradiction

end TrackGrams
