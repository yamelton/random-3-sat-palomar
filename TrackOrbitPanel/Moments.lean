module
public import TrackOrbitPanel.Segments
import all TrackOrbitPanel.Segments
public import TrackOrbitPanel.Exp
import all TrackOrbitPanel.Exp
@[expose] public section


/-! Initial moment computation and rate endpoints. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (tab tab_get)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Moment where
  pass : Bool
  lo : R
  pow : R

def moments (t : Tables) (x : Vec) (m n : ℕ) : Moment :=
  iter n ⟨true,R.zero,R.zero⟩ fun j s =>
    let w := interp x (t.seg j)
    ⟨s.pass && w.good && w.l.ge0,s.lo.add w.bottom,
      bif Nat.ble 1 j then s.pow.add (w.top.pow m) else s.pow⟩

theorem moments_eq {t : Tables} (ht : t.Exact) (x : Vec) {m n : ℕ}
    (hm : 0< m) (hs : m≤3) (hn : n≤256) (h : (moments t x m n).pass=true) :
    orbitPrefix (box x) m n = some ((moments t x m n).lo.asI,(moments t x m n).pow.asI) := by
  induction n with
  | zero => simp [orbitPrefix,moments,iter_zero]
  | succ n ih =>
    let w := interp x (t.seg n)
    let s := moments t x m n
    change (s.pass && w.good && w.l.ge0)=true at h
    obtain ⟨hv,he⟩ := ht.segs n hn
    simp only [Bool.and_eq_true,Z.ge0_true,R.good_eq] at h
    have old := ih (by omega) h.1.1
    have iw : interpolated (box x) segments[n]! = w.asI := by
      rw [← he]
      exact (interp_eq x hv).symm
    rw [orbitPrefix,old]
    have gw : (ok w.asI && decide (0≤w.asI.lo))=true :=
      Bool.and_eq_true_iff.mpr ⟨h.1.2,decide_eq_true h.2⟩
    change _ = some ((s.lo.add w.bottom).asI,
      (bif Nat.ble 1 n then s.pow.add (w.top.pow m) else s.pow).asI)
    simp only [Option.bind_eq_bind,Option.bind_some,iw,gw,Bool.cond_eq_ite,Nat.ble_eq,
      show 1≤n ↔ n>0 by omega,R.add_eq,R.bottom_eq]
    split <;> (try simp only [R.add_eq,R.top_eq,R.pow_eq _ hm hs]) <;> rfl

def ratio (a b : ℕ) := (R.one.scale a).over b
theorem ratio_eq (a b : ℕ) : (ratio a b).asI=rat a b := by
  rw [ratio,R.over_eq,R.scale_eq,R.asI_one]
  have ui : ok one=true := by decide
  have si : ok (scale one a)=true := by
    simp [scale,ui,ok,one,whole]
  simp only [overNat,si,Bool.true_and,decide_eq_true_eq,rat,Int.natCast_pos]
  simp only [scale,ui,↓reduceIte]
  simp only [one,whole,one_mul,mul_comm unit]

def caps (k : ℕ) := bif Nat.beq k 3 then ratio 14 3 else R.one.scale 5
theorem caps_eq (k : ℕ) : (caps k).asI = inverseCap k := by
  simp only [caps,inverseCap,Bool.cond_eq_ite,Nat.beq_eq]
  split
  · rw [ratio_eq]; rfl
  · rw [R.scale_eq,R.asI_one]
    rfl

theorem five_eq : (R.one.scale 5).asI = whole 5 := by rw [R.scale_eq,R.asI_one]; rfl

def pair (a b : R) : R := bif a.good && b.good then ⟨a.l,b.h⟩ else R.bad
theorem pair_eq (a b : R) : (pair a b).asI=endpoints a.asI b.asI := by
  simp only [pair,endpoints,Bool.cond_eq_ite,R.good_eq]
  split
  · rfl
  · exact R.asI_bad

def rate (k i : ℕ) :=
  let v := fun j => ratio (TrackPanels.num k j) (TrackPanels.dens k)
  (pair (v i) (v (Nat.add i 1))).scale k

theorem rate_eq (k i : ℕ) : (rate k i).asI =
    scale (endpoints (TrackPanels.domain k i).left (TrackPanels.domain k i).right) k := by
  simp only [rate,R.scale_eq,pair_eq,ratio_eq]
  rfl

end OrbitPanel


