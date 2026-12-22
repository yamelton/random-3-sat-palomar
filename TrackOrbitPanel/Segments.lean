module
public import TrackOrbitPanel.Transform
import all TrackOrbitPanel.Transform
public import TrackOrbitPanel.Products
import all TrackOrbitPanel.Products
@[expose] public section


/-! Compact description of the interpolation data, plus a pointwise proof
that interval interpolation agrees on the 64 coordinates. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (tab tab_get)
set_option maxHeartbeats 160000
set_option maxRecDepth 8192

structure Seg where
  l : ℕ
  u : ℕ
  p : ℕ
  a : ℕ
  b : ℕ
  den : ℕ
  c : R
  deriving Inhabited, Repr

def Seg.read (v : Seg) : Interp := ⟨v.l,v.u,v.p,v.a,v.b,v.den,v.c.asI⟩

def Seg.test (s : Seg) (v : Interp) : Bool :=
  decide (s.l<64 ∧ s.u<64 ∧ s.p<64 ∧ s.l=v.l ∧ s.u=v.u ∧ s.p=v.prior ∧
    s.a=v.fromLeft ∧ s.b=v.fromRight ∧ s.den=v.length ∧
    s.c.l.val=v.curvature.lo ∧ s.c.h.val=v.curvature.hi)

def Seg.Valid (s : Seg) : Prop := s.l<64 ∧ s.u<64 ∧ s.p<64
theorem Seg.test_eq {s : Seg} {v : Interp} (h : s.test v=true) : s.Valid ∧ s.read=v := by
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨hl,hu,hp,l,u,p,a,b,d,cl,ch⟩ := h
  refine ⟨⟨hl,hu,hp⟩,?_⟩
  simp only [read,R.asI,l,u,p,a,b,d,cl,ch]

structure Tables where
  order : ℕ → ℕ
  seg : ℕ → Seg

namespace Tables

def test (t : Tables) (os : Array ℕ) (segs : Array Interp) : Bool :=
  decide (os.size = 64 ∧ segs.size = 256) &&
  all 64 (fun i => Nat.beq (t.order i) os[i]!) &&
  all 256 (fun i => (t.seg i).test segs[i]!)

structure Exact (t : Tables) : Prop where
  size : orders.size = 64
  order : ∀ i<64,t.order i=orders[i]!
  segs : ∀ i<256,(t.seg i).Valid ∧ (t.seg i).read = segments[i]!

theorem checked {t : Tables} (h : t.test orders segments=true) : t.Exact := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,all_iff] at h
  exact ⟨h.1.1.1,fun i hi => Nat.eq_of_beq_eq_true (h.1.2 i hi),
    fun i hi => Seg.test_eq (h.2 i hi)⟩

theorem Exact.orders_eq {t : Tables} (h : t.Exact) : orders=tab t.order 64 :=
  tab_ext h.size (fun i hi => (h.order i hi).symm)

end Tables

abbrev Vec := ℕ → R
def box (x : Vec) : ThreeBox.Box := tab (fun j => (x j).asI) 64

def big := Z.pos (Nat.pow 2 384)
@[simp] theorem big_eq : big.val=unit := by decide

def interp (x : Vec) (v : Seg) : R :=
  bif Nat.beq v.l v.u then x v.l else
    let a := (((x v.l).scale v.a).add ((x v.u).scale v.b)).over v.den
    let err := v.c.mul (x v.p).top
    bif err.good then (a.add ⟨err.h.neg,Z.pos 0⟩).clamp (Z.pos 0) big else R.bad

theorem interp_eq (x : Vec) {v : Seg} (h : v.Valid) :
    (interp x v).asI = interpolated (box x) v.read := by
  obtain ⟨l,u,p⟩ := h
  have hh (a : R) : a.h.val = a.asI.hi := rfl
  simp only [interp,interpolated,box,Seg.read,Bool.cond_eq_ite,Nat.beq_eq,tab_get _ l,
    tab_get _ u,tab_get _ p,R.good_eq,R.mul_eq,R.top_eq]
  split
  · rfl
  · split
    · simp only [R.clamp_eq,R.add_eq,R.over_eq,R.scale_eq,R.asI_mk,Z.val_neg,Z.val_pos,
        Nat.cast_zero,big_eq,hh,R.mul_eq,R.top_eq]
    · exact R.asI_bad

end OrbitPanel
