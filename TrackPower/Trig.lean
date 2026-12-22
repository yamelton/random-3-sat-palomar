module
public import TrackPower.Complex
import all TrackPower.Complex
public import TrackPower.Signal
import all TrackPower.Signal
public import TrackPower.Matrix
import all TrackPower.Matrix
@[expose] public section


/-! Real and complex tables for the charge bound. Each cell has the
exact midpoint used by the original evaluator, and an independently
checked error budget. -/
namespace TrackPower.Signal
open ThreeSat Packet Radar Enclosure TrackMidpoint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def word (c : ℕ) (x : B) := Nat.sub (Nat.add (c*d) x.c.p) x.c.n
def sized (c limit : ℕ) (x : B) :=
  Nat.ble x.c.n (Nat.add (c*d) x.c.p) &&
    Nat.ble (word c x) (limit*d) && Nat.ble x.e (2^115)

theorem sized_spec {c limit : ℕ} {x : B} (h : sized c limit x = true) :
    x.val.mid + c*D = (word c x : ℤ) ∧ (word c x : ℤ) ≤ limit*D ∧
    0 ≤ x.val.err ∧ x.val.err ≤ 2^115 := by
  simp only [sized,Bool.and_eq_true,Nat.ble_eq] at h
  refine ⟨?_,?_,Int.natCast_nonneg _,?_⟩
  · have he : x.c.n ≤ c*d + x.c.p := h.1.1
    change x.c.val + c*D = ((c*d+x.c.p-x.c.n : ℕ) : ℤ)
    rw [Int.natCast_sub he, Int.natCast_add,Int.natCast_mul,cast_d,TrackStability.Z.val]
    ring
  · simpa only [Int.natCast_mul,cast_d] using Int.ofNat_le.mpr h.1.2
  · simpa only [Int.natCast_pow,Nat.cast_ofNat,B.val] using Int.ofNat_le.mpr h.2

theorem positive {k : ℕ} {x : B} (h : sized 0 k x = true) :
    Charge.Positive x.val (word 0 x) k := by
  have he := sized_spec h
  exact ⟨by simpa using he.1,he.2⟩

theorem phase_cell {x : B} (h : sized 2 4 x = true) :
    Charge.Phase x.val (word 2 x) := by
  simpa only [Charge.Phase,Nat.cast_ofNat] using sized_spec h

def stem (w : B) := (w.neg.div 2).evalExp
def seed (w : B) := (C.mk B.zero (w.neg.div 28)).evalExp
def anchor (a : Bool) (w : B) := if a then ex w else B.zero

theorem val_stem (w : B) : (stem w).val = ((-w.val).div 2).evalExp := by simp [stem]
theorem val_seed (w : B) :
    (seed w).val = (CBox.mk 0 ((-w.val).div 28)).evalExp := by
  rw [seed,C.val_evalExp]
  have h : (C.mk B.zero (w.neg.div 28)).val = CBox.mk 0 ((-w.val).div 28) := by
    simp [C.val]
  rw [h]
theorem val_anchor (a : Bool) (w : B) :
    (anchor a w).val = Charge.baseValue a w.val := by cases a <;> simp [anchor,ex,Charge.baseValue]

abbrev Rays := ℕ → ℕ → List Q
abbrev Phases := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List C

def level (a : Bool) (i : ℕ) := if a then i+1 else i+3
def rays (a : Bool) (m e : ℕ) :=
  (List.range 41).map fun i => Moment.rise ⟨m,e⟩ (level a i)
def phases (p n e q r s : ℕ) :=
  let z := C.mk ⟨⟨p,n⟩,e⟩ ⟨⟨q,r⟩,s⟩
  (List.range 183).map fun j => z.pow (2*j+1)
def illum (f : Rays) (w : B) :=
  let u := Q.take (stem w) false
  f u.m u.e
def rotate (g : Phases) (w : B) :=
  let v := seed w
  g v.re.c.p v.re.c.n v.re.e v.im.c.p v.im.c.n v.im.e

def reals (u : List Q) (j : ℕ) := (u.map Q.m).getD j 0
def re (u : List C) (j : ℕ) := (u.map (fun x => word 2 x.re)).getD j 0
def im (u : List C) (j : ℕ) := (u.map (fun x => word 2 x.im)).getD j 0

def rayFits (x : Q) := Nat.ble x.m (32*d) && Nat.ble x.e (2^115)
def phaseFits (x : C) := sized 2 4 x.re && sized 2 4 x.im

theorem good_ray (x : Q) (h : rayFits x = true) :
    Charge.Positive (Moment.asBox x) x.m 32 := by
  simp only [rayFits,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨rfl,by simpa using Int.ofNat_le.mpr h.1,Int.natCast_nonneg _,
    by simpa [Moment.asBox] using Int.ofNat_le.mpr h.2⟩

theorem rays_real (a : Bool) (f : Rays) (w : B) (hf : f = rays a)
    (h : Q.agrees (stem w) false = true) (hr : (illum f w).all rayFits = true)
    (j : ℕ) (hj : j < 41) :
    Charge.Positive (Radar.get (expo a w.val) j) (reals (illum f w) j) 32 := by
  subst f
  let u := Q.take (stem w) false
  have he : Moment.asBox u = ((-w.val).div 2).evalExp := by
    rw [← Moment.as_into,Q.val_take _ false h,val_stem]
  have hl : level a j < 2^62 := by unfold level;split <;> omega
  have hm : Moment.rise u (level a j) ∈ illum (rays a) w := by
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have hv := good_ray _ (List.all_eq_true.mp hr _ hm)
  rw [Moment.as_rise _ _ hl,he] at hv
  have he' : reals (illum (rays a) w) j = (Moment.rise u (level a j)).m := by
    simp [reals,illum,rays,List.getD_eq_getElem?_getD,hj,u]
  rw [he',expo,Moment.grev _ _ _ hj]
  exact hv

theorem phases_real (g : Phases) (w : B) (hg : g = phases)
    (hp : (rotate g w).all phaseFits = true) (j : ℕ) (hj : j < 183) :
    Charge.Phase (Radar.get (phase w.val) j).re (re (rotate g w) j) ∧
    Charge.Phase (Radar.get (phase w.val) j).im (im (rotate g w) j) := by
  subst g
  let u := (seed w).pow (2*j+1)
  have he : u.val = Radar.get (phase w.val) j := by
    rw [phase,Moment.grev _ _ _ hj]
    exact (C.val_pow _ _ (by omega)).trans (by rw [val_seed])
  have hm : u ∈ rotate phases w := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have h := List.all_eq_true.mp hp _ hm
  rw [phaseFits,Bool.and_eq_true] at h
  have hr : re (rotate phases w) j = word 2 u.re := by
    simp [re,rotate,phases,List.getD_eq_getElem?_getD,hj,u]
  have hi : im (rotate phases w) j = word 2 u.im := by
    simp [im,rotate,phases,List.getD_eq_getElem?_getD,hj,u]
  rw [hr,hi,← he]
  exact ⟨phase_cell h.1,phase_cell h.2⟩

end TrackPower.Signal
