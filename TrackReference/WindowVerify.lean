module
public import TrackReference.WindowShift
import all TrackReference.WindowShift
@[expose] public section


namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Window TrackBatch
open ThreeSat.Cascade (Band)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def feeTest (L : List Stamp) :=
  decide (10^14 * (paid L : ℤ) ≤ 9*(Radar.S*D)^2)

structure Rows (b : Band) (X : Limit.Inputs) (xs T : List ℕ) (V : List ℤ) (r : ℕ)
    (L : List Stamp) : Prop where
  setup : Setup b X xs T V r
  rows : (List.range 166).map (registry xs T V b.pol) = L
  valid : L.all Stamp.ok = true

variable {b : Band} {X : Limit.Inputs} {xs T : List ℕ} {V : List ℤ} {r : ℕ} {L : List Stamp}

theorem Rows.len (H : Rows b X xs T V r L) : L.length = 166 := by
  simp [← H.rows]

theorem Rows.entry (H : Rows b X xs T V r L) (i : ℕ) (hi : i < 166) :
    kth L i = rowCode (sampleAt xs T V b.pol i) 91 0 := by
  rw [← H.rows,kth_range _ _ _ hi]
  rfl

theorem Rows.unpack (H : Rows b X xs T V r L)
    (i j : ℕ) (hi : i < 166) (hj : j < 91) :
    (sampleAt xs T V b.pol i j).ok = true ∧
    (sampleAt xs T V b.pol i j).u ≤ 2^55 ∧
    vMat L i j = (sampleAt xs T V b.pol i j).v ∧
    dMat L i j = (sampleAt xs T V b.pol i j).d ∧
    uMat L i j = (sampleAt xs T V b.pol i j).u := by
  have hh : i < L.length := by rwa [H.len]
  have h : (kth L i).ok = true := by
    rw [kth,List.getElem?_eq_getElem hh,Option.getD_some]
    exact List.all_eq_true.mp H.valid _ (List.getElem_mem hh)
  rw [H.entry i hi] at h
  rw [vMat,dMat,uMat,H.entry i hi]
  simpa only [Nat.zero_add] using row_ok _ _ _ h j hj

theorem Rows.as_grid (H : Rows b X xs T V r L) :
    GridOK (grid b X) (xMat xs) (vMat L) (dMat L) := by
  intro i hi j hj
  obtain ⟨_,_,hv,hd,_⟩ := H.unpack i j hi hj
  rw [hv,hd,sample_eq H.setup i j hi hj]

theorem Rows.as_bundle (H : Rows b X xs T V r L) (C : List Radix.Data)
    (hc : C = bundleList L) : BundleOK (shifts (grid b X) b) (lookupColumn C) := by
  refine bundle_eq L C _ H.len hc (fun i hi j hj => ?_)
  obtain ⟨hv,hu,_,_,he⟩ := H.unpack i j hi hj
  rw [he]
  exact ⟨hu,sample_first H.setup i j hi hj hv⟩

theorem Rows.fine (H : Rows b X xs T V r L) :
    Limit.fine left right (grid b X) = true := by
  refine List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr (fun j hj => ?_))
  have hi' : i < 166 := List.mem_range.mp hi
  have hj' : j < 91 := List.mem_range.mp hj
  exact sample_proper H.setup i j hi' hj' (H.unpack i j hi' hj').1

theorem Rows.charge (H : Rows b X xs T V r L)
    (i : ℕ) (hi : i < 166) :
    ((kth L i).fee : ℤ) = Radar.total right.size
      (fun j => (Roll.error (Phase.cell (shifts (grid b X) b) i j))^2) := by
  rw [H.entry i hi,row_fee,TrackMidpoint.total_list,show right.size = 91 from rfl]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [Nat.zero_add,sample_fee H.setup i j hi (List.mem_range.mp hj)]

theorem Rows.shift (H : Rows b X xs T V r L) (h : feeTest L = true) :
    Roll.shiftTest left right (shifts (grid b X) b) = true := by
  apply decide_eq_true
  rw [← pay_eq L left.size _ H.len H.charge]
  exact of_decide_eq_true h

theorem Rows.early (H : Rows b X xs T V r L)
    (hp : Cascade.params b = true)
    (hc : Midpoint.covers Radar.frontData Radar.rearData b.r b.s b.omitted = true)
    (hg : Limit.gasCheck b.h1 b.t b.gas = true)
    (hs : feeTest L = true) :
    ThreeSat.Window.early left right Radar.frontData Radar.rearData b
      (grid b X) (shifts (grid b X) b) = true := by
  rw [ThreeSat.Window.early,hp,hc,H.fine,hg,H.shift hs]
  rfl

end TrackReference.Windows
