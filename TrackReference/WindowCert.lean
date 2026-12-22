module
public import TrackReference.WindowVerify
import all TrackReference.WindowVerify
@[expose] public section


namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Window TrackBatch
open ThreeSat.Cascade (Band)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

noncomputable def ledger (cs : List Charge) (i : ℕ) :=
  sums cs (n i).degree

theorem ledgers_eq (cs : List Charge) (A : List Amount)
    (hc : charges = cs) (ha : (List.range 166).map (ledger cs) = A) :
    ledgers = A := by
  rw [ledgers,hc]
  exact ha

theorem charges_eq (r : ℕ) (A : List Amount) (V : List ℤ)
    (ha : ledgers = A) (hv : A.map (scalar r) = V) : V = faces r := by
  rw [faces,ha,hv]

structure Evidence (b : Band) (X : Limit.Inputs) (xs : List ℕ)
    (L : List Stamp) (C : List Radix.Data) : Prop where
  grid_ok : GridOK (grid b X) (xMat xs) (vMat L) (dMat L)
  bundle_ok : BundleOK (shifts (grid b X) b) (lookupColumn C)
  early : ThreeSat.Window.early left right Radar.frontData Radar.rearData b
    (grid b X) (shifts (grid b X) b) = true

theorem close (b : Band) (X : Limit.Inputs) (xs : List ℕ) (r : ℕ) (T : List ℕ)
    (V : List ℤ) (L : List Stamp) (C : List Radix.Data)
    (hl : xs.length = 166) (hx : X = TrackMidpoint.Packed.grid Int.ofNat 91 xs)
    (hr : (r:ℤ) = Limit.loss b.h0)
    (ht : tiers r = T) (hv : V = faces r) (hs : safe V = true)
    (he : (List.range 166).map (registry xs T V b.pol) = L)
    (ho : L.all Stamp.ok = true)
    (hc : bundleList L = C)
    (hp : Cascade.params b = true)
    (hcover : Midpoint.covers Radar.frontData Radar.rearData b.r b.s b.omitted = true)
    (hg : Limit.gasCheck b.h1 b.t b.gas = true)
    (hf : feeTest L = true) :
    Evidence b X xs L C := by
  have setup : Setup b X xs T V r :=
    ⟨input_ok X xs hl hx,hr,ht.symm,hv,hs⟩
  have rows : Rows b X xs T V r L := ⟨setup,he,ho⟩
  exact ⟨rows.as_grid,rows.as_bundle C hc.symm,rows.early hp hcover hg hf⟩

end TrackReference.Windows
