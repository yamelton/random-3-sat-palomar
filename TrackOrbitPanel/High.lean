module
public import TrackOrbitPanel.Weights
import all TrackOrbitPanel.Weights
@[expose] public section


/-! Reconstruction of each high row and of the 64 remainders. -/
namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackGrams (w)
set_option maxHeartbeats 60000
set_option maxRecDepth 8192

def signed (a : R) : R := ⟨(Z.pos 0).lower a.l,(Z.pos 0).upper a.h⟩

theorem signed_eq (a : R) : (signed a).asI=signedBand a.asI := by
  simp [signed,R.asI,signedBand]

def highSum (b : Basis) (n r count : ℕ) :=
  iter count R.zero fun j s => s.add (signed (weighted b n (Nat.add j 65) r))

theorem highSum_eq {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {n r count : ℕ} (hn : n<19) (hr : r<64) (hc : count≤448) :
    (highSum b n r count).asI =
      SiteQuadrature.sum count (fun j => signedBand (w n (j+65) r)) := by
  induction count with
  | zero => rw [TrackGrams.sum_zero]; exact R.asI_zero
  | succ k ih =>
    rw [TrackGrams.sum_succ]
    change ((highSum b n r k).add (signed (weighted b n (k+65) r))).asI=_
    rw [R.add_eq,ih (by omega),signed_eq,weighted_eq hb D hn (by omega) hr]

def highTest (b : Basis) (i : ℕ) (v : R) := v.same (highSum b (Nat.div i 64) (Nat.mod i 64) 448)

theorem highTest_eq {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {vals : ℕ → R} (e : Rows.At (highTest b) 0 1216 vals)
    {n r : ℕ} (hn : n<19) (hr : r<64) :
    (vals (n*64+r)).asI=(highRow n)[r]! := by
  have t := e (n*64+r) (Nat.zero_le _) (by omega)
  change (vals (n*64+r)).same (highSum b ((n*64+r)/64) ((n*64+r)%64) 448)=true at t
  rw [R.same_iff,show (n*64+r)/64=n by omega,show (n*64+r)%64=r by omega] at t
  rw [TrackGrams.ref_high _ _ hr]
  exact t.trans (highSum_eq hb D hn hr le_rfl)

def remainder (b : Basis) (r : ℕ) : Z :=
  let v := b.q.aliasing.scale (Nat.mul 20 (Nat.add (b.t.order r) 14))
  (v.add (ratio 1 10000000000000)).grid.h

theorem remainder_eq {b : Basis} (hb : b.Exact) {r : ℕ} (hr : r<64) :
    (remainder b r).val=(toGrid (TrackGrams.errTerm orders[r]!)).hi := by
  have u (a : R) : a.grid.h.val=(toGrid a.asI).hi :=
    congrArg Grid.hi (R.grid_eq a)
  rw [remainder,u,R.add_eq,R.scale_eq,ratio_eq,hb.t.order _ hr,hb.q.aliasing]
  rfl

end OrbitPanel
