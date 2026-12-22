module
public import TrackOrbitPanel.Image
import all TrackOrbitPanel.Image
@[expose] public section


/-! Transforming the Jacobian and high mode corrections into the
outer interval for each coordinate. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_get)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def heads (u : Rear) (v : Input) (r n : ℕ) : Z :=
  iter n (Z.pos 0) fun s a => a.add ((u.jac.point (Nat.add (Nat.mul r 24) s)).mag.up (v.radii s))

def bands (m : Matrices) (d : ℕ → Node) (r len : ℕ) : R :=
  iter len R.zero fun n a =>
    let g := (m.plus n r).grid
    let top := (d (Nat.mul n 65)).top
    ⟨a.l.add (((Z.pos 0).lower g.l).down top),a.h.add (((Z.pos 0).upper g.h).up top)⟩

theorem heads_eq (u : Rear) (v : Input) {r n : ℕ} (hr : r<64) (hn : n≤24) :
    headError (u.jac.read 1536) v.read r n = (heads u v r n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [headError,ih (by omega)]
    have hi : r*24+n<1536 := by omega
    have hs : n<64 := by omega
    simp only [Projection.read,Input.read,tab_get _ hi,tab_get _ hs,heads,iter_succ,Z.val_add,
      Z.up_eq,R.mag_eq]
    rfl

theorem bands_eq (m : Matrices) (d : ℕ → Node) {r len : ℕ} (hr : r<64) (hn : len≤19) :
    highError m.read (damping d) r len = (bands m d r len).asG := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [highError,ih (by omega)]
    have hi : n*65<1235 := by omega
    have hs : n<19 := hn
    have gl (w : R) : w.l.val=w.asG.lo := rfl
    have gh (w : R) : w.h.val=w.asG.hi := rfl
    simp only [Matrices.read,damping,tab_get _ hs,tab_get _ hr,tab_get _ hi,Node.read,
      bands,iter_succ,R.asG_mk,Z.val_add,Z.up_eq,Z.down_eq,Z.val_lower,Z.val_upper,Z.val_pos,
      Nat.cast_zero,gl (m.plus n r).grid,gh (m.plus n r).grid,R.grid_eq]
    rfl

def errAt (m : Matrices) (v : Input) (d : ℕ → Node) (u : Rear) (r : ℕ) : Z :=
  let a := (u.errors.point r).h.add (v.q.up (heads u v r 24))
  let b := a.add (v.dq.up (u.density.point r).mag)
  (b.add ((d 1170).top.ceil 7)).add (m.remn r)

def rowAt (m : Matrices) (d : ℕ → Node) (u : Rear) (r : ℕ) (e : Z) : R :=
  let a := bands m d r 19
  let half := Z.pos 576460752303423488
  let y := u.y.point r
  let l := (Z.pos 0).upper (((half.add y.l).sub e).add a.l)
  let h := (Z.pos G).lower (((half.add y.h).add e).add a.h)
  (⟨l,h⟩ : R).fine

theorem errAt_eq (m : Matrices) (v : Input) (d : ℕ → Node) (u : Rear) {r : ℕ} (hr : r<64) :
    coordinateError m.read v.read (damping d) (u.density.read 64)
      (u.errors.read 64) (u.jac.read 1536) r = (errAt m v d u r).val := by
  rw [coordinateError,heads_eq _ _ hr le_rfl]
  have hi : 18*65<1235 := by decide
  simp only [Matrices.read,Input.read,damping,Node.read,Projection.read,tab_get _ hr,tab_get _ hi,
    errAt,Z.val_add,Z.up_eq,Z.val_ceil,R.mag_eq]
  rfl

theorem rowAt_eq (m : Matrices) (d : ℕ → Node) (u : Rear) {r : ℕ} (hr : r<64) (e : Z) :
    coordinateResult m.read (damping d) (u.y.read 64) r e.val =
      (rowAt m d u r e).asI := by
  rw [coordinateResult,bands_eq _ _ hr le_rfl]
  have ehalf : (576460752303423488:ℤ)=gridOne/2 := by decide
  simp only [Projection.read,tab_get _ hr,rowAt,R.fine_eq,R.asG_mk,Z.val_lower,Z.val_upper,
    Z.val_add,Z.val_sub,Z.val_pos,Nat.cast_zero,Nat.cast_ofNat,cast_G,ehalf]
  rfl

structure Output where
  pass : Bool
  vals : ℕ → R

def Output.read (o : Output) := tab (fun r => (o.vals r).asI) 64

def coords (m : Matrices) (v : Input) (d : ℕ → Node) (u : Rear) : Output :=
  let es := errAt m v d u
  let result := fun r => rowAt m d u r (es r)
  ⟨all 64 fun i => (es i).ge0 && (result i).good,result⟩

theorem coords_eq (m : Matrices) (v : Input) (d : ℕ → Node) (u : Rear)
    (h : (coords m v d u).pass=true) :
    (do
      let es := Array.ofFn fun r : Fin 64 =>
        coordinateError m.read v.read (damping d) (u.density.read 64) (u.errors.read 64)
          (u.jac.read 1536) r.val
      guard (es.all fun e => 0≤e)
      let result := Array.ofFn fun r : Fin 64 =>
        coordinateResult m.read (damping d) (u.y.read 64) r.val es[r.val]!
      guard (result.all ok)
      return (result,v.read.inverse)) =
      some ((coords m v d u).read,v.inv.asI) := by
  let es := errAt m v d u
  have he : (Array.ofFn fun r : Fin 64 =>
        coordinateError m.read v.read (damping d) (u.density.read 64) (u.errors.read 64)
          (u.jac.read 1536) r.val) = tab (fun r => (es r).val) 64 :=
    ofFn_tab (fun _ hr => errAt_eq m v d u hr)
  have hc : (Array.ofFn fun r : Fin 64 =>
        coordinateResult m.read (damping d) (u.y.read 64) r.val
          (tab (fun r => (es r).val) 64)[r.val]!) = (coords m v d u).read := by
    unfold Output.read
    refine ofFn_tab ?_
    intro r hr
    simp only [tab_get _ hr]
    exact rowAt_eq m d u hr _
  simp only [coords,all_iff] at h
  have okall := h
  have h₁ : (tab (fun r => (es r).val) 64).all (fun e => decide (0≤e)) = true := by
    refine tab_all ?_
    intro i hi
    exact decide_eq_true (Z.ge0_true _ |>.mp (Bool.and_eq_true_iff.mp (okall i hi)).1)
  have h₂ : (coords m v d u).read.all ok = true := by
    unfold Output.read
    refine tab_all ?_
    intro i hi
    rw [← R.good_eq]
    exact (Bool.and_eq_true_iff.mp (okall i hi)).2
  simp only [he,h₁,hc,h₂]
  rfl

end OrbitPanel

