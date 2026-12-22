module
public import TrackOrbitPanel.Projection
import all TrackOrbitPanel.Projection
public import TrackOrbitPanel.Damping
import all TrackOrbitPanel.Damping
@[expose] public section


/-! Functional form of the two projections surrounding the pointwise
damping computation. Only the denotation depends on Lean arrays. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_get)
set_option maxHeartbeats 70000
set_option maxRecDepth 8192

structure Matrices where
  coeff : PM
  absCoeff : PM
  curvature : PM
  tail : ℕ → Z
  weights : PM
  absWeights : PM
  products : PM
  plus : ℕ → ℕ → R
  remn : ℕ → Z
  deriving Inhabited

def Matrices.read (m : Matrices) : OrbitMatrices :=
  ⟨m.coeff.read 1235 64,m.absCoeff.read 1235 64,m.curvature.read 1235 64,
    tab (fun j => (m.tail j).val) 1235,m.weights.read 64 1235,m.absWeights.read 64 1235,
    m.products.read 1536 1235,tab (fun n => tab (fun r => (m.plus n r).asI) 64) 19,
    tab (fun r => (m.remn r).val) 64⟩

structure Input where
  center : ℕ → Z
  radii : ℕ → Z
  top : ℕ → Z
  tail : Z
  q : Z
  dq : Z
  inv : R
  deriving Inhabited

def Input.read (v : Input) : InputBox :=
  ⟨tab (fun i => (v.center i).val) 64,tab (fun i => (v.radii i).val) 64,
    tab (fun i => (v.top i).val) 64,v.tail.val,v.q.val,v.dq.val,v.inv.asI⟩

def Input.head (v : Input) (i : ℕ) := bif Nat.ble i 23 then v.radii i else Z.pos 0
def Input.rest (v : Input) (i : ℕ) := bif Nat.ble i 23 then Z.pos 0 else v.radii i

theorem Input.head_eq (v : Input) :
    (v.read.radii.mapIdx (fun i b => if i<24 then b else 0)) =
      tab (fun i => (v.head i).val) 64 := by
  simp only [Input.read]
  refine tab_mapIdx (f:=fun i => (v.radii i).val) (n:=64) ?_
  intro i _
  simp [head,Bool.cond_eq_ite,Nat.ble_eq,show i≤23 ↔ i<24 by omega]
  split <;> simp

theorem Input.rest_eq (v : Input) :
    (v.read.radii.mapIdx (fun i b => if i<24 then 0 else b)) =
      tab (fun i => (v.rest i).val) 64 := by
  simp only [Input.read]
  refine tab_mapIdx (f:=fun i => (v.radii i).val) (n:=64) ?_
  intro i _
  simp [rest,Bool.cond_eq_ite,Nat.ble_eq,show i≤23 ↔ i<24 by omega]
  split <;> simp

def Projection.read (p : Projection) (n : ℕ) := tab (fun i => (p.point i).asG) n

structure Front where
  x : Projection
  curve : Projection
  head : Projection
  rest : Projection

def Front.pass (f : Front) := f.x.pass && f.curve.pass && f.head.pass && f.rest.pass
def front (m : Matrices) (v : Input) : Front :=
  ⟨m.coeff.project v.center 64,m.curvature.project v.top 64,
   m.absCoeff.project v.head 64,m.absCoeff.project v.rest 64⟩

theorem front_eq (m : Matrices) (v : Input) (h : (front m v).pass=true) :
    mapPoints m.read.coeff v.read.center = some ((front m v).x.read 1235) ∧
    mapPoints m.read.curvature v.read.top = some ((front m v).curve.read 1235) ∧
    mapPoints m.read.absCoeff (v.read.radii.mapIdx (fun i b => if i<24 then b else 0)) =
      some ((front m v).head.read 1235) ∧
    mapPoints m.read.absCoeff (v.read.radii.mapIdx (fun i b => if i<24 then 0 else b)) =
      some ((front m v).rest.read 1235) := by
  simp only [Front.pass,Bool.and_eq_true] at h
  rw [Input.head_eq,Input.rest_eq]
  exact ⟨m.coeff.project_eq v.center 1235 64 h.1.1.1,m.curvature.project_eq v.top 1235 64 h.1.1.2,
    m.absCoeff.project_eq v.head 1235 64 h.1.2,m.absCoeff.project_eq v.rest 1235 64 h.2⟩

def damp (e : Digits) (m : Matrices) (v : Input) (f : Front) (i : ℕ) : Node :=
  let other := (Z.pos 0).upper (((f.curve.point i).h.add (f.rest.point i).h).add ((m.tail i).up v.tail))
  evalNode e (f.x.point i) ((Z.pos 0).upper (f.head.point i).h) other v.q v.dq

def damping (d : ℕ → Node) := tab (fun i => (d i).read) 1235

theorem ofFn_tab {α : Type} {n : ℕ} {f : Fin n → α} {g : ℕ → α}
    (h : ∀ i, ∀ hi : i<n, f ⟨i,hi⟩=g i) : Array.ofFn f = tab g n := by
  apply congrArg Array.ofFn
  funext i
  exact h i i.isLt

theorem damp_eq {e : Digits} (h : e.Exact) (m : Matrices) (v : Input) (f : Front) :
    dampingArray m.read v.read (f.x.read 1235) (f.curve.read 1235)
      (f.head.read 1235) (f.rest.read 1235) = damping (damp e m v f) := by
  unfold damping dampingArray Projection.read
  rw [tab_size]
  refine ofFn_tab ?_
  intro i hi
  simp only [Matrices.read,Input.read,damp,node_eq h,tab_get _ hi,Z.val_upper,Z.val_add,
    Z.up_eq,Z.val_pos,Nat.cast_zero]
  rfl

structure Rear where
  y : Projection
  density : Projection
  errors : Projection
  jac : Projection

def Rear.pass (f : Rear) := f.y.pass && f.density.pass && f.errors.pass && f.jac.pass
def rear (m : Matrices) (d : ℕ → Node) : Rear :=
  ⟨m.weights.project (fun i => (d i).center) 1235,
   m.weights.project (fun i => (d i).density) 1235,
   m.absWeights.project (fun i => (d i).error) 1235,
   m.products.project (fun i => (d i).linear) 1235⟩

theorem rear_eq (m : Matrices) (d : ℕ → Node) (h : (rear m d).pass=true) :
    mapPoints m.read.weights ((damping d).map (·.center)) = some ((rear m d).y.read 64) ∧
    mapPoints m.read.weights ((damping d).map (·.density)) = some ((rear m d).density.read 64) ∧
    mapPoints m.read.absWeights ((damping d).map (·.error)) = some ((rear m d).errors.read 64) ∧
    mapPoints m.read.products ((damping d).map (·.linear)) = some ((rear m d).jac.read 1536) := by
  have map (f : DampingInput → ℤ) :
      (damping d).map f = tab (fun i => f (d i).read) 1235 := tab_map (fun _ _ => rfl)
  simp only [Rear.pass,Bool.and_eq_true] at h
  rw [map,map,map,map]
  exact ⟨m.weights.project_eq (fun i => (d i).center) 64 1235 h.1.1.1,
    m.weights.project_eq (fun i => (d i).density) 64 1235 h.1.1.2,
    m.absWeights.project_eq (fun i => (d i).error) 64 1235 h.1.2,
    m.products.project_eq (fun i => (d i).linear) 1536 1235 h.2⟩

end OrbitPanel



