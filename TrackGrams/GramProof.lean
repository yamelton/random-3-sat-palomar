module
public import TrackGrams.MatrixProof
import all TrackGrams.MatrixProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def floorAt (k : ℕ) := rat (if k=3 then 44 else if k=4 then 35 else 23) 1000

def Task.execute (u : Task) (t : Array ModeTables) :=
  gramTest u.k u.bounds t u.sigma u.tau u.dampRate u.weightRate

theorem task_eq (u : Task) (t : Array ModeTables) :
    u.execute t =
    (do
      let c ← u.caps
      let a ← u.active
      guard (u.guard && t.size=9)
      let sums := t.map (fun v => v.nodes.map (nodeUpper c))
      let z ← tabulateM t.size (fun n => dampingAtZero u.sigma u.tau u.rate sums[n]!)
      let m ← tabulateM 8 (fun n => modeTerm u.sigma u.tau u.rate z[n]! z[8]!
        c.meshError t[n]! sums[n]!)
      let mat := checkedMatrix u.sigma u.tau z[8]! a m
      let p ← leastPivot a.size mat (floorAt u.k)
      return GramResult.mk u.k u.bounds.first u.bounds.last u.dampRate u.weightRate a.size p) := by
  rfl

theorem Trial.OK.execute {e : Trial} (h : e.OK) {u : Task} {c : SpectralInput}
    (v : Conforms u e.frame c) {mat : Box}
    (matrix : ∀ m, e.ModesOK m → checkedMatrix e.frame.sigma e.frame.tau e.base
      e.frame.coords m=mat)
    (pivot : (leastPivot e.frame.dim mat (floorAt u.k)).isSome=true) :
    ∃ r, u.execute e.w.tables = some r := by
  obtain ⟨m,M,K⟩ := h.modes v.capsOK
  obtain ⟨p,P⟩ := Option.isSome_iff_exists.mp pivot
  have E := matrix m K
  have G : u.guard=true := by
    simp only [Task.guard,v.sigma,v.tau,v.rate,h.scalars.1,h.scalars.2.1,h.scalars.2.2,Bool.true_and]
  have Z := h.zeros v.capsOK
  have B : (row e.sn 9)[8]! = e.base := row_get _ (by decide)
  refine ⟨⟨u.k,u.bounds.first,u.bounds.last,u.dampRate,u.weightRate,e.frame.dim,p⟩,?_⟩
  rw [task_eq,v.caps,v.coords]
  simp only [Option.bind_eq_bind,Option.bind_some,G,decide_eq_true e.w.table_size,Bool.true_and,
    guard,if_true,pure_bind,v.sigma,v.tau,v.rate]
  unfold Trial.sums at Z M
  rw [Z]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [M]
  simp only [Option.bind_eq_bind,Option.bind_some,B,Frame.coords_size,E,P]
  rfl

def pivotTest (k : ℕ) (f : ℕ → Frame) (u : ℕ → RawEntry) (p : ℕ) : Bool :=
  let d := (f p).dim
  (leastPivot d (matrixEntries u p d) (floorAt k)).isSome

structure Run.Finished (r : Run) (c : Catalog) (count : ℕ)
    (u : ℕ → RawEntry) (task : ℕ → Task) : Prop where
  checked : r.Checked c count
  frames : ∀ p<count, frameAccept (task p) (r.frames p)=true
  matrix : Table.Valid RawEntry (matrixTest (r.trial c)) 0 (153*count) u
  pivots : ∀ p<count, pivotTest (task p).k r.frames u p=true

theorem Run.Finished.run {r : Run} {c : Catalog} {count : ℕ}
    {u : ℕ → RawEntry} {task : ℕ → Task} (h : r.Finished c count u task) (i : ℕ) (hi : i<count) :
    ∃ y, (task i).execute (r.work c).tables = some y := by
  obtain ⟨a,A⟩ := frame_accept (h.frames i hi)
  have OK := h.checked.ok hi A.guard
  exact OK.execute A (fun _ m => matrix_literal hi OK m h.matrix) (h.pivots i hi)

end TrackGrams
