module
public import TrackOrbitPanel.Coordinate
import all TrackOrbitPanel.Coordinate
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global
set_option maxHeartbeats 160000
set_option maxRecDepth 8192

def transform (e : Digits) (m : Matrices) (v : Input) : Output :=
  let f := front m v
  let d := damp e m v f
  let u := rear m d
  let o := coords m v d u
  ⟨f.pass && u.pass && o.pass,o.vals⟩

private theorem bind_to {α β : Type} {x : Option α} {v : α} (e : x=some v) (f : α → Option β) :
    x >>= f = f v := by rw [e]; rfl

private theorem pass_read (o : Output) (b : Bool) : (Output.mk b o.vals).read=o.read := rfl

theorem transform_eq {e : Digits} (he : e.Exact) (m : Matrices) (v : Input) {b : ThreeBox.Box} {p : Domain}
    (hi : inputBox b p = some v.read) (h : (transform e m v).pass=true) :
    orbitImage m.read p b = some ((transform e m v).read,v.inv.asI) := by
  let f := front m v
  let d := damp e m v f
  let u := rear m d
  let c := coords m v d u
  change (f.pass && u.pass && c.pass) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hx,hc,hh,hr⟩ := front_eq m v h.1.1
  obtain ⟨hy,hd,her,hj⟩ := rear_eq m d h.1.2
  have ha :
      dampingArray m.read v.read ((front m v).x.read 1235) ((front m v).curve.read 1235)
        ((front m v).head.read 1235) ((front m v).rest.read 1235) = damping d :=
    damp_eq he m v f
  unfold orbitImage
  rw [bind_to hi,bind_to hx,bind_to hc,bind_to hh,bind_to hr]
  simp only [ha]
  rw [bind_to hy,bind_to hd,bind_to her,bind_to hj]
  rw [transform,pass_read]
  exact coords_eq m v d u h.2

end OrbitPanel



