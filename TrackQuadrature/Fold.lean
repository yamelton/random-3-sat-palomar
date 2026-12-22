module
public import TrackQuadrature.Dot
import all TrackQuadrature.Dot
public import TrackQuadrature.Site
import all TrackQuadrature.Site
@[expose] public section


/-! Specialize the dot product on its fixed row of masses. No change
to the inputs or to the rounding rules is required. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


abbrev DotFn := List A → A
def staticDot (m : List B) (k : ℕ) (f : DotFn) : DotFn := fun v =>
  if Nat.beq v.length k then f v else dot m v

theorem static_ok (m : List B) (k : ℕ) (f : DotFn) (h : m.length = k)
    (hf : dotN k m = f) : dot m = staticDot m k f := by
  subst f
  funext v
  unfold staticDot
  split
  · next hv => exact dotN_eq k m v h (Nat.beq_eq.mp hv)
  · rfl

def spotAt (p : Param) (n : ℕ) (f : DotFn) (s : Column) : Spot :=
  let v := f s.v
  let psi := damp p.rate v
  let g := coeff p.pi s.g s.j n
  let w := g.timesOver psi (if s.j=0 then 64 else 32)
  ⟨dampOK p.rate v,nodeTerm p ⟨n,[]⟩ s psi g w,psi,w⟩

def rowFns (modes : List Mode) : List (ℕ × DotFn) := modes.map fun m => (m.n,dot m.mass)
def runAt (keep : Bool) (p : Param) (fs : List (ℕ × DotFn)) (cs : List Column) :=
  fs.map fun t => packet keep (cs.map (spotAt p t.1 t.2))

theorem runAt_eq (keep : Bool) (p : Param) (modes : List Mode) (cs : List Column) :
    run keep p modes cs = runAt keep p (rowFns modes) cs := by
  rw [runAt,rowFns,List.map_map]
  rfl

theorem rowFns_cons (n : ℕ) (m : List B) (ms : List Mode)
    (f : DotFn) (fs : List (ℕ × DotFn)) (h : dot m = f) (ht : rowFns ms = fs) :
    rowFns (⟨n,m⟩::ms) = (n,f)::fs := by
  subst f fs
  rfl

end TrackQuadrature
