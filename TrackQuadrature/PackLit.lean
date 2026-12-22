module
public import TrackQuadrature.Specialize
import all TrackQuadrature.Specialize
@[expose] public section


namespace TrackQuadrature.Kernel
open Lean SPA
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def boolE (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)
def gE (g : G) := mkApp2 (mkConst ``G.mk) (bE g.ev) (bE g.od)
def paramE (p : Param) := mkApp3 (mkConst ``Param.mk) (bE p.pi) (bE p.rate) (bE p.ey2)
def modeE (m : Mode) := mkApp2 (mkConst ``Mode.mk) (nat m.n) (list ``B (m.mass.map bE))
def colE (c : Column) := mkApp3 (mkConst ``Column.mk) (nat c.j) (gE c.g) (list ``A (c.v.map aE))
def modesE (ms : List Mode) := list ``Mode (ms.map modeE)
def colsE (cs : List Column) := list ``Column (cs.map colE)
def packetE (p : Packet) := mkApp4 (mkConst ``Packet.mk) (boolE p.valid) (aE p.site) (bE p.first)
  (list ``B (p.ws.map bE))
def rowsE (ps : List Packet) := list ``Packet (ps.map packetE)
def dataE (d : Data) := mkApp6 (mkConst ``Data.mk) (nat d.k) (bE d.t) (bE d.pi)
  (aE d.two) (bE d.root) (headerE d.hdr)

def datum (r : Trial) (t : B) : Data := Id.run do
  let w := expand (sample r) (r.k-1)
  let c := expand (sample r) r.k
  let hdr := makeHeader B.twoLog w c (roots w)
  return ⟨r.k,t,mach.asB,B.twoLog,meshRoot mach.asB,hdr⟩

def rowData (r : Trial) := datum r (B.r r.right10 (10^10))

def probe (ns : Name) (d : Data) (start width n : ℕ) (keep : Bool) : CoreM Unit := do
  let cs := columnsFor d.hdr.ms d.root start width
  let ms := modesFor d.hdr.ms n
  let ps := run keep d.param ms cs
  let t := listType (mkConst ``Column)
  let csLit := colsE cs
  let mc := list ``M (d.hdr.ms.map mE)
  let c := mkApp4 (mkConst `TrackQuadrature.Fast.columnsFor) mc (bE d.root) (nat start) (nat width)
  lit (ns ++ `cols) t c csLit
  let f := mkApp3 (mkConst `TrackQuadrature.Fast.run) (boolE keep) (paramE d.param) (modesE ms)
  let v := mkApp f (mkConst (ns ++ `cols))
  lit (ns ++ `rows) (listType (mkConst ``Packet)) v (rowsE ps)
  check (ns ++ `combined) (listType (mkConst ``Packet)) (mkApp f c) (mkConst (ns ++ `rows))

end TrackQuadrature.Kernel
