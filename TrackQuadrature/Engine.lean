module
public import TrackQuadrature.FoldCompile
import all TrackQuadrature.FoldCompile
public meta import TrackQuadrature.FoldCompile
@[expose] public section


/-! Composition rules for kernel-checked batches. -/
namespace TrackQuadrature
open SPA Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  Kernel.compile
  Kernel.compileExtra
  Kernel.specialize

theorem fastHeader (r : Trial) (two : A) (w c : Points) (rs : List B) (hdr : Header)
    (ht : A.R two ln2) (hr : 0<r.xden ∧ 0<r.wden)
    (hw : expand (sample r) (r.k-1) = w) (hc : expand (sample r) r.k = c)
    (hv : Fast.ready two w c rs = true) (hh : Fast.makeHeader two w c rs = hdr) :
    Header.R hdr r := by
  rw [←Fast.ready.ok] at hv
  rw [←Fast.makeHeader.ok] at hh
  rw [←hh]
  exact header_direct ht hr w c rs hw hc hv

abbrev Functions := List (ℕ × DotFn)
def Linked (h : Header) (N : ℕ) (fs : Functions) : Prop :=
  rowFns (modesFor h.ms N) = fs
theorem linked (h : Header) (N : ℕ) (ms : List Mode) (fs : Functions)
    (hm : modesFor h.ms N = ms) (hf : rowFns ms = fs) : Linked h N fs := by
  rw [Linked,hm,hf]

def Replay (d : Data) (keep : Bool) (N start width : ℕ) (xs : List Packet) :=
  Spectral keep d.param (modesFor d.hdr.ms N) d.hdr.ms d.root start width xs

theorem leaf (d : Data) (keep : Bool) (N start width : ℕ) (fs : Functions) (xs : List Packet)
    (hf : Linked d.hdr N fs)
    (h : Fast.runAt keep d.param fs (Fast.columnsFor d.hdr.ms d.root start width) = xs) :
    Replay d keep N start width xs := by
  rw [←Fast.runAt.ok,←Fast.columnsFor.ok] at h
  unfold Linked at hf
  rw [←hf,←runAt_eq] at h
  exact h

theorem branch (d : Data) (keep : Bool) (N start m n : ℕ) (a b : List Packet)
    (ha : Replay d keep N start m a)
    (hb : Replay d keep N (start+m) n b) :
    Replay d keep N start (m+n) (joinRows a b) := Spectral.join ha hb

theorem changeRows (d : Data) (keep : Bool) (N start width : ℕ) (a b : List Packet)
    (ha : Replay d keep N start width a) (e : a = b) : Replay d keep N start width b := e ▸ ha

#print axioms TrackQuadrature.leaf
#print axioms TrackQuadrature.fastHeader
#print axioms TrackQuadrature.Data.R.positive
end TrackQuadrature
