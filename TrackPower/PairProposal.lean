module
public import TrackPower.Propose
import all TrackPower.Propose
@[expose] public section


/-! Proposals for the mirrored pairs of rear beams. The second imaginary
word has precisely the complemented biased digits, so its packed dot
product is twice the biased offset minus the first product. Every proposed
row is still subject to the full proof by TrackPower.Window.verified. -/
namespace TrackPower.Window.Gen
open Lean ThreeSat TrackMidpoint TrackMidpoint.Build TrackSlope
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

def pairCandidate (c : Cache) (m : Mode) (start n : Nat) : Bag := Id.run do
  if start%2 == 1 then return candidate c m start n
  let mut row := Bag.empty
  let roofs := (Array.range 41).map (TrackSlope.unpackRoof m.top)
  let cap := if m.cut then 360448 else 851968
  let s := 2^47-1
  let den := 2^231-1
  let mask := 2^128-1
  let bias := 2^50
  let unit := 2^96
  let off := 425984
  let mut p := 0
  for i in [0:(n+63)/64] do
    let mut t := Bag.empty
    let mut realDot := 0
    let mut imagDot := 0
    let size := min 64 (n-i*64)
    for j in [0:size] do
      let some u := c.rows[start+i*64+j]? | return Bag.empty
      let k := u.key.1
      let d := frequency u
      let a := (c.catalog.getD (k+m.row) #[]).getD (d-m.ref+(m.ref-d)) default
      let y := roofs.getD k default
      let v := m.mass*u.wt.toNat
      let re := u.re.word
      let im := u.im.word
      if j%2==0 then
        realDot := ((re*m.re) >>> 11520) &&& mask
        imagDot := ((im*m.im) >>> 11520) &&& mask
      let pr := realDot + m.ip + (u.im.total <<< 50)
      let ni := (if j%2==0 then imagDot else 2*m.ip-imagDot) + m.rp + (u.re.total <<< 50)
      let zp := ((pr-ni) >>> 47) <<< 53
      let zn := ((ni-pr+s) >>> 47) <<< 53
      let ep := zp+v*off
      let lim := (a.u + TrackSlope.anchor - y.g) >>> 32
      let idx := min lim (min cap ((ep+(v >>> 1)-zn)/v))
      let en := zn+v*idx
      let e := ep-en+(en-ep)
      let e2 := e*e
      let f := c.large.getD (idx >>> 10) 0 * c.small.getD (idx &&& 1023) 0
      let h := (f >>> 204)+1
      let err := if idx == off then 2 else 1
      let price := min 65536 (((y.hi*c.gamma.getD ((lim-idx) >>> 4) 0) >>> 176)+1)
      let scale := v*a.hi
      let ap := h*scale
      let an := scale <<< 96
      let w := price <<< 162
      let sp := ap+ep*w
      let sn := an+en*w
      let rp := (sp-sn) >>> 231
      let rn := (sn-sp+den) >>> 231
      let r := rp+rn
      let amp := rp+bias-rn
      let bad := rn-(rp+bias)+(amp-2^51)
      let ch := (h-unit)+(unit-h)
      let b := v*(((a.hi*err+a.err*ch) <<< 46)+a.hi*ch*a.e)+2^277
      let k := v <<< 14
      let vp := ap*(k+ep)+an*zn+(price <<< 161)*e2
      let vn := ap*en+an*(k+zp)
      t := ⟨t.q+(price <<< (32*j)),t.atot+amp,t.bad+bad,
       t.vp+vp,t.vn+vn,t.a2+r*r,t.b2+b*b,t.e2+e2,t.re+amp*re,t.im+amp*im⟩
    row := Bag.join p row t
    p := p+size
  return row

end TrackPower.Window.Gen
