module
public import TrackSlope.PriceData
import all TrackSlope.PriceData
public import TrackPower.Parts
import all TrackPower.Parts
@[expose] public section


/-! Drop-in specialization of the window program. The price cache
changes only the computation. Even the intermediate naturals in the
signed objective agree with the general program. -/
namespace TrackSlope.Raw
open Lean

def pickNat (c : Expr) (x y : N) : N :=
  ⟨mkApp3 (mkConst ``TrackSlope.Price.choose) c x.e y.e⟩

def pricedTerms (ref values : N) (x : Input) : Output :=
  let off := lit offset
  let lim := (x.u + lit anchor - x.g)/lit (2^32)
  let v := x.v
  let zp := x.zp*lit (2^53)
  let zn := x.zn*lit (2^53)
  let t := zp+v*off
  let step := (t+v/2-zn)/v
  let i := lim.low ((N.choose x.cut 360448 851968).low step)
  let pos := (lim-i)/16
  let h := (read 176 ``TrackSlope.compactLarge (i/1024) *
    read 176 ``TrackSlope.compactSmall (i%1024)).shr 204 +1
  let err := 1+(1-op ``Nat.xor i off)
  let row := N.mk (mkApp (mkConst ``TrackSlope.gammaRow) (pos/2048).e)
  let g := (row.shr (100*(pos%2048))).mask 100
  let fallback := (lit 65536).low (x.eg*g/lit (2^176)+1)
  let selected := pickNat (x.eg.eq ref) values 0
  let price := (selected.shr (17*pos)).mask 17
  let q := pickNat (price.eq 0) fallback price
  let c := S.mk h (lit (2^96))
  let e := S.mk t (zn+v*i)
  let a := c.scale (v*x.hi)
  let w := e.scale (q*lit (2^162))
  let r := (a.add w).div (lit (2^231))
  let b := v*((x.hi*err+x.err*c.mag)*lit (2^46)+x.hi*c.mag*x.e)+lit (2^277)
  let k := v*16384
  let e2 := e.mag.sq
  let vp := a.p*(k+e.p)+a.n*zn+q*lit (2^161)*e2
  let vn := a.p*e.n+a.n*(k+zp)
  ⟨q,r,⟨vp,vn⟩,(r.p+r.n).sq,b.sq,e2⟩

def pricedCell (key : ℕ) (x : Input) : Output :=
  let ref := N.mk (mkConst (.num `TrackSlope.Price.heights (min 40 key)))
  let values := N.mk (mkConst (.num `TrackSlope.Price.words (min 40 key)))
  pricedTerms ref values x

def priceProgram (nm : Name) : CoreM Unit := do
  let key := (lit 40).low (input 6)
  let ref := N.mk (mkApp (mkConst ``TrackSlope.Price.heights) key.e)
  let values := N.mk (mkApp (mkConst ``TrackSlope.Price.words) key.e)
  let x := mkBVar 5
  let y := mkBVar 4
  let inp : Input :=
    ⟨⟨mkApp (mkConst ``TrackSlope.Fixed.u) x⟩,⟨mkApp (mkConst ``TrackSlope.Fixed.e) x⟩,
     ⟨mkApp (mkConst ``TrackSlope.Fixed.hi) x⟩,⟨mkApp (mkConst ``TrackSlope.Fixed.err) x⟩,
     ⟨mkApp (mkConst ``TrackSlope.Roof.g) y⟩,⟨mkApp (mkConst ``TrackSlope.Roof.hi) y⟩,
     input 3,input 2,input 1,mkBVar 0⟩
  let args := [(`key,nt),(`x,mkConst ``TrackSlope.Fixed),(`y,mkConst ``TrackSlope.Roof),(`v,nt),
    (`zp,nt),(`zn,nt),(`cut,mkConst ``Bool)]
  specialize nm args (mkConst ``TrackSlope.Cell) (pricedTerms ref values inp).put
    (mkApp2 (mkConst ``TrackSlope.Price.eval) (mkConst ``TrackSlope.Price.heights) (mkConst ``TrackSlope.Price.words))

end TrackSlope.Raw
