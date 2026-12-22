module
public import TrackGrams.Weights
import all TrackGrams.Weights
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev SeedState := MProd Box Box
abbrev HarmState := MProd I Box
abbrev CellState := MProd PairI (MProd Box (MProd Box (MProd Box Box)))
abbrev ModeState := MProd Box (MProd Box (Array Node))
abbrev FullState := MProd Box (MProd Box (Array Mode))

def seedStep (j : ℕ) (s : SeedState) : SeedState :=
  let u := decayGrid[2*j]!
  let u2 := mul u u
  ⟨s.fst.push (divPos (scale u 4) (mul (rat j 8) (sub one u2))),
   s.snd.push (divPos (scale u 4) (add one u2))⟩

def seedPair : SeedState :=
  forIn (m:=Id) [1:513] (⟨#[zero],#[whole 2]⟩:SeedState) (fun j s => .yield (seedStep j s))

def harmStep (seg : Array Interp) (h : ℕ) (s : HarmState) : Id (ForInStep HarmState) :=
  if seg[h-1]!.l = seg[h-1]!.u then
    .yield ⟨add s.fst (rat 1 h),s.snd.push (neg (divPos (overNat s.fst 16) pi))⟩
  else .yield ⟨add s.fst (rat 1 h),s.snd⟩

def harmSeed (seg : Array Interp) : HarmState :=
  forIn (m:=Id) [1:seg.size+1] (⟨zero,#[]⟩:HarmState) (harmStep seg)

def cellStart (size : ℕ) (high : Box) : CellState :=
  ⟨⟨one,zero⟩,Array.replicate size zero,Array.replicate size zero,high,#[]⟩

def cellStep (seg : Array Interp) (special : Box) (gw : I) (n j limit h : ℕ)
    (s : CellState) : Id (ForInStep CellState) :=
  let a := nextCoeff s.fst h n j
  let p := seg[h]!
  let coeff := s.snd.fst
  let curv := s.snd.snd.fst
  let high := s.snd.snd.snd.fst
  let weights := s.snd.snd.snd.snd
  if p.l=p.u then
    let x := if j=0 && n=0 then special[p.l]! else mul gw (scale a.re (h+1))
    if j ≤ limit then
      .yield ⟨a,coeff.modify p.l (add · a.re),curv,high,weights.push x⟩
    else
      let v : I := if ok x then ⟨min 0 x.lo,max 0 x.hi⟩ else invalid
      .yield ⟨a,coeff,curv,high.modify p.l (add · v),weights⟩
  else if j ≤ limit then
    let v := overNat a.re p.length
    .yield ⟨a,(coeff.modify p.l (add · (scale v p.fromLeft))).modify p.u (add · (scale v p.fromRight)),
      curv.modify p.prior (add · (mul (absI a.re) p.curvature)),high,weights⟩
  else .yield ⟨a,coeff,curv,high,weights⟩

def cell (size : ℕ) (seg : Array Interp) (special : Box) (gw : I)
    (n j limit : ℕ) (high : Box) : CellState :=
  forIn (m:=Id) [:seg.size] (cellStart (if j ≤ limit then size else 0) high)
    (cellStep seg special gw n j limit)

def modeStart (size : ℕ) : ModeState := ⟨Array.replicate size zero,#[],#[]⟩

def modeStep (size : ℕ) (seg : Array Interp) (special gs : Box) (n limit j : ℕ)
    (s : ModeState) : Id (ForInStep ModeState) :=
  let gw := overNat gs[j]! (if j=0 then 32 else 16)
  match cell size seg special gw n j limit s.fst with
  | ⟨a,coeff,curv,high,weights⟩ =>
    let next := if j=0 && n=0 then recipPos pi else mul gs[j]! (gRatio n j)
    let nextG := s.snd.fst.push next
    if j ≤ limit then
      .yield ⟨high,nextG,s.snd.snd.push ⟨coeff,curv,add (absI a.re) (absI a.im),weights⟩⟩
    else .yield ⟨high,nextG,s.snd.snd⟩

def buildMode (size : ℕ) (seg : Array Interp) (special gs : Box) (n limit : ℕ) : ModeState :=
  forIn (m:=Id) [:513] (modeStart size) (modeStep size seg special gs n limit)

def fullStep (size : ℕ) (seg : Array Interp) (special : Box) (limit n : ℕ)
    (s : FullState) : Id (ForInStep FullState) :=
  let gs := if n%2=0 then s.fst else s.snd.fst
  match buildMode size seg special gs n limit with
  | ⟨high,nextG,nodes⟩ =>
    let table := s.snd.snd.push ⟨nodes,high⟩
    if n%2=0 then .yield ⟨nextG,s.snd.fst,table⟩
    else .yield ⟨s.fst,nextG,table⟩

def buildAll (size : ℕ) (seg : Array Interp) (special gs0 gs1 : Box) (maxMode limit : ℕ) :
    FullState :=
  forIn (m:=Id) [:maxMode+1] (⟨gs0,gs1,#[]⟩:FullState) (fullStep size seg special limit)

def tablesRaw (size : ℕ) (seg : Array Interp) (maxMode limit : ℕ) :=
  match seedPair with
  | ⟨gs0,gs1⟩ =>
    match harmSeed seg with
    | ⟨_,special⟩ =>
      match buildAll size seg special gs0 gs1 maxMode limit with
      | ⟨_,_,table⟩ => table

theorem kernels_repr (hs : Array ℕ) (seg : Array Interp) (maxMode limit : ℕ) :
    kernelsFor hs seg maxMode limit = tablesRaw hs.size seg maxMode limit := by
  rfl

end TrackGrams
