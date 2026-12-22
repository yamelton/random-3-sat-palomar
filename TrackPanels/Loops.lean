module
public import SPAnalysis.SmallFrame
import all SPAnalysis.SmallFrame
@[expose] public section


/-! Explicit forms of the option-valued loops for the printed panels. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open PanelChecks (Panel Panels)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rowOK (p : Panel) (D j : ℕ) :=
  decide (p.lower[j]! < p.upper[j]!) && decide (p.upper[j]! < D)

abbrev PairBox := Box × Box

def boxStep (p : Panel) (D j : ℕ) (s : PairBox) : Option (ForInStep PairBox) := do
  guard (rowOK p D j)
  let lo := rat p.lower[j]! D
  let hi := rat p.upper[j]! D
  return .yield ⟨s.1.push ⟨lo.lo,hi.hi⟩,s.2.push ⟨lo.hi,hi.lo⟩⟩

def rowHead (p : Panel) (k D a b den : ℕ) :=
  decide (p.k=k) && decide (p.lower.size=64) && decide (p.upper.size=64) &&
  decide (2*p.upper[0]!≤D) &&
  PanelChecks.sameFraction (PanelChecks.fraction p.left) a den &&
  PanelChecks.sameFraction (PanelChecks.fraction p.right) b den

def rowEnd (k : ℕ) (p : Panel) (b : Box) :=
  below (if k=3 then rat 2 5 else rat 9 20) (lowerPt b[0]!) &&
    decide (0<p.entry) && decide (p.entry≤(if k=3 then 49 else 31))

def familyStep (k : ℕ) (data : Panels) (start width den i : ℕ)
    (s : Array Domain) : Option (ForInStep (Array Domain)) := do
  let p := data.panels[i]!
  let a := start+width*i
  let b := a+width
  guard (rowHead p k data.denominator a b den)
  let ⟨box,inner⟩ ← forIn (m:=Option) [:64] (⟨#[],#[]⟩ : PairBox) (boxStep p data.denominator)
  guard (rowEnd k p box)
  return .yield (s.push ⟨k,i+1,rat a den,rat b den,box,inner,p.entry⟩)

def familyOK (data : Panels) (count : ℕ) :=
  decide (data.denominator=10^9) && decide (data.orders=orders) && decide (orders.size=64) &&
    decide (orders[0]! = 1) && decide (orders.back! = 256) && decide (data.panels.size=count)

set_option backward.do.legacy true in
def familyLoop (k : ℕ) (data : Panels) (start width den count : ℕ) := do
  guard (familyOK data count)
  let s ← forIn (m:=Option) [:count] #[] (familyStep k data start width den)
  return s

def parsed (k : ℕ) (data : Panels) : Option (Array Domain) :=
  let (start,width,den,count) := if k=3 then (2100,1,500,40) else (145440,2001,16000,16)
  familyLoop k data start width den count

theorem family_eq (k : ℕ) :
    panelFamily k = ((PanelChecks.loadPanels k).toOption >>= parsed k) := by
  rfl

abbrev Heads := MProd Box (MProd Box I)

def hullStep (ds : Array Domain) (i : ℕ) (s : Box) : Option (ForInStep Box) :=
  let b := ds[i]!.box
  some (.yield (s.mapIdx fun j v => ⟨min v.lo b[j]!.lo,max v.hi b[j]!.hi⟩))

def boundOf (M : I) (h : ℕ) :=
  if h=1 then rat 1 2 else overNat (sub M one) (2*h)

def capHead (M : I) (h : ℕ) (v : I) := minI (upperPt v) (boundOf M h)

def headOK (v u : I) :=
  ok v && ok u && decide (0≤v.lo) && decide (v.lo≤u.hi)

def headStep (M : I) (hull : Box) (h : ℕ) (s : Heads) : Option (ForInStep Heads) := do
  let v := interpolated hull segments[h-1]!
  let u := capHead M h v
  guard (headOK v u)
  return .yield ⟨s.1.push (upperPt u),s.2.1.push (lowerPt v),add s.2.2 (lowerPt v)⟩

def finishGroup (ds : Array Domain) (start count : ℕ) (s : Heads) : Option MomentBounds := do
  let d := ds[start]!
  let M := inverseCap d.k
  let tail := overNat (mul (powI s.1.back! (d.k-2)) (sub (sub M one) s.2.2)) 2
  guard (ok tail && decide (0≤tail.lo))
  return ⟨start+1,start+count,d.left,ds[start+count-1]!.right,s.2.1,s.1,upperPt tail,M⟩

def initHeads : Heads := ⟨#[],#[],zero⟩

theorem group_eq (ds : Array Domain) (start count : ℕ) :
    boundsGroup ds start count = (do
      guard (count>0 && start+count≤ds.size)
      let hull ← forIn (m:=Option) [start+1:start+count] ds[start]!.box (hullStep ds)
      let s ← forIn (m:=Option) [1:headSize+1] initHeads (headStep (inverseCap ds[start]!.k) hull)
      finishGroup ds start count s) := by
  rfl

end TrackPanels


