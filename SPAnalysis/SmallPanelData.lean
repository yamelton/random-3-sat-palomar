module
public import CertifiedDecision
public import SPAnalysis.PrintedPanels
import all SPAnalysis.PrintedPanels
public meta import SPAnalysis.PrintedPanels
public import GlobalAudit.GramData
import all GlobalAudit.GramData
public meta import GlobalAudit.GramData
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
public meta import SPAnalysis.Intervals
@[expose] public section


open SurveyPropagation.TrialLaw 
namespace SPA.Global
open ThreeBox

def smallStride (k : ℕ) := if k=3 then 10 else 1
def groupBox (k i : ℕ) : Option MomentBounds := do
  let ds ← panelFamily k
  boundsGroup ds (i/smallStride k*smallStride k) (smallStride k)
def groupCap (k : ℕ) : ℚ := if k=3 then 14/3 else 5
def cellStart (k i : ℕ) : ℚ := if k=3 then (2100+(i:ℚ))/500 else (145440+2001*(i:ℚ))/16000
def groupStart (k i : ℕ) := cellStart k (i/smallStride k*smallStride k)
def groupStop (k i : ℕ) := cellStart k (i/smallStride k*smallStride k+smallStride k)
def qLo (v : I) : ℚ := (v.lo:ℚ)/unit
def qHi (v : I) : ℚ := (v.hi:ℚ)/unit
def qEncloses (v : I) (a : ℚ) := qLo v≤a ∧ a≤qHi v
instance (v : I) (a : ℚ) : Decidable (qEncloses v a) := inferInstanceAs (Decidable (_ ∧ _))

def secLow (d h : ℕ) (p l r : Face) : ℚ :=
  let a := (r.1:ℚ)-h
  let b := (h:ℚ)-l.1
  let w := (r.1:ℚ)-l.1
  (a*faceLow l d+b*faceLow r d)/w-a*b/(2*((l.1:ℚ)-p.1)^2)*faceHigh p d
def secHigh (d h : ℕ) (l r : Face) : ℚ :=
  (((r.1:ℚ)-h)*faceHigh l d+((h:ℚ)-l.1)*faceHigh r d)/((r.1:ℚ)-l.1)

def faceEnvelope (d : ℕ) (fs : Array Face) (j : ℕ) : Option (ℚ × ℚ) := do
  let seg := segments[j]!
  let l ← fs[seg.l]?
  if l.1=j+1 then return (faceLow l d,faceHigh l d)
  let r ← fs[seg.u]?
  let p ← fs[seg.prior]?
  guard (p.1<l.1 && l.1<j+1 && j+1<r.1)
  return (max 0 (secLow d (j+1) p l r), secHigh d (j+1) l r)

def headTest (k d : ℕ) (fs : Array Face) (b : MomentBounds) (j : ℕ) : Bool :=
  match faceEnvelope d fs j with
  | none => false
  | some (v,w) =>
    let u := if j=0 then w else min w ((groupCap k-1)/(2*((j:ℚ)+1)))
    decide (0≤qLo b.lower[j]! ∧ qLo b.lower[j]!≤v ∧ u≤qHi b.upper[j]! ∧
      0<qHi b.upper[j]! ∧ qLo b.lower[j]!≤qHi b.lower[j]! ∧ qLo b.upper[j]!≤qHi b.upper[j]!)

def headMass (b : MomentBounds) : ℚ := ∑ j ∈ Finset.range headSize,qLo b.lower[j]!
def tailTest (k : ℕ) (b : MomentBounds) : Bool :=
  decide (qHi b.upper[headSize-1]!^(k-2)/2*(groupCap k-1-headMass b)≤qHi b.tail)

def panelInputTest (k i : ℕ) : Bool :=
  match groupBox k i,panelFaces k i with
  | some b,some (d,fs) =>
    (List.range headSize).all (headTest k d fs b) && tailTest k b &&
      decide (qEncloses b.cap (groupCap k) ∧ qEncloses b.left (groupStart k i) ∧
        qEncloses b.right (groupStop k i) ∧ 0<groupStart k i)
  | _,_ => false

theorem three_input_tests : (List.range 40).all (panelInputTest 3)=true := by record_decision
theorem four_input_tests : (List.range 16).all (panelInputTest 4)=true := by record_decision

end SPA.Global
