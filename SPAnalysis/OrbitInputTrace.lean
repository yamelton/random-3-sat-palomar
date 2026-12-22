module
public import SPAnalysis.OrbitPrefix
import all SPAnalysis.OrbitPrefix
public import SPAnalysis.OrbitGridArith
import all SPAnalysis.OrbitGridArith
@[expose] public section


namespace SPA.Global
set_option maxRecDepth 8000
open ThreeBox

def inputTail (box : Box) (d : Domain) (lo : I) :=
  overNat (mul (powI (upperPt box.back!) ((d.k-1)-1)) (sub (sub (inverseCap d.k) one) lo)) 2
def inputRate (d : Domain) := scale (endpoints d.left d.right) d.k
def inputLambda (d : Domain) := overNat (upperPt (inputRate d)) 2
def inputF (d : Domain) (ps tail : I) :=
  recipPos (expNeg (neg (mul (inputLambda d) (add ps (upperPt tail)))))
def inputInv (box : Box) (d : Domain) (f : I) :=
  sub (add one f) (expNeg (neg (mul (inputLambda d) (powI (upperPt box[0]!) (d.k-1)))))
def inputPowers (box : Box) (d : Domain) := (box.map (powI · (d.k-1))).map toGrid

structure InputTrace (b : Box) (d : Domain) (v : InputBox) where
  lo : I
  ps : I
  length : b.size=64
  sum_ok : orbitPrefix b (d.k-1) 256=some (lo,ps)
  boundedF : below (inputF d ps (inputTail b d lo)) (whole 5)=true
  boundedInv : below (inputInv b d (inputF d ps (inputTail b d lo))) (inverseCap d.k)=true
  center : v.center=(inputPowers b d).map grMid
  radii : v.radii=(inputPowers b d).map grRadius
  top : v.top=(inputPowers b d).map (·.hi)
  tail : v.tail=(toGrid (inputTail b d lo)).hi
  rate : v.q=grMid (toGrid (inputRate d))
  variation : v.dq=grRadius (toGrid (inputRate d))

theorem inputTrace {b : Box} {d : Domain} {v : InputBox} (run : inputBox b d=some v) :
    Nonempty (InputTrace b d v) := by
  let basic := (b.size==64 && b.all fun y => ok y && 0≤y.lo && y.hi≤unit)
  let tailOK (a : I) := ok a && decide (0≤a.hi)
  let bound (ps a : I) := below (inputF d ps a) (whole 5) && below (inputInv b d (inputF d ps a)) (inverseCap d.k)
  let powers := b.map (powI · (d.k-1))
  let finish (a : I) (ps : I) : InputBox :=
    ⟨(inputPowers b d).map grMid,(inputPowers b d).map grRadius,(inputPowers b d).map (·.hi),
      (toGrid a).hi, grMid (toGrid (inputRate d)),grRadius (toGrid (inputRate d)),inputInv b d (inputF d ps a)⟩
  change (do
    guard (basic=true)
    let (lo,ps) ← orbitPrefix b (d.k-1) 256
    let a := inputTail b d lo
    guard (tailOK a=true)
    guard (bound ps a=true)
    guard (powers.all ok=true)
    return finish a ps)=some v at run
  by_cases good : basic=true
  · cases ep : orbitPrefix b (d.k-1) 256 with
    | none => simp [good,ep,guard] at run
    | some pair =>
      rcases pair with ⟨lo,ps⟩
      let a := inputTail b d lo
      by_cases tv : tailOK a=true
      · by_cases bo : bound ps a=true
        · by_cases pw : powers.all ok=true
          · have eqn : finish a ps=v := by simpa [guard,good,ep,tv,bo,pw,←show a=inputTail b d lo from rfl] using run
            have facts := Bool.and_eq_true_iff.mp bo
            have len : b.size=64 := by simpa [basic] using (Bool.and_eq_true_iff.mp good).1
            subst v
            exact ⟨⟨lo,ps,len,ep,facts.1,facts.2,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
          · simp [guard,good,ep,tv,bo,pw,←show a=inputTail b d lo from rfl] at run
        · simp [guard,good,ep,tv,bo,←show a=inputTail b d lo from rfl] at run
      · simp [guard,good,ep,tv,←show a=inputTail b d lo from rfl] at run
  · simp [guard,good] at run

end SPA.Global
