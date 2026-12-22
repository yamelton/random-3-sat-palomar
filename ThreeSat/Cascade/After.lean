module
public import ThreeSat.Cascade.Reduced
import all ThreeSat.Cascade.Reduced
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


def diagD (G : Limit.Grid) (x : ℕ) := sizeD G (x/first) (x%first)
def weight (G : Limit.Grid) (i j : ℕ) := F i j * sizeD G i j
def face (G : Limit.Grid) (x : ℕ) := weight G (x/first) (x%first)
def partJ (G : Limit.Grid) (J : Mat) (x y : ℕ) :=
  diagD G x * diagD G y * J x y
def core (G : Limit.Grid) (b : Band) (J : Mat) (x y : ℕ) :=
  eye (1-b.ε) x y + b.θ'*(face G x * face G y) - maxRate * partJ G J x y

def baseLow := Limit.scale*reducedScale
def numLow (G : Limit.Grid) (b : Band) (J : Grid) (c : Big) (x y : ℕ) :=
  let d := fun x => (Limit.getAt G (x/first) (x%first)).d
  Linear.delta (Limit.scale-b.eps) x y * reducedScale +
    b.theta1 * val c x * val c y * S^2 - bar * d x * d y * J x y * fDen^2

theorem fDen_pos : 0 < (fDen:ℝ) := by
  rw [fDen,Int.cast_pow]; exact pow_pos prec_pos' _
theorem baseLow_pos : 0 < (baseLow:ℝ) := by
  have := scale_pos
  have := Rpos
  have := S_pos
  have := fDen_pos
  simp only [baseLow,reducedScale,Int.cast_mul,Int.cast_pow]
  positivity

theorem weight_eval (G : Limit.Grid) (i j : ℕ) :
    weight G i j = lift (piece left right G i j) (R*fDen) := by
  simp only [weight,F,T,Packet.amp,Packet.s,Limit.sizeD,piece,fNum,lift,
    fDen,Int.cast_mul,Int.cast_pow]
  ring

theorem face_eval (G : Limit.Grid) {x : ℕ} (hx : x < left.size*first) :
    face G x = lift (val (hvec left right G) x) (R*fDen) := by
  rw [face,weight_eval,hvec,val_tab _ hx]

theorem numLow_eq (G : Limit.Grid) (b : Band) (J : Grid)
    {x y : ℕ} (hx : x < left.size*first) (hy : y < left.size*first) :
    lift (numLow G b J (hvec left right G) x y) baseLow =
      core G b (fun i j => lift (J i j) (S^2)) x y := by
  have h₁ := fDen_pos
  have h₂ := Rpos
  have h₃ := S_pos
  have h₄ := scale_pos
  simp only [numLow,core,partJ,diagD,Limit.sizeD,face_eval G hx,face_eval G hy,baseLow,
    reducedScale,Band.ε,Band.θ',maxRate,atRate,lift,Int.cast_mul,Int.cast_add,Int.cast_sub,
    delta_eq,Int.cast_pow]
  by_cases he : x=y <;> simp [eye,he] <;> field_simp <;> ring

end ThreeSat.Cascade

