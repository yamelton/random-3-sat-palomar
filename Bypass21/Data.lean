module
public import ThreeSat.Curvature.Columns
import all ThreeSat.Curvature.Columns
public meta import ThreeSat.Curvature.Columns
public import Bypass21.GridData
import all Bypass21.GridData
public meta import Bypass21.GridData
@[expose] public section


/-! A replacement diagonal design on the same pair of order ranges.
Only the proposal algorithm uses square roots. The acceptance conditions
use exact inequalities and include all edge and support bounds. -/
namespace Bypass21.Table
open ThreeSat.Curvature (B R L)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

def factor (j l : ℕ) :=
  if Grid.improved j l = 0 then R j*L l else Grid.improved j l*10^9

def budget (j l : ℕ) :=
  B (j+2+l)^2*10^8 + 98512*factor j l

namespace Build
open Lean

def root (x : ℕ) :=
  let v := Nat.sqrt x
  if v*v = x then v else v+1

def propose (i l : ℕ) :=
  let j := (List.range (i+1)).foldl (fun j k => if budget k l < budget j l then k else j) 0
  let v := min (B (l+1)) (root ((budget j l + 10^8-1)/10^8))
  let x := B (i+2+l)
  let c := (i+1)*(i+2)
  let a := 12800353*3*(v+x)^2*10^9*c
  let d := 4*10^6*(x+2*v)
  let u := root ((a+d-1)/d - 282*10^15*c)
  v + (u <<< 32) + (j <<< 68)

def pack (i : ℕ) :=
  (List.range 25).foldr (fun l row => propose i l + (row <<< 75)) 0

def generate (name : Name) : CoreM Unit := do
  let start ← IO.monoMsNow
  let t := mkConst ``Nat
  let ty := mkApp (mkConst ``List [.zero]) t
  let vals := (List.range 71).foldr (fun i xs =>
    mkApp3 (mkConst ``List.cons [.zero]) t (mkRawNatLit (pack i)) xs)
    (mkApp (mkConst ``List.nil [.zero]) t)
  addDecl (.defnDecl {name,levelParams:=[],type:=ty,value:=vals,hints:=.regular 24,safety:=.safe})
  IO.println s!"Proposed 71 × 25 diagonal witnesses in {(← IO.monoMsNow)-start}ms."

end Build

run_cmd Lean.Elab.Command.liftCoreM <| Build.generate `Bypass21.Table.rows

noncomputable section

-- The generated rows and packed columns are read only by kernel reduction.
noncomputable def field (i l : ℕ) :=
  let row := (Nat.rec (motive:=fun _ => List ℕ) rows (fun _ z => z.tail) i).headD 0
  Nat.shiftRight row (Nat.mul 75 l)

def V (i l : ℕ) := Nat.land (field i l) (2^32-1)
def U (i l : ℕ) := Nat.land (Nat.shiftRight (field i l) 32) (2^36-1)
def J (i l : ℕ) := Nat.land (Nat.shiftRight (field i l) 68) 127

def support := ((List.range 71).flatMap fun i =>
  (List.range 25).map (fun l => (i,l))).filter fun m => 0 < U m.1 m.2

theorem length_ok : support.length = 384 := by decide +kernel
theorem nodup : support.Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨?_,?_⟩)
  · intro i _
    exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)
  refine List.Pairwise.imp (R:=fun i j => i ≠ j) ?_ List.nodup_range
  intro i j h
  refine List.disjoint_left.mpr ?_
  intro p hi hj
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨v,_,he⟩ := List.mem_map.mp hj
  exact h (Prod.mk.inj he).1.symm

/-! Compress the three input columns once, proving all 193 equalities in the kernel. -/
open Lean
private def pack (n : Name) (m : ℕ) (f : ℕ → ℕ) : CoreM Unit := do
  let w := (List.range m).foldr (fun i z => f i + (z <<< 36)) 0
  addDecl (.defnDecl {name:=n,levelParams:=[],type:=mkConst ``Nat,value:=mkRawNatLit w,hints:=.regular 24,safety:=.safe})

run_cmd Lean.Elab.Command.liftCoreM do
  pack `Bypass21.Table.bw 97 B
  pack `Bypass21.Table.rw 71 R
  pack `Bypass21.Table.lw 25 L


def at36 (w i : ℕ) := Nat.land (Nat.shiftRight w (Nat.mul 36 i)) 68719476735

theorem b_ok : ∀ i : Fin 97, B i = at36 bw i := by decide +kernel
theorem r_ok : ∀ i : Fin 71, R i = at36 rw i := by decide +kernel
theorem l_ok : ∀ l : Fin 25, L l = at36 lw l := by decide +kernel

noncomputable def lim (j l : ℕ) :=
  at36 bw (j+2+l)^2*10^8 + 98512*(if Grid.improved j l = 0 then at36 rw j*at36 lw l else Grid.improved j l*10^9)

abbrev test (i l : ℕ) :=
  let v := V i l
  let j := J i l
  let x := at36 bw (i+2+l)
  (at36 bw (l+1) ≤ v ∨ j ≤ i ∧ lim j l ≤ v ^ 2 * 10^8) ∧
  12800353*3*(v+x)^2*10^9*(i+1)*(i+2) ≤
    4*(282000*10^18*(i+1)*(i+2)+10^6*U i l^2)*(x+2*v) ∧
  (i=70 ∨ l=24 → U i l = 0)

def tests (n : ℕ) := (List.range n).all fun i => (List.range 25).all fun l => decide (test i l)

theorem check : tests 71 = true := by decide +kernel


private theorem accepted (i : Fin 71) (l : Fin 25) : test i l := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp check _ (List.mem_range.mpr i.isLt)) _ (List.mem_range.mpr l.isLt))

private theorem bcache {k : ℕ} (hk : k < 97) : B k = at36 bw k := b_ok ⟨k,hk⟩

theorem witnessed : ∀ i : Fin 71, ∀ l : Fin 25,
    B (l.val+1) ≤ V i l ∨ J i l ≤ i.val ∧ budget (J i l) l ≤ V i l ^ 2 * 10^8 := by
  intro i l
  rcases (accepted i l).1 with hv|⟨hj,hd⟩
  · rw [bcache (k:=l.val+1) (by omega)]
    exact Or.inl hv
  refine Or.inr ⟨hj,?_⟩
  rw [budget,factor,bcache (by omega),r_ok ⟨J i l,by omega⟩,l_ok l]
  exact hd

theorem cost_ok : ∀ i : Fin 71, ∀ l : Fin 25,
    let v := V i l
    let x := B (i.val+2+l.val)
    12800353*3*(v+x)^2*10^9*(i.val+1)*(i.val+2) ≤
      4*(282000*10^18*(i.val+1)*(i.val+2)+10^6*U i l^2)*(x+2*v) := by
  intro i l
  rw [bcache (by omega)]
  exact (accepted i l).2.1

theorem edge_ok : ∀ i : Fin 71, ∀ l : Fin 25, i.val=70 ∨ l.val=24 → U i l = 0 := by
  intro i l
  exact (accepted i l).2.2

theorem ready : support.all (fun p => decide
    (p.1 < 64 ∧ p.2 < 22 ∧ U p.1 p.2 ≤ 9*10^9)) = true := by
  decide +kernel

#print axioms witnessed
#print axioms cost_ok
#print axioms ready
end
end Bypass21.Table
