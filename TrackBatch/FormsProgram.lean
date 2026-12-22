module
public import TrackBatch.FormsGenerator
import all TrackBatch.FormsGenerator
@[expose] public section


/-! Compile each fixed sheet into a symbolic expression in the one
varying price word. Conversion checks equality of functions before any
particular price row is instantiated. -/
namespace TrackBatch.Forms
open TrackPower

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem programRow (f s : Nat) (xs : Parts) (prices : Nat → Nat) (i w : Nat)
    (g : Nat → Nat) (hg : g = fun p => fullWord p xs) (p : Nat) (he : prices i = p)
    (hp : priceFits s p = true)
    (hz : Dense.assemble 64 (entries f p (g p)) 100 0 = (w,true)) :
    FormRow f s xs prices i w := by
  subst g p
  exact ⟨hp,hz⟩

namespace Generation
open Lean Index.Build

def programName (tag : String) := candidates tag ++ `multiply

def symbolic (tag : String) (s : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let name := programName tag
  let parts := partName tag
  let mask := nat 4294967295
  let add := fun u v => mkApp2 (mkConst ``Nat.add) u v
  let mut blocks := #[]
  for i in [0:(s+199)/200] do
    let mut group ← readDefinition (Name.num parts i)
    let mut terms := #[]
    for _ in [i*200:min s (i*200+200)] do
      unless group.isAppOfArity ``List.cons 3 do throwError "incomplete sheet block"
      let x := group.appFn!.appArg!
      let j ← readRaw x.appFn!.appArg!
      let p := mkApp2 (mkConst ``Nat.land)
        (mkApp2 (mkConst ``Nat.shiftRight) (mkBVar 0) (nat (32*j))) mask
      terms := terms.push (mkApp2 (mkConst ``Nat.mul) p x.appArg!)
      group := group.appArg!
    blocks := blocks.push (terms.foldr add (nat 0))
  let body := mkLambda `p .default nTy (blocks.foldr add (nat 0))
  let ty := natTo nTy
  define name ty body
  let value := mkLambda `p .default nTy (mkApp2 (mkConst ``fullWord) (mkBVar 0) (mkConst parts))
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name) value
  prove (name ++ `ok) goal (refl ty (mkConst name))
  IO.println s!"window {tag} symbolic multiplication checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def proveRow (tag : String) (f s k : Nat) (pf : Name) : CoreM Value := do
  let row := payload (candidates tag) k
  let w := mkConst row
  let p ← readDefinition (Name.num (prices tag) k)
  let parts := mkConst (partName tag)
  let ps := mkConst (prices tag)
  let g := programName tag
  let pairTy := mkApp2 (mkConst ``Prod [.zero,.zero]) nTy (mkConst ``Bool)
  let pair := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nTy (mkConst ``Bool) w (bool true)
  let pr := mkAppN (mkConst ``programRow) #[nat f,nat s,parts,ps,nat k,w,
    mkConst g,mkConst (g ++ `ok),p,refl nTy p,trueRefl,refl pairTy pair]
  let ty := mkApp6 (mkConst ``FormRow) (nat f) (nat s) parts ps (nat k) w
  prove pf ty pr
  return ⟨w,mkConst pf⟩

def fastReplay (tag : String) (r s f : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  symbolic tag s
  let name := candidates tag
  let parts := mkConst (partName tag)
  let ps := mkConst (prices tag)
  let pr := mkApp4 (mkConst ``FormRow) (nat f) (nat s) parts ps
  let mut values := #[]
  for k in [:r] do
    let out ← proveRow tag f s k (payload name k ++ `ok)
    values := values.push out
    if k == 0 || k%100 == 99 then
      IO.println s!"window {tag}: {k+1}/{r} forms in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let combined ← assemble nTy pr values 0 0 r
  let spec := mkApp5 (mkConst ``Index.Segment) nTy pr (nat 0) (nat r) (mkConst (name ++ `words))
  prove (name ++ `words ++ `ok) spec combined.proof
  IO.println s!"window {tag}: {r} forms checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Generation
end TrackBatch.Forms
