module
public import SPAnalysis.OrbitImageData
import all SPAnalysis.OrbitImageData
@[expose] public section


namespace SPA.Global
open ThreeBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
attribute [local irreducible] mapPoints dampingArray coordinateResult coordinateError inputBox Array.ofFn

private theorem atFn {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (r : ℕ) (hr : r<n) :
    (Array.ofFn f)[r]! = f ⟨r,hr⟩ := by
  rw [getElem!_pos _ r (by simpa only [Array.size_ofFn] using hr),Array.getElem_ofFn]

private theorem bindSome {a : Option α} {g : α → Option β} {v : β}
    (h : (a >>= g)=some v) : ∃ z,a=some z ∧ g z=some v := by
  cases a with | none => contradiction | some z => exact ⟨z,rfl,h⟩

theorem image_trace {m : OrbitMatrices} {d : Domain} {b o : Box} {iv : I}
    (run : orbitImage m d b=some (o,iv)) : Nonempty (ImageTrace m d b o) := by
  unfold orbitImage at run
  obtain ⟨v,ev,s⟩ := bindSome run
  obtain ⟨X,ex,s⟩ := bindSome s
  obtain ⟨C,ec,s⟩ := bindSome s
  obtain ⟨H,eh,s⟩ := bindSome s
  obtain ⟨R,er,s⟩ := bindSome s
  obtain ⟨Y,ey,s⟩ := bindSome s
  obtain ⟨D,ed,s⟩ := bindSome s
  obtain ⟨E,ee,s⟩ := bindSome s
  obtain ⟨J,ej,s⟩ := bindSome s
  obtain ⟨_,_,s⟩ := bindSome s
  obtain ⟨_,_,out⟩ := bindSome s
  have oo := congrArg Prod.fst (Option.some.inj out)
  let damp := dampingArray m v X C H R
  let es := Array.ofFn fun r : Fin 64 => coordinateError m v damp D E J r.val
  change (Array.ofFn (fun r : Fin 64 => coordinateResult m damp Y r.val es[r.val]!))=o at oo
  obtain ⟨inp⟩ := inputTrace ev
  refine ⟨⟨v,inp,X,C,H,R,Y,D,E,J,ex,ec,eh,er,ey,ed,ee,ej,oo ▸ Array.size_ofFn,?_⟩⟩
  intro r hr
  rw [←oo,atFn _ r hr]
  change coordinateResult m damp Y r ((Array.ofFn _)[r]!)=_
  rw [atFn _ r hr]

end SPA.Global
