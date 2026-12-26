module
public import TrackBatch.FormsProgram
import all TrackBatch.FormsProgram
@[expose] public section


/-! Price extraction in groups. Consecutive scalar positions share a
short intermediate word. The grouping is valid for any packed input,
including the final group of a partially filled row. -/
namespace TrackBatch.Forms
open TrackPower

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def compact (w k p i : Nat) :=
  let start := Nat.mul (Nat.div i k) k
  let mask := Nat.sub (Nat.shiftLeft 1 (Nat.mul w k)) 1
  let z := Nat.land (Nat.shiftRight p (Nat.mul w start)) mask
  Dense.digit w z (Nat.mod i k)

theorem compact_eq (w k p i : Nat) (hk : 0 < k) : compact w k p i = Dense.digit w p i := by
  change ((((p >>> (w*(i/k*k))) &&& ((1 <<< (w*k))-1)) >>> (w*(i%k))) &&& (2^w-1)) =
    ((p >>> (w*i)) &&& (2^w-1))
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · have hl : w*(i%k)+j < w*k := by
      have hh := Nat.mul_le_mul_left w (show i%k+1 ≤ k from Nat.mod_lt _ hk)
      rw [Nat.mul_succ] at hh
      omega
    have he : w*(i/k*k)+(w*(i%k)+j) = w*i+j := by
      rw [← Nat.add_assoc,← Nat.mul_add,Nat.mul_comm (i/k) k,Nat.div_add_mod]
    simp [hj,hl,he]
  · simp [hj]

def compactTerm (p : Nat) (x : Cell) := Nat.mul (compact 32 200 p x.1) x.2

noncomputable def compactSum (p : Nat) (xs : Parts) := accumulate (accumulate (compactTerm p)) xs

theorem compact_checked (xs : Parts) (g : Nat → Nat) (he : g = fun p => compactSum p xs) :
    g = fun p => fullWord p xs := by
  rw [he]
  funext p
  have hh : compactTerm p = extend p := by
    funext x
    unfold compactTerm extend priceAt
    rw [compact_eq _ _ _ _ (by decide)]
  rw [compactSum,hh,fullWord]


/-- A group whose smallest index is past the end of the price word makes
no contribution. The minimum uses a conservative sentinel for long lists. -/
def firstIndex (xs : List Cell) : Nat := xs.foldr (fun x i => min x.1 i) 10000

def selectBlock (tail value : Nat) : Nat := bif Nat.beq tail 0 then 0 else value

noncomputable def blockValue (p : Nat) (xs : List Cell) :=
  selectBlock (Nat.shiftRight p (Nat.mul 32 (firstIndex xs)))
    (accumulate (compactTerm p) xs)

private theorem vanishes {p a : Nat} (h : p >>> (32*a) = 0) {xs : List Cell}
    (hxs : a ≤ firstIndex xs) : accumulate (compactTerm p) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a ≤ min x.1 (firstIndex xs) at hxs
    obtain ⟨hl,hr⟩ := le_min_iff.mp hxs
    have hz : p >>> (32*x.1) = 0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
      rw [hk,Nat.mul_add,Nat.shiftRight_add,h]
      simp
    change compactTerm p x + accumulate (compactTerm p) xs = 0
    rw [ih hr,Nat.add_zero,compactTerm,compact_eq _ _ _ _ (by decide)]
    change ((p >>> (32*x.1)) &&& (2^32-1)) * x.2 = 0
    simp [hz]

theorem blockValue_eq (p : Nat) : blockValue p = accumulate (compactTerm p) := by
  funext xs
  unfold blockValue selectBlock
  cases h : Nat.beq (p >>> (32*firstIndex xs)) 0 with
  | false => rfl
  | true => exact (vanishes (Nat.eq_of_beq_eq_true h) (le_refl _)).symm

noncomputable def trimmedSum (p : Nat) (xs : Parts) := accumulate (blockValue p) xs

theorem trimmed_checked (xs : Parts) (g : Nat → Nat) (he : g = fun p => trimmedSum p xs) :
    g = fun p => fullWord p xs := by
  refine compact_checked xs g ?_
  rw [he]
  funext p
  rw [trimmedSum,blockValue_eq]
  rfl

namespace Generation
open Lean Index.Build

def blocks (tag : String) (s : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let name := programName tag
  let parts := partName tag
  let mask := nat 4294967295
  let large := nat ((1<<<6400)-1)
  let add := fun u v => mkApp2 (mkConst ``Nat.add) u v
  let mut terms := #[]
  for i in [0:(s+199)/200] do
    let mut group ← readDefinition (Name.num parts i)
    let tail := mkApp2 (mkConst ``Nat.shiftRight) (mkBVar 0) (nat (6400*i))
    let z := mkApp2 (mkConst ``Nat.land) tail large
    let mut row := #[]
    for _ in [i*200:min s (i*200+200)] do
      unless group.isAppOfArity ``List.cons 3 do throwError "incomplete sheet block"
      let x := group.appFn!.appArg!
      let j ← readRaw x.appFn!.appArg!
      let p := mkApp2 (mkConst ``Nat.land)
        (mkApp2 (mkConst ``Nat.shiftRight) z (nat (32*(j%200)))) mask
      row := row.push (mkApp2 (mkConst ``Nat.mul) p x.appArg!)
      group := group.appArg!
    terms := terms.push (mkApp2 (mkConst ``selectBlock) tail (row.foldr add (nat 0)))
  let body := mkLambda `p .default nTy (terms.foldr add (nat 0))
  let ty := natTo nTy
  define name ty body
  let value := mkLambda `p .default nTy (mkApp2 (mkConst ``fullWord) (mkBVar 0) (mkConst parts))
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name) value
  let proof := mkApp3 (mkConst ``trimmed_checked) (mkConst parts) (mkConst name) (refl ty (mkConst name))
  prove (name ++ `ok) goal proof
  IO.println s!"window {tag} blocked multiplication checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Generation
end TrackBatch.Forms
