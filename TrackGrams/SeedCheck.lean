module
public import TrackGrams.SeedCore
import all TrackGrams.SeedCore
public import TrackGrams.CellBound
import all TrackGrams.CellBound
@[expose] public section


namespace TrackGrams.Seed
open SPA SPA.Global SPA.ThreeBox
open OrbitPanel (R Z)
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def score (u : ℕ → RawGram) (i : ℕ) (v : RawGram) :=
  testAll 153 (fun j => (item v j).good) &&
  testAll 17 (fun r => testAll (r+1) (fun c =>
    (element u (i%8) r c).same (item v (triangle r c))))

theorem score_eq {u : ℕ → RawGram} (h : Verified u) {i : ℕ} (hl : 8 ≤ i) (hu : i < 16)
    {v : RawGram} (ht : score u i v = true) : gramTestAt i v = true := by
  obtain ⟨hg,hs⟩ := Bool.and_eq_true_iff.mp ht
  have he : modeGram (i%8) 17 = row v.get (triangle 17 0) := by
    refine triangle_eq (fun r hr c hc => ?_)
    have e := test_all (test_all hs r hr) c (by omega)
    rw [R.same_iff,elem_eq h (by omega) hr (by omega),item_eq] at e
    exact e
  have hd : gramDim (i/8)=17 := by rw [show i/8=1 by omega]; rfl
  rw [gramTestAt,hd,he,RawGram.test,Bool.and_eq_true]
  refine ⟨decide_eq_true (row_size _ _),List.all_eq_true.mpr ?_⟩
  intro j hj
  have hj' := List.mem_range.mp hj
  have hg' := test_all hg j hj'
  rw [R.good_eq,item_eq] at hg'
  rw [row_get _ hj',Bool.and_eq_true]
  exact ⟨hg',decide_eq_true ⟨rfl,rfl⟩⟩

theorem transfer (u : ℕ → RawGram) (h : Verified u) (a b : ℕ) (hl : 8 ≤ a) (hu : b ≤ 16)
    (f : ℕ → RawGram) (hs : Table.Valid RawGram (score u) a b f) :
    Table.Valid RawGram gramTestAt a b f := by
  intro i hi hj
  exact score_eq h (by omega) (by omega) (hs i hi hj)

open Lean

def scorePlan : Table.Plan :=
  {GramCells.plan with test:=mkApp (mkConst `TrackGrams.Seed.score) (mkConst `TrackGrams.Seeds.table)}

def group (a b : ℕ) : CoreM Unit := do
  let t ← IO.monoMsNow
  let p := GramCells.plan
  let v ← Table.build scorePlan GramCells.make a b
  let le (x y : ℕ) := mkApp2 (mkConst `Nat.le_of_ble_eq_true) (mkRawNatLit x) (mkRawNatLit y)
  let pf := mkApp8 (mkConst `TrackGrams.Seed.transfer)
    (mkConst `TrackGrams.Seeds.table) (mkConst `TrackGrams.Seeds.valid)
    (mkRawNatLit a) (mkRawNatLit b) (mkApp (le 8 a) Table.reflTrue)
    (mkApp (le b 16) Table.reflTrue) v.tree v.proof
  p.register a b (p.treeKey a) (p.proofKey a) {v with proof:=pf}
  IO.println s!"{p.tag} [{a},{b}) {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

#print axioms transfer
end TrackGrams.Seed
