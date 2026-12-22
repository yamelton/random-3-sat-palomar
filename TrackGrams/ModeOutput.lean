module
public import TrackGrams.ModeInput
import all TrackGrams.ModeInput
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem tabulate_spec {α : Type} [Inhabited α] {n : ℕ} {f : ℕ → Option α}
    (P : ℕ → α → Prop) (h : ∀ i < n, ∃ y, f i = some y ∧ P i y) :
    ∃ a, tabulateM n f = some a ∧ a.size=n ∧ ∀ i<n, P i a[i]! := by
  let g (i : ℕ) := (f i).getD default
  have E (i : ℕ) (hi : i<n) : f i = some (g i) ∧ P i (g i) := by
    obtain ⟨y,e,p⟩ := h i hi
    have H : g i=y := by unfold g; rw [e]; rfl
    rw [H]
    exact ⟨e,p⟩
  refine ⟨row g n,tabulate_ok (fun i hi => (E i hi).1),row_size _ _,?_⟩
  intro i hi
  rw [row_get _ hi]
  exact (E i hi).2

theorem Work.mode_regular (w : Work) {n : ℕ} (h : n<8) :
    (w.mode n).gram=w.gram n ∧
    (w.mode n).averages=row (w.vector n) w.cells ∧
    (w.mode n).weight=row (fun j => point (w.weight n j)) w.cells := by
  simp only [Work.mode,if_neg (show n≠8 by omega)]
  exact ⟨trivial,trivial,trivial⟩

theorem Trial.OK.cell_one {e : Trial} (h : e.OK) {c : SpectralInput}
    (v : e.frame.capsOK c=true) {n j : ℕ} (hn : n<8) (hj : j<e.w.cells) :
    ∃ y, cellTerm e.frame.sigma e.frame.tau e.frame.rate (e.sn n) e.frame.meshError
      (e.w.mode n) (e.values c n) j = some y ∧ e.CellOK n j y := by
  have L : e.w.len n = e.w.cells := if_neg (by omega)
  obtain ⟨a,A,G⟩ := e.value_get v (show j < e.w.len n+1 by omega)
  obtain ⟨b,B,H⟩ := e.value_get v (show j+1 < e.w.len n+1 by omega)
  obtain ⟨Y,U⟩ := shift_correct e.frame a b
  let z := max a b + e.frame.error
  let x := cellBox (e.damping.atZero n) (damp e.frame z) (e.w.weight n j)
  have D := damp_correct h.scalars z
  have K := h.damping.cell n hn j hj
  rw [G,H,U] at K
  have J := bound_correct D (e.damping.atZero n) (e.w.weight n j)
  rw [K,h.packs n hn j hj] at J
  obtain ⟨_,R,W⟩ := e.w.mode_regular hn
  refine ⟨⟨x,e.w.vector n j⟩,?_,J,rfl⟩
  rw [cellTerm,A,B,Y,W,R,row_get _ hj,row_get _ hj]
  change (do guard (ok x); return CellTerm.mk x (e.w.vector n j)) = _
  simp only [show ok x=true from J.valid,guard,if_true,pure_bind]
  rfl

theorem Trial.OK.mode_one {e : Trial} (h : e.OK) {c : SpectralInput}
    (v : e.frame.capsOK c=true) {n : ℕ} (hn : n<8) :
    ∃ y, modeTerm e.frame.sigma e.frame.tau e.frame.rate (e.sn n) e.base e.frame.meshError
      (e.w.mode n) (e.values c n) = some y ∧ e.ModeOK n y := by
  obtain ⟨G,A,_⟩ := e.w.mode_regular hn
  have S : (e.w.mode n).averages.size=e.w.cells := by rw [A,row_size]
  obtain ⟨cells,C,L,H⟩ := tabulate_spec (e.CellOK n) (fun _ hj => h.cell_one v hn hj)
  refine ⟨⟨sub (e.sn n) e.base,(e.w.mode n).gram,cells⟩,?_,rfl,G,L,H⟩
  rw [modeTerm,S,C]
  rfl

theorem Trial.OK.modes {e : Trial} (h : e.OK) {c : SpectralInput}
    (v : e.frame.capsOK c=true) :
    ∃ m, tabulateM 8 (fun n => modeTerm e.frame.sigma e.frame.tau e.frame.rate
      (row e.sn 9)[n]! (row e.sn 9)[8]! c.meshError e.w.tables[n]! (e.sums c)[n]!)=some m ∧
      e.ModesOK m := by
  refine tabulate_spec e.ModeOK ?_
  intro n hn
  have H : n<9 := by omega
  rw [row_get _ H,row_get _ (by decide : 8<9),(Frame.caps_end v).2,
    e.w.table_get H,e.sum_get c H]
  exact h.mode_one v hn

end TrackGrams
