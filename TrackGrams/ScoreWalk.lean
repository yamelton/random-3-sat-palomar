module
public import TrackGrams.CellStep
import all TrackGrams.CellStep
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem Trial.OK.block_eq {e : Trial} (h : e.OK) {n r c q k : ℕ} {u : ModeTerm}
    (hn : n<8) (v : e.ModeOK n u) (hr : r<e.frame.dim) (hc : c<e.frame.dim)
    (hq : q<e.w.T) (hk : k≤64) {s : Score} (p : ok s.value=true) :
    let a := Score.block (e.packs n q) (e.w.batch n r q) (e.w.batch n c q) s k
    walk (addCellTerm r c) u.cells s.value (64*q) k = a.value ∧ ok a.value=true := by
  dsimp only
  induction k with
  | zero => rw [walk_zero]; exact ⟨rfl,p⟩
  | succ k ih =>
    obtain ⟨A,B⟩ := ih (by omega)
    have H : 64*q+k < e.w.cells := by change 64*q+k<64*e.w.T; omega
    rw [walk_succ,A]
    let t := Score.block (e.packs n q) (e.w.batch n r q) (e.w.batch n c q) s k
    have X := h.cell_eq hn H hr hc (v.cells _ H) B
    rw [←Score.single_eq e n r c q k hk] at X
    exact X

theorem Trial.OK.sweep_eq {e : Trial} (h : e.OK) {n r c m : ℕ} {u : ModeTerm}
    (hn : n<8) (v : e.ModeOK n u) (hr : r<e.frame.dim) (hc : c<e.frame.dim)
    (hm : m≤e.w.T) {s : Score} (p : ok s.value=true) :
    let a := Score.sweep e n r c s m
    walk (addCellTerm r c) u.cells s.value 0 (64*m) = a.value ∧ ok a.value=true := by
  dsimp only
  induction m with
  | zero => rw [mul_zero,walk_zero]; exact ⟨rfl,p⟩
  | succ m ih =>
    obtain ⟨A,B⟩ := ih (by omega)
    rw [Nat.mul_succ,walk_add,A,zero_add]
    exact h.block_eq hn v hr hc hm le_rfl B

theorem Trial.OK.fold_eq {e : Trial} (h : e.OK) {n r c : ℕ} {u : ModeTerm}
    (hn : n<8) (v : e.ModeOK n u) (hr : r<e.frame.dim) (hc : c<e.frame.dim)
    {x : I} (p : ok x=true) :
    u.cells.foldl (addCellTerm r c) x = (Score.sweep e n r c (Score.ofI x) e.w.T).value := by
  have B : ok (Score.ofI x).value=true := by rw [Score.ofI_eq]; exact p
  have E := (h.sweep_eq hn v hr hc le_rfl B).1
  rw [Score.ofI_eq] at E
  rw [walk_all _ _ _ v.size]
  exact E

end TrackGrams
