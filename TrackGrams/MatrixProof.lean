module
public import TrackGrams.Triangle
import all TrackGrams.Triangle
public import TrackGrams.ScoreWalk
import all TrackGrams.ScoreWalk
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem Trial.initial_eq (e : Trial) {r : ℕ} (hr : r<e.frame.dim) (c : ℕ) :
    initialEntry e.frame.sigma e.frame.tau e.base e.frame.coords r c=e.diagonal r c := by
  rw [initialEntry,Trial.diagonal,e.frame.coords_get hr]

theorem Trial.OK.correct_term {e : Trial} (h : e.OK) {n r c : ℕ} {u : ModeTerm}
    (v : e.ModeOK n u) (hr : r<e.frame.dim) (hc : c≤r) :
    mul u.diff u.gram[triangle r c]! = e.correction r c n := by
  rw [v.diff,v.gram,Work.gram,RawGram.matrix,row_get _ (triangle_lt (hr.trans_le h.dims) hc)]
  rfl

theorem Trial.OK.matrix_prefix {e : Trial} (h : e.OK) {r c : ℕ} (hr : r<e.frame.dim)
    (hc : c≤r) {m : Array ModeTerm} (v : e.ModesOK m) {n : ℕ} (hn : n≤8)
    (p : (matrixAt e r c n).good=true) :
    walk (addModeTerm r c) m (e.diagonal r c) 0 n = (matrixAt e r c n).score.value := by
  induction n with
  | zero =>
    rw [walk_zero]
    exact (Score.ofI_eq _).symm
  | succ n ih =>
    let s := matrixAt e r c n
    let x := sub s.score.value (e.correction r c n)
    change (s.good && ok x)=true at p
    obtain ⟨P,Q⟩ := Bool.and_eq_true_iff.mp p
    have U := v.2 n hn
    rw [walk_succ,zero_add,ih (by omega) P,addModeTerm,h.correct_term U hr hc]
    exact h.fold_eq hn U hr (hc.trans_lt hr) Q

theorem Trial.OK.entry {e : Trial} (h : e.OK) {r c : ℕ} (hr : r<e.frame.dim)
    (hc : c≤r) {m : Array ModeTerm} (v : e.ModesOK m)
    {x : RawEntry} (p : x.test e r c=true) :
    m.foldl (addModeTerm r c)
      (initialEntry e.frame.sigma e.frame.tau e.base e.frame.coords r c) = x.value := by
  obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨l,u⟩ := of_decide_eq_true b
  rw [e.initial_eq hr c,walk_all _ _ _ v.1,h.matrix_prefix hr hc v le_rfl g]
  exact ibox_eq l u

theorem matrix_literal {t : ℕ → Trial} {p count : ℕ} (hp : p<count)
    (h : (t p).OK) {m : Array ModeTerm} (v : (t p).ModesOK m)
    {u : ℕ → RawEntry} (H : Table.Valid RawEntry (matrixTest t) 0 (153*count) u) :
    checkedMatrix (t p).frame.sigma (t p).frame.tau (t p).base (t p).frame.coords m =
      matrixEntries u p (t p).frame.dim := by
  rw [checkedMatrix,Frame.coords_size,matrixEntries]
  apply triangle_eq
  intro r hr c hc
  have B := hr.trans_le (h.dims.trans h.work.dim.2)
  have D : triangle r c<153 := triangle_lt B hc
  let i := p*153+triangle r c
  have Y := H i (Nat.zero_le _) (by unfold i; omega)
  rw [matrixTest,show Nat.div i 153=p by change i/153=_; unfold i; omega,
    show Nat.mod i 153=triangle r c by change i%153=_; unfold i; omega,
    row_number (show r≤16 by omega) hc] at Y
  rw [show Nat.ble (t p).frame.dim r=false from Bool.eq_false_iff.mpr
      (fun z => hr.not_ge (Nat.ble_eq.mp z)),cond_false,
    show Nat.sub (triangle r c) (triangle r 0)=c by
      change triangle r c-triangle r 0=c; unfold triangle; omega] at Y
  exact h.entry hr hc v Y

end TrackGrams
