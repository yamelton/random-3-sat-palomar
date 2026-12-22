module
public import TrackGrams.Signed
import all TrackGrams.Signed
public import TrackGrams.Walk
import all TrackGrams.Walk
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem add_zero_box {x : I} (h : ok x=true) : add x zero=x := by
  rw [add_eq h within_zero.1]
  simp [zero,whole]

theorem apply_cell {x : I} (h : ok x=true) {r c : ℕ} {u : CellTerm}
    {m : ℕ} (v : BoundOK u.bound m)
    (A : ok u.row[r]! = true) (B : ok u.row[c]! = true) :
    addCellTerm r c x u = add x (mul (mul (point m) u.row[r]!) u.row[c]!) := by
  unfold addCellTerm
  by_cases P : 0 < u.bound.lo
  · rw [if_pos P,←v.lo,Int.toNat_of_nonneg P.le]
    simp only [lowerPt,v.valid,if_true,point]
  have Z : m=0 := by have := v.lo; omega
  rw [if_neg P,Z,show point ↑(0:ℕ)=zero from rfl,zero_mul_box A,zero_mul_box B,add_zero_box h]

def Score.single (e : Trial) (n r c j : ℕ) (s : Score) :=
  s.add (((e.w.avg n j r).scale (e.bound n j)).prod (e.w.avg n j c))

theorem Score.single_eq (e : Trial) (n r c q i : ℕ) (hi : i<64) (s : Score) :
    Score.cell (e.packs n q) (e.w.batch n r q) (e.w.batch n c q) i s =
    Score.single e n r c (64*q+i) s := by
  simp only [Score.single,Trial.bound,Work.avg,getAvg,
    show Nat.div (64*q+i) 64=q by change (64*q+i)/64=q; omega,
    show Nat.mod (64*q+i) 64=i by change (64*q+i)%64=i; omega]
  rfl

theorem Trial.OK.avg {e : Trial} (h : e.OK) {n j r : ℕ} (hn : n<8) (hj : j<e.w.cells)
    (hr : r<e.frame.dim) :
    (e.w.avg n j r).lo≤(e.w.avg n j r).hi :=
  (h.work.book.averages.good n hn j (hj.trans_le h.work.cells) r
    ((hr.trans_le h.dims).trans_le h.work.dim.2)).2

theorem Trial.OK.cell_eq {e : Trial} (h : e.OK) {n r c j : ℕ} {u : CellTerm}
    (hn : n<8) (hj : j<e.w.cells) (hr : r<e.frame.dim) (hc : c<e.frame.dim)
    (v : e.CellOK n j u) {s : Score} (p : ok s.value=true) :
    addCellTerm r c s.value u=(Score.single e n r c j s).value ∧
      ok (Score.single e n r c j s).value=true := by
  have X := h.avg hn hj hr
  have Y := h.avg hn hj hc
  have R : u.row[r]! =  (e.w.avg n j r).value := by
    rw [v.row,Work.vector,row_get _ (hr.trans_le h.dims)]
  have C : u.row[c]! =  (e.w.avg n j c).value := by
    rw [v.row,Work.vector,row_get _ (hc.trans_le h.dims)]
  have A : ok u.row[r]! = true := by rw [R]; exact SignedBox.valid X
  have B : ok u.row[c]! = true := by rw [C]; exact SignedBox.valid Y
  obtain ⟨L,Q⟩ := SignedBox.scale_eq X (e.bound n j)
  obtain ⟨M,U⟩ := SignedBox.prod_eq Q Y
  rw [apply_cell p v.bound A B,R,C,L,M]
  exact Score.add_spec p U

end TrackGrams
