module
public import TrackOrbitPanel.Scatter
import all TrackOrbitPanel.Scatter
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
set_option maxHeartbeats 60000
set_option Elab.async false
set_option maxRecDepth 8192

structure LowRow where
  a : Band
  c : Band
  w : Band
  tail : ℕ
  deriving Inhabited, Repr

def LowRow.test (b : Basis) (i : ℕ) (u : LowRow) :=
  let n := i/65
  let j := i%65
  let p := b.rows n j
  let s := scatterAll b.t p 256
  u.a.matches s.a && u.c.matches s.c && u.w.same 64 (weighted b n j) &&
    ((realAt p 256).abs.add (imAt p).abs).grid.h.same (Z.pos u.tail)

def LowRow.Correct (i : ℕ) (u : LowRow) : Prop :=
  (∀ r<64,(u.a.get r).asI=refA r i ∧ (u.c.get r).asI=refC r i ∧
    (u.w.get r).asI=refW i r) ∧ (u.tail:ℤ)=(toGrid nodes[i]!.tail).hi

theorem LowRow.checked {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {i : ℕ} (hi : i<1235) {u : LowRow} (h : test b i u=true) : Correct i u := by
  let n := i/65
  let j := i%65
  have hn : n<19 := by change i/65<19; omega
  have hj : j<65 := by change i%65<65; omega
  have hj' : j<513 := by omega
  have hnn : n≤18 := by omega
  have hjj : j≤64 := by omega
  let p := b.rows n j
  let s := scatterAll b.t p 256
  change (u.a.matches s.a && u.c.matches s.c && u.w.same 64 (weighted b n j) &&
      ((realAt p 256).abs.add (imAt p).abs).grid.h.same (Z.pos u.tail))=true at h
  simp only [Bool.and_eq_true,Z.same_iff,Z.val_pos] at h
  obtain ⟨⟨⟨ha,hc⟩,hw⟩,ht⟩ := h
  obtain ⟨ea,ec⟩ := scatterAll_ok hb D hn hj le_rfl
  constructor
  · intro r hr
    have qa := ea.extract ha (fun i _ => (D.sum_bounds hnn hjj i).1) hr
    have qc := ec.extract hc (fun i _ => (D.sum_bounds hnn hjj i).2) hr
    have qw := (Band.same_eq hw hr).trans (weighted_eq hb D hn hj' hr)
    simp only [refA,refC,refW,nodes,TrackGrams.get_ofFn _ hi,TrackGrams.ref_coeff _ _ _ hr,
      TrackGrams.ref_curv _ _ _ hr,TrackGrams.ref_weight _ _ _ hr]
    exact ⟨qa,qc,qw⟩
  · rw [nodes,TrackGrams.get_ofFn _ hi]
    exact ht.symm.trans (tailWord_eq hb hn hj')

end OrbitPanel


