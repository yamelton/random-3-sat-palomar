module
public import TrackGrams.ModeInput
import all TrackGrams.ModeInput
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def packCell (sn damp weight j : ℕ) :=
  rawBound sn (digit damp j) (digit weight j)

def packIndex (T p n b : ℕ) :=
  Nat.add (Nat.mul (Nat.add (Nat.mul p 8) n) T) b

def packTest (code T : ℕ) (f : ℕ → Frame) (s : ℕ → Slice) (u : ℕ → ℕ) (i z : ℕ) :=
  let p := Nat.div i (Nat.mul 8 T)
  let n := Nat.mod (Nat.div i T) 8
  let b := Nat.mod i T
  let sn := zeroVal T s p n
  let t := s (Nat.add (Nat.add (Nat.mul p (span T)) (Nat.mul n T)) b)
  let w := u (Nat.add (Nat.mul 12 n) b)
  Nat.ble (f p).dim (gramDim code) && blockOK 64 (packCell sn t.damps w) z

structure Run where
  code : ℕ
  T : ℕ
  frames : ℕ → Frame
  slices : ℕ → Slice
  packs : ℕ → ℕ

def Run.work (r : Run) (c : Catalog) : Work := ⟨c,r.code,r.T⟩

def Run.trial (r : Run) (c : Catalog) (p : ℕ) : Trial :=
  ⟨r.work c,r.frames p,dampingData r.T r.slices p,
    fun n b => r.packs (packIndex r.T p n b)⟩

structure Run.Checked (r : Run) (c : Catalog) (count : ℕ) : Prop where
  work : (r.work c).OK
  damp : Table.Valid Slice (sliceTest r.T c.nodes r.frames) 0 (count*span r.T) r.slices
  pack : Table.Valid ℕ (packTest r.code r.T r.frames r.slices c.weights) 0 (count*8*r.T) r.packs

theorem Run.Checked.atPack {r : Run} {c : Catalog} {count p n b : ℕ}
    (h : r.Checked c count) (hp : p < count) (hn : n < 8) (hb : b<r.T) :
    (r.frames p).dim ≤ gramDim r.code ∧
    blockOK 64 (packCell (zeroVal r.T r.slices p n)
      (r.slices (p*span r.T+n*r.T+b)).damps (c.weights (12*n+b)))
        (r.packs (packIndex r.T p n b))=true := by
  let i := packIndex r.T p n b
  have K : r.T=8 ∨ r.T=12 := h.work.duration
  have I : i=(p*8+n)*r.T+b := rfl
  have E : i<count*8*r.T ∧ i/(8*r.T)=p ∧ i/r.T%8=n ∧ i%r.T=b := by
    rcases K with k|k <;> rw [k] at I hb ⊢ <;> omega
  have V := h.pack i (Nat.zero_le _) E.1
  simp only [packTest,show Nat.div i (Nat.mul 8 r.T)=p from E.2.1,
    show Nat.mod (Nat.div i r.T) 8=n from E.2.2.1,show Nat.mod i r.T=b from E.2.2.2,
    Bool.and_eq_true,Nat.ble_eq] at V
  exact V

theorem Run.Checked.ok {r : Run} {c : Catalog} {count p : ℕ}
    (h : r.Checked c count) (hp : p < count) (guard : ScalarGuard (r.frames p)) :
    (r.trial c p).OK := by
  have K : r.T=8 ∨ r.T=12 := h.work.duration
  have Z := h.atPack hp (show 0<8 by decide) (show 0<r.T by omega)
  refine ⟨h.work,guard,Z.1,slice_correct K hp h.damp,?_⟩
  intro n hn j hj
  change j<64*r.T at hj
  have H := h.atPack hp hn (show j/64<r.T by omega)
  exact block_ok H.2 (show j%64<64 by omega)

end TrackGrams
