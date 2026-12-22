module
public import TrackGrams.RawGram
import all TrackGrams.RawGram
public import TrackGrams.Flatten
import all TrackGrams.Flatten
public import TrackGrams.OptionSweep
import all TrackGrams.OptionSweep
public import TrackGrams.FrameProof
import all TrackGrams.FrameProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def RawGram.matrix (g : RawGram) (d : ℕ) := row g.get (triangle d 0)

structure GramOK (u : ℕ → RawGram) : Prop where
  good : ∀ c < 3, ∀ n < 8,
    modeGram n (gramDim c) = (u (8*c+n)).matrix (gramDim c) ∧ (modeGram n (gramDim c)).all ok=true

theorem RawGram.correct {g : RawGram} {m : Box} {d : ℕ}
    (h : g.test m (triangle d 0)=true) :
    m = g.matrix d ∧ m.all ok=true := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  have E : m.size=triangle d 0 := of_decide_eq_true s
  constructor
  · refine arr_eq (E.trans (row_size _ _).symm) ?_
    intro i hi
    have H := hi.trans_eq E
    obtain ⟨l,u⟩ := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp t i (List.mem_range.mpr H))).2
    rw [RawGram.matrix,row_get _ H]
    exact ibox_eq l u
  · apply all_at
    intro i hi
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp t i (List.mem_range.mpr (hi.trans_eq E)))).1

theorem gram_literal {u : ℕ → RawGram} (h : Table.Valid RawGram gramTestAt 0 24 u) :
    GramOK u := by
  constructor
  intro c hc n hn
  have H := h (8*c+n) (Nat.zero_le _) (by omega)
  rw [gramTestAt,show (8*c+n)/8=c by omega,show (8*c+n)%8=n by omega] at H
  exact RawGram.correct H

end TrackGrams
