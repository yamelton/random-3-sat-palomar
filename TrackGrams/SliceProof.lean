module
public import TrackGrams.Slice
import all TrackGrams.Slice
public import TrackGrams.CellBound
import all TrackGrams.CellBound
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def gapVal (nodes : ℕ → RawNode) (r : Frame) (n j : ℕ) :=
  rawGap r (nodes (769*n+j))

structure DampingData where
  atZero : ℕ → ℕ
  cell : ℕ → ℕ → ℕ

def dampingData (T : ℕ) (src : ℕ → Slice) (p : ℕ) : DampingData :=
  ⟨zeroVal T src p,cellVal T src p⟩

structure DampingAgrees (T : ℕ) (nodes : ℕ → RawNode) (r : Frame) (d : DampingData) : Prop where
  atZero : ∀ n < 9, rawDamp r (gapVal nodes r n 0) = d.atZero n
  cell : ∀ n < 8, ∀ j < 64*T,
    rawDamp r (shiftGap r (gapVal nodes r n j) (gapVal nodes r n (j+1))) = d.cell n j

theorem slice_correct {T count p : ℕ} {nodes : ℕ → RawNode}
    {frames : ℕ → Frame} {src : ℕ → Slice}
    (hT : T=8 ∨ T=12) (hp : p < count)
    (H : Table.Valid Slice (sliceTest T nodes frames) 0 (count*span T) src) :
    DampingAgrees T nodes (frames p) (dampingData T src p) := by
  have P (q : ℕ) (hq : q < span T) :
      checkSlice nodes (frames p) T q (src (p*span T+q))=true := by
    have I : p*span T+q < count*span T := by
      rcases hT with rfl|rfl <;> simp only [show span 8=65 from rfl,show span 12=97 from rfl] at * <;> omega
    have E := H _ (Nat.zero_le _) I
    change checkSlice nodes (frames ((p*span T+q)/span T)) T
      ((p*span T+q)%span T) _=true at E
    have D : (p*span T+q)/span T=p ∧ (p*span T+q)%span T=q := by
      rcases hT with rfl|rfl <;> simp only [show span 8=65 from rfl,show span 12=97 from rfl] at * <;> omega
    rwa [D.1,D.2] at E
  constructor
  · intro n hn
    have F : n*T < span T := by
      change n*T < 8*T+1
      rcases hT with rfl|rfl <;> omega
    have K : sourceIndex T (n*T) = 769*n := by
      change 769*(n*T/T)+64*(n*T%T)=_
      rcases hT with rfl|rfl <;> omega
    obtain ⟨h,z⟩ := Bool.and_eq_true_iff.mp (P _ F)
    have E := block_ok (Bool.and_eq_true_iff.mp h).1 (Nat.succ_pos _)
    change rawGap (frames p) (nodes (sourceIndex T (n*T)+0)) = _ at E
    rw [K] at E
    unfold gapVal
    rw [E]
    exact Nat.beq_eq.mp z
  · intro n hn j hj
    let q := n*T+j/64
    have F : q < span T := by
      change n*T+j/64 < 8*T+1
      rcases hT with rfl|rfl <;> omega
    have G : q/T=n ∧ q%T=j/64 := by
      unfold q
      rcases hT with rfl|rfl <;> omega
    have K : sourceIndex T q + j%64 = 769*n+j := by
      change 769*(q/T)+64*(q%T)+j%64=_
      rw [G.1,G.2]
      omega
    have C : cellCount T q=64 := by
      unfold cellCount
      rw [show Nat.div q T=n from G.1,show Nat.beq n 8=false from
        Bool.eq_false_iff.mpr (fun z => (by omega : n≠8) (Nat.beq_eq.mp z))]
      rfl
    obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (P _ F)).1
    rw [C] at g b
    have A := block_ok g (show j%64<65 by omega)
    have B := block_ok g (show j%64+1<65 by omega)
    change rawGap (frames p) (nodes (sourceIndex T q + j%64)) = _ at A
    change rawGap (frames p) (nodes (sourceIndex T q + (j%64+1))) = _ at B
    rw [K] at A
    rw [←add_assoc,K,add_assoc] at B
    unfold gapVal
    rw [A,B]
    have J := block_ok b (show j%64<64 by omega)
    rw [show p*span T+q=p*span T+n*T+j/64 by unfold q; omega] at J ⊢
    exact J

end TrackGrams
