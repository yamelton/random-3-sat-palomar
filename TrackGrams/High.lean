module
public import TrackGrams.Low
import all TrackGrams.Low
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def BandAt (n j : ℕ) (orig : Box) (h : ℕ) (a : Box) :=
  a.size=64 ∧ ∀ r < 64, a[r]! =
    if r < rankAt h then add orig[r]! (signedBand (w n j r)) else orig[r]!

theorem band_next {n j h : ℕ} {a orig : Box}
    (P : BandAt n j orig h a) (R : rankAt (h+1)=rankAt h+1) :
    BandAt n j orig (h+1) (a.modify (rankAt h) (add · (signedBand (w n j (rankAt h))))) := by
  refine ⟨by rw [Array.size_modify,P.1],?_⟩
  intro r hr
  rw [get_modify _ _ (by rw [P.1]; exact hr),P.2 _ hr,R]
  by_cases e : rankAt h=r
  · subst r
    simp
  rw [if_neg e]
  have lt : r < rankAt h+1 ↔ r < rankAt h := by omega
  simp only [lt]

def High (n j : ℕ) (high : Box) (h : ℕ) (s : CellState) :=
  s.fst = aVal n j h ∧ BandAt n j high h s.snd.snd.snd.fst

theorem Data.high_progress {n j : ℕ} {special : Box} (D : Data)
    (hs : HarmAt 256 special) (hj : 64 < j) (jm : j ≤ 512) {high : Box} (sz : high.size=64) :
    High n j high 256 (cell 64 segments special (gw n j) n j 64 high) := by
  have large : ¬ j ≤ 64 := by omega
  rw [cell,D.seg_size,if_neg large]
  apply continuing
  · refine ⟨rfl,sz,?_⟩
    intro r hr
    simp only [cellStart,show rankAt 0=0 by decide,Nat.not_lt_zero,if_false]
  intro h hh s P
  simp only [cellStep,P.1,←aVal.eq_2,if_neg large]
  by_cases hit : segments[h]!.l = segments[h]!.u
  · obtain ⟨L,lt,_,R⟩ := D.hits hh hit
    have H := D.w_ok (n:=n) jm (L ▸ lt)
    rw [if_pos hit,D.w_hit hs hh hit,L,H,if_pos rfl]
    exact ⟨_,rfl,rfl,band_next P.2 R⟩
  · rw [if_neg hit]
    exact ⟨_,rfl,rfl,by simpa only [BandAt,(D.misses hh hit).1] using P.2⟩

def BandRow (n k : ℕ) (a : Box) :=
  a.size=64 ∧ ∀ r < 64, a[r]! = SiteQuadrature.sum k (fun i => signedBand (w n (i+65) r))

theorem band_row_next {n j : ℕ} {a orig : Box} (hj : 64 < j)
    (P : BandRow n (j-65) orig) (Q : BandAt n j orig 256 a) :
    BandRow n (j+1-65) a := by
  refine ⟨Q.1,?_⟩
  intro r hr
  rw [Q.2 r hr,if_pos (by simpa only [show rankAt 256=64 by decide] using hr),P.2 r hr,
    show j+1-65=j-65+1 by omega,sum_succ,show j-65+65=j by omega]

theorem band_row_end {n : ℕ} {a : Box} (P : BandRow n 448 a) : a = highRow n := by
  refine arr_eq (P.1.trans (by simp [highRow])) ?_
  intro r hr
  have H := hr.trans_eq P.1
  exact (P.2 r H).trans (ref_high _ _ H).symm

end TrackGrams
