module
public import TrackGrams.Raw
import all TrackGrams.Raw
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def GAt (n k : ℕ) (a : Box) := a.size=k ∧ ∀ j < k, a[j]! = g n j

theorem g_push {n k : ℕ} {a : Box} (h : GAt n k a) :
    GAt n (k+1) (a.push (g n k)) := by
  refine ⟨by rw [Array.size_push,h.1],?_⟩
  intro i hi
  by_cases lt : i < k
  · rw [get_push_lt _ (by rw [h.1]; exact lt),h.2 i lt]
  have e : i=k := by omega
  subst i
  rw [← h.1,get_push_eq]

theorem seed_good : GAt 0 513 seedPair.fst ∧ GAt 1 513 seedPair.snd := by
  let P (k : ℕ) (s : SeedState) := GAt 0 (k+1) s.fst ∧ GAt 1 (k+1) s.snd
  change P 512 seedPair
  rw [seedPair,sweep_from 1 512]
  apply sweeping
  · constructor
    · refine ⟨rfl,?_⟩
      intro i hi
      obtain rfl : i=0 := by omega
      rw [g0]
      rfl
    · refine ⟨rfl,?_⟩
      intro i hi
      obtain rfl : i=0 := by omega
      rw [g1]
      rfl
  intro i hi s ih
  have E : seedStep (i+1) s = ⟨s.fst.push (g 0 (i+1)),s.snd.push (g 1 (i+1))⟩ := by
    rw [g0,g1]
    simp only [seedStep,w0,w1,Nat.succ_ne_zero,if_false]
  rw [E]
  exact ⟨g_push ih.1,g_push ih.2⟩

theorem continuing_one {α : Type} (P : ℕ → α → Prop) (n : ℕ) (start : α)
    (next : ℕ → α → Id (ForInStep α)) (base : P 0 start)
    (step : ∀ i < n, ∀ a, P i a → ∃ b, next (i+1) a = .yield b ∧ P (i+1) b) :
    P n (forIn (m:=Id) [1:n+1] start next) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have aux (i k : ℕ) (a : α) (h : i+k=n) (p : P i a) :
      P n (forIn (m:=Id) (List.range' (i+1) k) a next) := by
    induction k generalizing i a with
    | zero => simpa [List.range'_zero,List.forIn_nil] using! (show P n a by rw [← h]; exact p)
    | succ k ih =>
      obtain ⟨b,hb,pb⟩ := step i (by omega) a p
      rw [List.range'_succ,List.forIn_cons,hb]
      exact ih (i+1) b (by omega) pb
  simpa [Std.Legacy.Range.size] using aux 0 n start (by omega) base

def HarmAt (k : ℕ) (a : Box) := a.size=rankAt k ∧
  ∀ r < rankAt k, a[r]! = specialWeight (orders[r]!-1)

theorem Data.harm_good (D : Data) : HarmAt 256 (harmSeed segments).snd := by
  let P (k : ℕ) (s : HarmState) := s.fst = MomentQuadrature.harmonic k ∧ HarmAt k s.snd
  suffices H : P 256 (harmSeed segments) from H.2
  rw [harmSeed,D.seg_size]
  apply continuing_one
  · exact ⟨rfl,rfl,by rw [show rankAt 0 = 0 by decide]; simp⟩
  intro i hi s ih
  let x := specialWeight i
  by_cases e : segments[i]!.l = segments[i]!.u
  · obtain ⟨L,_,K,R⟩ := D.hits hi e
    refine ⟨⟨MomentQuadrature.harmonic (i+1),s.snd.push x⟩,?_,rfl,?_⟩
    · simp only [harmStep,Nat.add_sub_cancel,if_pos e,ih.1,x,specialWeight,MomentQuadrature.harmonic,Nat.cast_succ]
    refine ⟨by rw [Array.size_push,ih.2.1,R],?_⟩
    intro r rlt
    by_cases U : r < rankAt i
    · rw [get_push_lt _ (by rw [ih.2.1]; exact U),ih.2.2 _ U]
    obtain rfl : r=rankAt i := by omega
    rw [show (s.snd.push x)[rankAt i]! = x by rw [← ih.2.1,get_push_eq],← L,K,Nat.add_sub_cancel]
  · have R := (D.misses hi e).1
    refine ⟨⟨MomentQuadrature.harmonic (i+1),s.snd⟩,?_,rfl,?_⟩
    · simp only [harmStep,Nat.add_sub_cancel,if_neg e,ih.1,MomentQuadrature.harmonic,Nat.cast_succ]
    simpa only [HarmAt,R] using ih.2

end TrackGrams
