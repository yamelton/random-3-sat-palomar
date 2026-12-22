module
public import TrackReference.Route
import all TrackReference.Route
@[expose] public section


namespace TrackReference.Cell
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def smallB (D : ℤ) (L : Rule) :=
  L.all fun p => decide (0 ≤ p.1 ∧ p.1 ≤ D ∧ |p.2| ≤ (J:ℤ))

theorem smallB_sound {D L} (h : smallB D L = true) : Small D L :=
  fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem small_append {D Q R} (hq : Small D Q) (hr : Small D R) : Small D (Q++R) :=
  fun p hp => (List.mem_append.mp hp).elim (hq p) (hr p)

theorem small_opposite {D R} (h : Small D R) : Small D (opposite R) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simpa only [abs_neg] using h q hq

theorem small_valid {D L} (h : Small D L) : valid D L = true := by
  refine List.all_eq_true.mpr (fun p hp => decide_eq_true ?_)
  exact ⟨(h p hp).1,(h p hp).2.1⟩

theorem check_compact {D C : ℤ} {Q R : Rule} {n k : ℕ} {a b : List ℕ}
    (hd : 0 < D) (hq : Small D Q) (hr : Small D R)
    (hlen : Q.length + R.length ≤ limit)
    (ha : summary D n k Q = a) (hb : summary D n k (opposite R) = b)
    (hc : readSummary n (List.zipWith Nat.add a b) ≤ C) :
    check D n k C Q R = true := by
  have hs := small_append hq (small_opposite hr)
  have hl : (Q++opposite R).length ≤ limit := by
    simpa only [List.length_append,opposite,List.length_map] using hlen
  unfold check
  refine Bool.and_eq_true_iff.mpr ⟨small_valid hs,decide_eq_true ?_⟩
  rw [← summary_eq hd hl hs,summary_append,ha,hb]
  exact hc

end TrackReference.Cell

namespace TrackReference.Gap
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Cell
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def pairs (Q R : Rule) : Rule :=
  Q.flatMap fun p => R.map fun q => (Residual.rounded den square p.1 q.1,p.2*q.2)

theorem pairs_append (Q R T : Rule) :
    pairs (Q++R) T = pairs Q T ++ pairs R T := List.flatMap_append

theorem pairs_length (Q R : Rule) : (pairs Q R).length = Q.length * R.length := by
  simp [pairs]

def validInput (L : Rule) :=
  L.all fun p => decide (0 < p.1 ∧ p.1 ≤ den ∧ |p.2| ≤ 2^168)

theorem pairs_small {L : Rule} (h : validInput L = true) : Small square (pairs L L) := by
  intro p hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp h q hq)
  obtain ⟨h₄,h₅,h₆⟩ := of_decide_eq_true (List.all_eq_true.mp h r hr)
  change 0 ≤ Residual.rounded den square q.1 r.1 ∧
    Residual.rounded den square q.1 r.1 ≤ square ∧ |q.2*r.2| ≤ (J:ℤ)
  have hs := square_pos
  have ha := mul_nonneg h₁.le (sub_nonneg.mpr h₅)
  have hb := mul_pos den_pos h₄
  have hd := add_pos_of_nonneg_of_pos ha hb
  unfold Residual.rounded
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ ?_,?_⟩
  · exact Int.ediv_le_of_le_mul hd
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.le) hs.le)
  · exact Int.ediv_nonneg (mul_nonneg hs.le ha) hd.le
  · rw [abs_mul]
    exact (mul_le_mul h₃ h₆ (abs_nonneg _) (by positivity)).trans (by decide)

def block (Q : Rule) (i n : ℕ) :=
  summary square 42 46 (pairs ((Q.drop i).take n) Q)

def rows (Q : Rule) (n : ℕ) := summary square 42 46 (pairs (Q.take n) Q)

theorem init (Q : Rule) : rows Q 0 = List.replicate 47 0 := by
  rfl

theorem step (Q : Rule) (i n : ℕ) (a b : List ℕ) (ha : rows Q i = a)
    (hb : block Q i n = b) : rows Q (i+n) = List.zipWith Nat.add a b := by
  rw [← ha,← hb,rows,List.take_add,pairs_append,summary_append]
  rfl

theorem complete (Q : Rule) (n : ℕ) (a : List ℕ) (h : rows Q n = a) (hn : Q.length = n) :
    summary square 42 46 (Residual.gaps den square Q) = a := by
  rw [rows,List.take_of_length_le hn.le] at h
  exact h

theorem expected {a b : List ℕ} (Q R : Rule)
    (hq' : validInput Q = true) (hr' : smallB square R = true)
    (hlen : Q.length * Q.length + R.length ≤ limit)
    (h₁ : summary square 42 46 (Residual.gaps den square Q) = a)
    (h₂ : summary square 42 46 (opposite R) = b)
    (hc : readSummary 42 (List.zipWith Nat.add a b) ≤ 10^76) :
    decide (Residual.test square (10^76) (Residual.gaps den square Q) R = true) =
      true := by
  have hq : Small square (Residual.gaps den square Q) := pairs_small hq'
  have hr : Small square R := smallB_sound hr'
  have hl : (pairs Q Q).length + R.length ≤ limit := by rwa [pairs_length]
  apply decide_eq_true
  simp only [Residual.test,Fast.estimate]
  exact check_compact square_pos hq hr hl h₁ h₂ hc

end TrackReference.Gap
