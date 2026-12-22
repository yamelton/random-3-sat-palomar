module
public import ThreeSat.Linear.Gram
import all ThreeSat.Linear.Gram
@[expose] public section


/-! Soundness of the uniform residual test. -/
open Finset

namespace ThreeSat.Linear


noncomputable section

def decode (h : Grid) (i j : ℕ) := (h i j:ℝ)/(norm:ℝ)
def factor {n : ℕ} (a : Array (Pack n)) (i k : ℕ) :=
  (val (guess a i).data k:ℝ)/2^28

theorem norm_pos : 0 < (norm:ℝ) := by norm_num [norm]

theorem gram_eq {n : ℕ} (a : Array (Pack n)) (i j : ℕ) :
    decode (gram a) i j = gramForm n (factor a) i j := by
  rw [decode,gram,dot_eq,gramForm]
  push_cast
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold factor norm
  push_cast
  ring

theorem eye_eq (s : ℤ) (i j : ℕ) : decode (delta s) i j = eye (s/(norm:ℝ)) i j := by
  by_cases hi : i=j <;> simp [decode,delta,eye,hi]

theorem gram_check {n : ℕ} {a : Array (Pack n)} {s e : ℤ} {h : Grid}
    (hc : checkGram a h s e = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    |decode h i j - gramForm n (factor a) i j - eye (s/(norm:ℝ)) i j| ≤ e/(norm:ℝ) := by
  simp only [checkGram,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  rw [← gram_eq,← eye_eq,decode,decode,decode,← sub_div,← sub_div,abs_div,abs_of_pos norm_pos]
  apply div_le_div_of_nonneg_right _ norm_pos.le
  have he : |h i j - gram a i j - delta s i j| ≤ e := by
    simpa only [Int.natCast_natAbs] using hc i hi j hj
  exact_mod_cast he

theorem verified {n : ℕ} {s e : ℤ} {h : Grid} {H : Mat} {r : ℝ}
    (hc : check n h s e = true)
    (hh : ∀ i < n, ∀ j < n, |H i j-decode h i j| ≤ r)
    (hs : n*(r+e/(norm:ℝ)) ≤ s/(norm:ℝ)) : Good n H := by
  apply of_approx (F:=factor (proposal n h s)) _ hs
  intro i hi j hj
  have hw := gram_check (a:=proposal n h s) (h:=h) (s:=s) (e:=e) hc hi hj
  rw [show H i j - _ - _ = (H i j-decode h i j) +
    (decode h i j - gramForm n (factor (proposal n h s)) i j - eye (s/(norm:ℝ)) i j) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hh _ hi _ hj) hw)

end
end ThreeSat.Linear
