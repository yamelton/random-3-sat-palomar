module
public import ThreeSat.Matching.Remove
import all ThreeSat.Matching.Remove
public import ThreeSat.Law.Tensor
import all ThreeSat.Law.Tensor
@[expose] public section


/-!
Independent binomial clocks for the integer coordinates of a profile.
We work with the list of clock types so the differentiations are finite
algebraic identities, without a smooth approximation to the lattice.
-/

open Finset ThreeSat.Discrete ThreeSat.Matching
open scoped Classical
noncomputable section

namespace ThreeSat.Scale

abbrev Vec (ι : Type*) := ι → ℕ
variable {ι : Type*}

def valid (v : ι → ℝ) := ∀ i, v i ∈ Set.Icc (0:ℝ) 1

def inc (i : ι) (x : Vec ι) := x + unitCount i
def dec (i : ι) (x : Vec ι) := x - unitCount i
def Δ (i : ι) (h : Vec ι → ℝ) (x : Vec ι) := h x - h (dec i x)
def part (i : ι) (h : Vec ι → ℝ) (x : Vec ι) := (x i:ℝ) * Δ i h x

@[simp] theorem inc_self (i : ι) (x : Vec ι) : inc i x i = x i + 1 := by simp [inc,unitCount]
@[simp] theorem dec_self (i : ι) (x : Vec ι) : dec i x i = x i - 1 := by simp [dec,unitCount]

theorem inc_diff {i j : ι} (h : i ≠ j) (x : Vec ι) : inc i x j = x j := by simp [inc,unitCount,h]
theorem dec_diff {i j : ι} (h : i ≠ j) (x : Vec ι) : dec i x j = x j := by simp [dec,unitCount,h]
@[simp] theorem cancel (i : ι) (x : Vec ι) : dec i (inc i x) = x := add_tsub_cancel_right _ _

theorem commute {i j : ι} (h : i ≠ j) (x : Vec ι) : dec j (inc i x) = inc i (dec j x) := by
  funext k
  by_cases hk : j = k
  · subst k
    rw [dec_self,inc_diff h,inc_diff h,dec_self]
  · rw [dec_diff hk]
    by_cases hi : i = k
    · subst k
      rw [inc_self,inc_self,dec_diff hk]
    · rw [inc_diff hi,inc_diff hi,dec_diff hk]

theorem zero_dec {x : Vec ι} {i : ι} (h : x i = 0) : dec i x = x := by
  funext j
  by_cases he : i = j
  · subst j
    simp [h]
  · exact dec_diff he x

theorem part_grow (i j : ι) (h : Vec ι → ℝ) (x : Vec ι) :
    part j h (inc i x) = part j (h ∘ inc i) x + if i = j then h (inc i x) - h x else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hx : x i = 0
    · simp [part,Δ,hx]
    have he : inc i (dec i x) = x := by
      funext k
      by_cases hk : i = k
      · subst k; rw [inc_self,dec_self]; omega
      · rw [inc_diff hk,dec_diff hk]
    simp only [part,Δ,inc_self,cancel,Function.comp_apply,he,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  · simp [part,Δ,hij,commute hij,inc_diff hij]

def coin (p : ℝ) : Law Bool :=
  if hp : p ∈ Set.Icc (0:ℝ) 1 then
    Law.weighted univ (fun b => if b then p else 1-p)
      (by intro b; dsimp; split; exact hp.1; exact sub_nonneg.mpr hp.2)
      (by simp)
  else Law.pure false

theorem coin_E {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (f : Bool → ℝ) :
    (coin p).E f = p*f true + (1-p)*f false := by
  rw [coin,dif_pos hp,Law.weighted]
  simp

def run (v : ι → ℝ) : List ι → Law (Vec ι)
  | [] => Law.pure 0
  | i::l => (coin (v i)).bind fun b => (run v l).map fun x => if b then inc i x else x

theorem run_E {v : ι → ℝ} (hv : valid v) (i : ι) (l : List ι) (h : Vec ι → ℝ) :
    (run v (i::l)).E h = v i * (run v l).E (h ∘ inc i) + (1-v i) * (run v l).E h := by
  simp only [run,Law.E_bind,Law.E_map,coin_E (hv i),ite_true,Bool.false_eq_true,ite_false]
  rfl

theorem run_cap (v : ι → ℝ) (l : List ι) (x : Vec ι) (hx : 0 < (run v l).atom x) (j : ι) :
    x j ≤ l.count j := by
  induction l generalizing x with
  | nil =>
    have he : (0 : Vec ι) = x := by
      by_contra hn
      simp [run,Law.atom,Law.mass,hn] at hx
    simp [← he]
  | cons i l ih =>
    rw [run,Law.bind_atom] at hx
    by_contra hn
    refine hx.not_ge (Law.E_le _ ?_)
    intro b hb
    apply le_of_not_gt
    intro hm
    obtain ⟨y,hy,rfl⟩ := (Law.atom_map_pos _ _ _).mp hm
    have H := ih y hy
    by_cases he : i = j
    · subst j
      cases b <;> simp at hn <;> omega
    · cases b <;> simp [inc_diff he,List.count_cons_of_ne he] at hn <;> omega

variable [Fintype ι]

def trials (ι : Type*) [Fintype ι] (N : ℕ) := (List.replicate N (univ : Finset ι).toList).flatten
def profile (N : ℕ) (v : ι → ℝ) := run v (trials ι N)

theorem trials_count (N : ℕ) (i : ι) : (trials ι N).count i = N := by
  have he := List.count_eq_one_of_mem (Finset.nodup_toList univ) (show i ∈ univ.toList by simp)
  induction N with
  | zero => simp [trials]
  | succ N ih =>
    unfold trials at *
    rw [List.replicate_succ,List.flatten_cons,List.count_append,he,ih,Nat.add_comm]

theorem profile_cap {N : ℕ} {v : ι → ℝ} {x : Vec ι} (hx : 0 < (profile N v).atom x)
    (i : ι) : x i ≤ N := (run_cap v _ x hx i).trans_eq (trials_count N i)

end ThreeSat.Scale
