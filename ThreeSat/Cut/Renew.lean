module
public import ThreeSat.Network.Point
import all ThreeSat.Network.Point
@[expose] public section


/-! Sum over the possible single resamplings in a visible history.
The direction alternates with depth. A replacement at the cut itself
has no visible effect. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Frame
variable (F : Frame)

def renew (b : Bool) (n : ℕ) : ℕ → Hist → (Hist → ℝ) → ℝ
  | 0, _, f => (F.history b n).E f
  | _+1, .empty, _ => 0
  | d+1, .node v t, f =>
    ∑ i ∈ v.rest, renew (!b) (n-1) d (t i)
      (fun y => f (.node v (Function.update t i y)))

theorem renew_mono {b : Bool} {n d : ℕ} {u : Hist} {f g : Hist → ℝ} (h : ∀ y, f y ≤ g y) :
    F.renew b n d u f ≤ F.renew b n d u g := by
  induction d generalizing b n u f g with
  | zero => rw [renew,renew]; exact Law.E_mono _ h
  | succ d ih =>
    cases u with
    | empty => exact le_rfl
    | node v t => rw [renew,renew]; exact sum_le_sum fun _ _ => ih fun _ => h _

theorem renew_add (b : Bool) (n d : ℕ) (u : Hist) (f g : Hist → ℝ) :
    F.renew b n d u (fun y => f y + g y) = F.renew b n d u f + F.renew b n d u g := by
  induction d generalizing b n u f g with
  | zero => exact Law.E_add _ _ _
  | succ d ih => cases u <;> simp only [renew,ih,zero_add,sum_add_distrib]

theorem renew_scale (b : Bool) (n d : ℕ) (u : Hist) (c : ℝ) (f : Hist → ℝ) :
    F.renew b n d u (fun y => c*f y) = c*F.renew b n d u f := by
  induction d generalizing b n u f with
  | zero => exact Law.E_scale _ _ _
  | succ d ih => cases u <;> simp only [renew,ih,mul_zero,mul_sum]

@[simp] theorem renew_zero (b : Bool) (n d : ℕ) (u : Hist) :
    F.renew b n d u (fun _ => 0) = 0 := by
  simpa only [zero_mul] using F.renew_scale b n d u 0 (fun _ => 0)

theorem renew_sum {ι : Type} (b : Bool) (n d : ℕ) (u : Hist)
    (s : Finset ι) (f : ι → Hist → ℝ) :
    F.renew b n d u (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, F.renew b n d u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,renew_add,ih]

theorem renew_E {Y : Type} (b : Bool) (n d : ℕ) (u : Hist) (P : Law Y)
    (f : Hist → Y → ℝ) :
    F.renew b n d u (fun y => P.E (f y)) =
      P.E (fun z => F.renew b n d u (fun y => f y z)) := by
  simp_rw [P.E_eq,renew_sum,renew_scale]

theorem renew_cut (b : Bool) {n d : ℕ} (h : d ≤ n) (u : Hist) (f : Hist → ℝ) :
    F.renew b (n+1) d u (fun y => f (y.cut n)) = F.renew b n d (u.cut n) f := by
  induction d generalizing b n u f with
  | zero => exact congrArg (fun Q => Law.E Q f) (F.history_cut b n)
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases u with
      | empty => rfl
      | node v t =>
        simp only [Hist.cut,renew,Nat.add_sub_cancel]
        refine sum_congr rfl fun i _ => ?_
        rw [← ih (!b) (Nat.le_of_succ_le_succ h) (t i)
          (fun y => f (.node v (Function.update (fun j => (t j).cut n) i y)))]
        congr 1
        funext y
        apply congrArg f
        apply congrArg (Hist.node v)
        funext j
        by_cases he : j = i
        · subst j; rw [Function.update_self,Function.update_self]
        rw [Function.update_of_ne he,Function.update_of_ne he]

theorem renew_end (b : Bool) (n : ℕ) (u : Hist) (f : Hist → ℝ) (h : f (u.cut n) = 0) :
    F.renew b n n (u.cut n) f = 0 := by
  induction n generalizing b u f with
  | zero => exact h
  | succ n ih =>
    cases u with
    | empty => rfl
    | node v t =>
      simp only [Hist.cut,renew,Nat.add_sub_cancel]
      refine sum_eq_zero fun i _ => ih _ _ _ ?_
      simpa only [Function.update_eq_self,Hist.cut] using h

theorem renew_branch (b : Bool) {n d : ℕ} (h : d < n) (v : Focus) (t : Row Hist)
    (f : Hist → ℝ) :
    F.renew b n (d+1) (branch n v t) f =
      ∑ i ∈ v.rest, F.renew (!b) n d (t i)
        (fun y => f (branch n v (Function.update t i y))) := by
  cases n with
  | zero => omega
  | succ n =>
    let w := Law.trim v.rest (fun i => (t i).cut n)
    rw [branch_succ,renew,Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => ?_
    rw [Law.trim_val _ hi,← F.renew_cut (!b) (Nat.le_of_lt_succ h)]
    apply congrArg
    funext y
    rw [branch_succ]
    apply congrArg f
    apply congrArg (Hist.node v)
    refine ((Law.padded_trim _ _).update hi _).ext (Law.padded_trim _ _) ?_
    intro j hj
    rw [Law.trim_val _ hj]
    by_cases he : j = i
    · subst j; rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne he,Function.update_of_ne he,Law.trim_val _ hj]

end Frame

end ThreeSat.Network
