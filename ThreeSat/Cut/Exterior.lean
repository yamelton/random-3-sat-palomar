module
public import ThreeSat.Cut.Erase
import all ThreeSat.Cut.Erase
@[expose] public section


/-! A finite-depth bound for eliminating the exterior dependence of
an experiment. Only squared Hellinger distances of individual transitions
appear. The bound is uniform over all observation alphabets and channels. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

namespace Plant
variable (G : Plant)

abbrev Advice := Bool → Hist → State → Law Point
variable (H : Advice)

def localGuess (b : Bool) (i : Tag) := H b (atSide b i.1) i.2
def charge (b : Bool) (d : ℕ) (R : Tag → Law Point) :=
  G.spread b d (G.error b R)

/-- An early step can use a local approximation, while a deep step
can copy the original kernel using a fresh exterior. Optimize separately
at each depth and avoid conditioning estimates on impossible states. -/
def choice (b : Bool) (d : ℕ) :=
  if G.charge b d (localGuess H b) ≤ G.charge b d (G.silent b) then localGuess H b
    else G.silent b

def alternative (L : Bool → Kernel M) : ℕ → ℕ → Bool → Kernel M
  | 0, _, b => L b
  | n+1, d, b => G.shoot b (G.choice H b d) (alternative L n (d+1) (!b))

def term (b : Bool) (d : ℕ) := G.charge b d (G.choice H b d)
def both (d : ℕ) := G.term H true d + G.term H false d
def noise := ∑ d ∈ range G.depth, G.both H d

theorem term_min (b : Bool) (d : ℕ) :
    G.term H b d = min (G.charge b d (localGuess H b)) (G.charge b d (G.silent b)) := by
  rw [term,choice,min_def]
  split <;> rfl

theorem term_nn (b : Bool) (d : ℕ) : 0 ≤ G.term H b d := by
  have hh : G.spread b d (fun _ _ => 0) = 0 := by simp [spread]
  rw [← hh]
  exact G.spread_mono (fun _ _ _ => (Law.hel_range _ _).1)

theorem term_le (b : Bool) (d : ℕ) : G.term H b d ≤ G.both H d := by
  cases b
  · exact le_add_of_nonneg_left (G.term_nn H _ _)
  · exact le_add_of_nonneg_right (G.term_nn H _ _)

theorem total_drift (L : Bool → Kernel M) (b : Bool) (n d : ℕ) (h : d+n = G.depth) :
    G.spread b d (discrepancy b (G.grow L n b) (G.alternative H L n d b)) ≤
      2 * ∑ j ∈ range n, G.both H (d+j) := by
  induction n generalizing b d with
  | zero =>
    simp only [Nat.add_zero] at h
    subst d
    rw [G.spread_end b _ (fun i => by simp [discrepancy,grow,alternative]),sum_range_zero,
      mul_zero]
  | succ n ih =>
    have hd : d < G.depth := by omega
    rw [grow,alternative]
    refine le_trans (G.spread_mono (fun i hi y => G.one_step b _ _ _ i hi y)) ?_
    rw [spread_add,spread_scale,G.spread_rise hd,sum_range_succ',Nat.add_zero,mul_add,add_comm]
    have hi := ih (!b) (d+1) (by omega)
    simp only [Nat.add_assoc,Nat.one_add] at hi
    exact add_le_add hi (mul_le_mul_of_nonneg_left (G.term_le H b d) (by norm_num))

def forget (L : Bool → Kernel M) (b : Bool) (x : Hist) (s : State) :=
  (G.history (!b) G.depth).bind fun y =>
    G.alternative H L G.depth 0 b (orient b x y,s)

def inward (b : Bool) (K : Hist → State → Law (Signal M)) : Kernel M :=
  fun i => K (atSide b i.1) i.2

def deviation (K J : Kernel M) := G.tags.E (fun i => (K i).tv (J i))

theorem exterior (L : Bool → Kernel M) (b : Bool) :
    G.deviation (G.grow L G.depth b) (inward b (G.forget H L b)) ^ 2 ≤ 4 * G.noise H := by
  let K := G.grow L G.depth b
  let J := G.alternative H L G.depth 0 b
  have hh : G.spread b 0 (discrepancy b K J) ≤ 2*G.noise H := by
    simpa only [Nat.zero_add] using! G.total_drift H L b G.depth 0 (Nat.zero_add _)
  refine (G.tags.E_sq _).trans (le_trans ?_ (show 2*G.spread b 0 (discrepancy b K J) ≤
    4*G.noise H by linarith only [hh]))
  rw [spread,← Law.E_scale]
  apply Law.E_mono
  intro i
  let P := G.history (!b) G.depth
  let H := fun y => J (substitute b i y)
  have he : P.bind (fun _ => K i) = K i := Law.ext fun f => P.E_const _
  have hu := P.tv_kernel (fun _ => K i) H
  rw [he] at hu
  refine (pow_le_pow_left₀ (Law.tv_range _ _).1 hu _).trans ?_
  refine (P.E_sq _).trans ?_
  rw [Frame.renew,← Law.E_scale]
  exact P.E_mono (fun _ => Law.tv_drift _ _)

end Plant

end ThreeSat.Network
