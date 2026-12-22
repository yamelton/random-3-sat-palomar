module
public import ThreeSat.Alarm.Summary
import all ThreeSat.Alarm.Summary
@[expose] public section


/-! A signed site is sampled with the same rule as the limiting
process. The finite degree distribution enters only through its
two-variable generating function. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {L : Branch T} {k : ℕ}


abbrev StarData := Factor × Summary
def A (z : StarData) : ℝ := z.1.val
def C (z : StarData) : ℝ := z.2.1.val
def M (z : StarData) : ℝ := z.2.2.val

@[fun_prop] theorem ma : Measurable A := by unfold A; fun_prop
@[fun_prop] theorem mc : Measurable C := by unfold C; fun_prop
@[fun_prop] theorem mm : Measurable M := by unfold M; fun_prop
theorem ha (z : StarData) : A z ∈ Set.Ioc (0:ℝ) 1 := z.1.2
theorem hc (z : StarData) : C z ∈ Set.Ioc (0:ℝ) 1 := z.2.1.2
theorem hm (z : StarData) : Valid (M z) := z.2.2.2

def stars (b : Bool) (i j : ℕ) (z : StarData) := A z^i * side b j z.2

theorem block_valid {f : Row ℝ} (hf : ∀ i, Valid (f i)) (v : Focus) :
    Valid (block v f) := by
  rw [block_eq]
  exact ok_prod fun i _ => complement (hf i)

section
variable (S : Scheme) (n k : ℕ)

def record (u : Inside) : StarData :=
  (field u.v u.p (same u.v),field u.v u.p (!same u.v),
    ⟨block u.v (fun i => tries S n false k (u.t i)),
      block_valid (fun _ => tries_ok _ _ _ _ _) _⟩)

def summary := (fresh S n true).map (record S n k)

theorem record_product (v : Focus) (t : Row Hist) (b : Bool) (i j : ℕ) :
    stars b i j (record S n k ⟨v,t,S.guess false n t⟩) =
    ∏ m ∈ v.rest, if v.board.sign m = same v then gap i (one S n k (t m))
      else factor b j (one S n k (t m)) := by
  let x (m : ℕ) := val (S.guess false n t) m
  let y (m : ℕ) := tries S n false k (t m)
  change absent v.rest v.board (same v) x ^ i *
    quiet b j (absent v.rest v.board (!same v) x) (absent v.rest v.board (!same v) y) = _
  unfold absent
  rw [← prod_pow,quiet_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro m _
  change _ = if v.board.sign m = same v then (1-x m)^i else quiet b j (1-x m) (1-y m)
  cases v.board.sign m <;> cases same v <;> simp [quiet]

theorem record_E (b : Bool) (i j : ℕ) :
    (summary S n k).E (stars b i j) =
    Limits.pointed S.toFrame ((finite S n k).E (gap i)) ((finite S n k).E (factor b j)) := by
  simp only [summary,fresh,Law.E_map,Law.E_bind,Bool.not_true,record_product]
  exact Law.E_congr _ fun v => independent v.rest v.board (same v) (S.history false n)
    (fun x => gap i (one S n k x)) (fun x => factor b j (one S n k x))

end

variable (h : Family S r B τ) (hs : Standard S T)
include h hs

theorem site_tracks (L : Branch T) (b : Bool) (hh : b = true → Follows S k L) (i j : ℕ) :
    Tracks (fun n => summary (S n) n k) L.star (stars b i j) := by
  refine Tracks.of_mean ((first_mean L i).prod (side_mean L b j)) ?_
  simp only [record_E]
  exact hs.sockets (fun n => ok_mean _ (gap_ok _)) (fun n => ok_mean _ (factor_ok _ _))
    (tracks_gap h hs L k i).tendsto (tracks_factor h hs L b hh j).tendsto

theorem site_fields (L : Branch T) (k : ℕ) :
    Bimoment (fun n => summary (S n) n k) L.star A C (fun _ => 1) :=
  fun i j => (site_tracks h hs L false (by simp) i j).congr (by
    intro z; simp [stars,side,quiet,C])

theorem site_silent (hh : Follows S k L) :
    Bimoment (fun n => summary (S n) n k) L.star A C (fun z => C z*M z) :=
  fun i j => (site_tracks h hs L true (fun _ => hh) i j).congr (by
    intro z; simp [stars,side,quiet,C,M,mul_assoc])

end ThreeSat.Alarm


