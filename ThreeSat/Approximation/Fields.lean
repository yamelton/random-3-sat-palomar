module
public import MeasurePort
public import ThreeSat.Transport.Kernel
import all ThreeSat.Transport.Kernel
public import ThreeSat.Degree.Neighbours
import all ThreeSat.Degree.Neighbours
public import ThreeSat.Degree.Entropy
import all ThreeSat.Degree.Entropy
@[expose] public section


/-! Field pairs have the same continuous limit with one or
two distinguished positions. We use only their mixed moments. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open Stability

def fieldOn (v : Focus) (s : Finset ℕ) (p : Rates) (d : Bool) : Factor :=
  ⟨absent s v.board d (val p),absent_range _ _ _ _⟩
def fieldsOn (v : Focus) (s : Finset ℕ) (p : Rates) : Pair :=
  (fieldOn v s p (same v),fieldOn v s p (!same v))

def nth (i : ℕ) (x : Rate) := (1-x.val)^i
def power (i j : ℕ) (a : Pair) := a.1.val^i * a.2.val^j

theorem averaging (v : Focus) (s : Finset ℕ) (Q : Law Rate) (i j : ℕ) :
    (Network.iid s Q).E (fun p => power i j (fieldsOn v s p)) =
    Limits.split s v.board (same v) (Q.E (nth i)) (Q.E (nth j)) := by
  refine Eq.trans ?_ (independent s v.board (same v) Q (nth i) (nth j))
  apply Law.E_congr; intro p
  simp only [power,fieldsOn,fieldOn,absent,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  cases v.board.sign k <;> cases same v <;> simp [Survey.val,nth]

def exposed (F : Frame) (Q : Law Rate) := (F.tip true).bind fun v =>
  (Network.iid v.rest Q).map (factors v)

theorem exposed_E (F : Frame) (Q : Law Rate) (i j : ℕ) :
    (exposed F Q).E (power i j) = Limits.pointed F (Q.E (nth i)) (Q.E (nth j)) :=
  Law.E_congr (F.tip true) fun v => averaging v v.rest Q i j

def background (z : Mark) := fieldsOn z.1 (Degree.rest z)

variable {t : ℝ} (h : 0 < t)

def markedLaw (n : ℕ) (Q : Law Rate) := (Degree.second h n).bind fun z =>
  (Network.iid (Degree.rest z) Q).map (background z)

theorem marked_E (n : ℕ) (Q : Law Rate) (i j : ℕ) :
    (markedLaw h n Q).E (power i j) = neighbors h n (Q.E (nth i)) (Q.E (nth j)) :=
  Law.E_congr (Degree.second h n) fun z => averaging z.1 _ Q i j

theorem nth_ok (i : ℕ) (x : Rate) : Valid (nth i x) := ok_pow (complement (rate_valid _)) _

variable {T : Process} {Q : ℕ → Law Rate}

theorem field_limit (hq : Limit Q (Path.incoming T false)) {P : ℕ → Law Pair}
    {G : ℕ → ℝ → ℝ → ℝ} (hp : Limits.Poisson G T.rate)
    (he : ∀ n i j, (P n).E (power i j) = G n ((Q n).E (nth i)) ((Q n).E (nth j))) :
    Limit P T.data.law := by
  have hh (i : ℕ) : Tendsto (fun n => (Q n).E (nth i)) atTop
      (𝓝 (∫ x, nth i x ∂Path.incoming T false)) :=
    hq.integral (by unfold nth; fun_prop)
      (fun x => (abs_of_nonneg (nth_ok i x).1).trans_le (nth_ok _ _).2)
  apply Weak.fields
  intro i j
  change Tendsto (fun n => (P n).E (power i j)) _ _
  rw [((sign_power T i).prod (sign_power T j)).eq]
  simp_rw [he]
  have hv (k n : ℕ) : Valid ((Q n).E (nth k)) :=
    ⟨Law.E_nonneg _ (fun x => (nth_ok k x).1),Law.E_le _ (fun x _ => (nth_ok k x).2)⟩
  exact hp (hv i) (hv j) (hh i) (hh j)

theorem first_limit (ht : t/2 = T.rate) (hq : Limit Q (Path.incoming T false)) :
    Limit (fun n => exposed (frame h n) (Q n)) T.data.law := by
  have hh : Limits.Poisson (fun n => Limits.pointed (frame h n)) (t/2) := sockets h
  rw [ht] at hh
  exact field_limit hq hh (fun _ => exposed_E _ _)

theorem second_limit (ht : t/2 = T.rate) (hq : Limit Q (Path.incoming T false)) :
    Limit (fun n => markedLaw h n (Q n)) T.data.law := by
  have hh : Limits.Poisson (neighbors h) (t/2) := siblings h
  rw [ht] at hh
  exact field_limit hq hh (fun _ => marked_E _ _ _)

theorem output_limit (ht : t/2 = T.rate) (hq : Limit Q (Path.incoming T false)) :
    Limit (fun n => Binary.fire (frame h n) true (Q n)) T.data.ν := by
  haveI : IsProbabilityMeasure (T.data.law.map message) :=
    Measure.isProbabilityMeasure_map message_cont.measurable.aemeasurable
  have hh := (first_limit h ht hq).map message_cont
  have he : (⟨T.data.law.map message,inferInstance⟩ : ProbabilityMeasure Msg) =
      ⟨T.data.ν,inferInstance⟩ := Subtype.ext T.data.fixed
  unfold Limit at hh
  rw [he] at hh
  exact hh

end ThreeSat.Approximation
