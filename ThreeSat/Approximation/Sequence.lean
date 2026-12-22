module
public import ThreeSat.Approximation.Pool
import all ThreeSat.Approximation.Pool
public import ThreeSat.Approximation.Site
import all ThreeSat.Approximation.Site
public import ThreeSat.Limits.Subsequence
import all ThreeSat.Limits.Subsequence
@[expose] public section


/-! A sequence of finite stationary schemes. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open Path Transport

structure Sequence (T : Process) where
  pos : 0 < width T
  m : ℕ → ℕ
  inc : StrictMono m
  K : ℕ → Rate → Law Rate
  target : ∀ n, (output T pos (m n) true).bind (K n) = sample T (m n)
  tiny : Close K

theorem construct (T : Process) (hr : 0 < (T.rate:ℝ)) : Nonempty (Sequence T) := by
  have hh : 0 < width T := mul_pos (by norm_num) hr
  obtain ⟨m,K,hm,ht,hk⟩ := transport (Weak.full T hr)
    (out_limit T hh true) (supply_limit T true)
  exact ⟨hh,m,hm,K,ht,hk⟩

namespace Sequence
variable {T : Process} (A : Sequence T)

def lift (n : ℕ) : Lift :=
  ⟨fun b => if b then A.K n else Law.pure,fun _ => rfl⟩

def S (n : ℕ) : Scheme where
  toFrame := frame A.pos (A.m n)
  L := A.lift n
  pool := supply T (A.m n)
  fixed := by
    intro b
    cases b
    · exact column_law (frame A.pos (A.m n)) (sample T (A.m n))
    · exact A.target n

theorem large : Tendsto A.m atTop atTop := A.inc.tendsto_atTop

theorem canon (n : ℕ) : Canonical (A.S n).toFrame := canonical _ _

theorem bound : ∀ᶠ n in atTop, Bounded (A.S n) (Degree.envelope (width T)) := by
  filter_upwards [A.large.eventually (env_limit A.pos)] with n hn
  exact ⟨env_three _,supply_cap _ _,fun b => (hn b).1,fun b => (hn b).2⟩

theorem standard : Standard A.S T := by
  have hs : Limits.Poisson (fun n => typical (frame A.pos n)) (width T/2) := sites _
  have ht : Limits.Poisson (fun n => Limits.pointed (frame A.pos n)) (width T/2) := sockets _
  rw [half] at hs ht
  exact ⟨fun i => (sample_moment T i).comp A.large,hs.subsequence A.inc,ht.subsequence A.inc⟩

theorem closed (b : Bool) : Close (fun n => (A.S n).L.kernel b) := by
  cases b
  · exact close_id
  · exact A.tiny

theorem drift (b : Bool) : Vanishes (fun n => (A.S n).drift b) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (Scheme.drift_nn _ _),
    fun a ha => ?_⟩
  filter_upwards [A.closed b (a/2) (by positivity)] with n hn
  exact lt_of_le_of_lt (Law.E_le _ fun _ _ => Law.E_le _ fun _ _ => hn _) (by linarith)

theorem input (b : Bool) : Limit (fun n => (A.S n).pool b) (incoming T b) :=
  (supply_limit T b).sub A.large

theorem outputLaw (b : Bool) :
    Limit (fun n => Binary.fire (A.S n).toFrame b ((A.S n).pool (!b))) (incoming T b) :=
  (out_limit T A.pos b).sub A.large

theorem fieldLaw :
    Limit (fun n => markedLaw A.pos (A.m n) ((A.S n).pool false)) T.data.law :=
  (second_limit A.pos (half T) (supply_limit T false)).sub A.large

theorem scaleLimit : Tendsto (fun n => slope (width T) (A.m n)/2) atTop (𝓝 (T.rate:ℝ)) := by
  rw [← half T]
  exact ((Degree.tends (t := width T)).comp A.large).div_const 2

end Sequence
end ThreeSat.Approximation

