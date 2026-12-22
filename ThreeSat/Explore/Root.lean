module
public import ThreeSat.Explore.Site
import all ThreeSat.Explore.Site
public import ThreeSat.Explore.Pass
import all ThreeSat.Explore.Pass
@[expose] public section


/-! A distinguished vertex is removed from the fresh set without
consuming any of its ports. Sum the branch probabilities over sockets. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

variable {α β : Type} {l : Filter α} {l' : Filter β} {N : α → ℝ}
    {d : α → Desk L R} {p : α → L.Port} {q : α → R.Port} {i : P.I}


def reserve (d : Desk L R) (v : L.V) : Desk L R := ⟨d.l.reserve v,d.r,d.m,d.old⟩

theorem Regular.reserve (h : Regular l N d) (v : α → L.V) :
    Regular l N (fun z => Explore.reserve (d z) (v z)) := by
  refine ⟨h.top,?_,scale_erase h.top h.nodesL (fun y => (L.active y).1) v,
    h.nodesR,h.poolL,h.poolR,h.counts⟩
  filter_upwards [h.ok] with z hz
  exact ⟨hz.left.reserve _,hz.right,hz.room,hz.skipL,hz.skipR⟩

variable {F : Test L R} {f : L.X → ℕ → ℝ}

theorem Branch.root (hf : Branch F f) (h : Regular l N d) (y : L.X)
    {j : ℕ} (hj : j ∈ slots L y) :
    Tendsto (fun z => (Law.draw (roll (d z).l y)).E
      (fun v => (d z).sees (F (v,j)))) l (𝓝 (f y j)) := by
  apply tendsto_mean
  have ha := across_left l (partner d y)
  have he := (h.comp ha).reserve Prod.snd
  have hu := hf (Job.empty L R) 1 (Job.empty_limit _ _) y j hj he (fun z => ((),z.2)) (by
    filter_upwards [ha.eventually h.ok,h.partner_mem y] with z ho hz
    refine ⟨⟨True.intro,hz.2,disjoint_empty_right _⟩,?_,?_⟩
    · simp only [Job.attach,Job.empty,union_empty]
      apply (ho.left.all hz.1).mono
      rw [hz.2]
      exact image_mono _ (erase_subset _ _)
    · exact fun _ hp => (notMem_empty _ hp).elim)
  rw [one_mul] at hu
  refine hu.congr ?_
  intro z
  apply Law.E_congr
  intro w
  simp [Job.empty,Job.attach]

def massAt (F : Test L R) (d : Desk L R) (y : L.X) (j : ℕ) :=
  ∑ v ∈ roll d.l y, d.sees (F (v,j))

theorem Branch.each (hf : Branch F f) (h : Regular l N d) (y : L.X)
    {j : ℕ} (hj : j ∈ slots L y) :
    Tendsto (fun z => massAt F (d z) y j / N z) l (𝓝 (L.d y * f y j)) := by
  refine ((h.nodesL y).mul (hf.root h y hj)).congr' ?_
  filter_upwards [h.large y] with z hz
  have hn : (roll (d z).l y).Nonempty := card_pos.mp hz
  rw [Law.E_draw hn,card_roll,div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity)]
  rfl

def score (L : Face P) (f : L.X → ℕ → ℝ) :=
  ∑ y, L.d y * ∑ j ∈ slots L y, f y j

def total (F : Test L R) (d : Desk L R) :=
  ∑ y, ∑ j ∈ slots L y, massAt F d y j

theorem Branch.sum (hf : Branch F f) (h : Regular l N d) :
    Tendsto (fun z => total F (d z)/N z) l (𝓝 (score L f)) := by
  simpa only [total,score,mul_sum,sum_div] using
    tendsto_finset_sum univ (fun y _ => tendsto_finset_sum (slots L y)
      (fun j hj => hf.each h y hj))

end ThreeSat.Explore
