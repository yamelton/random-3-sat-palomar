module
public import ThreeSat.Binary.Read
import all ThreeSat.Binary.Read
@[expose] public section


/-! Exact information with the same channels and consistent priors. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

namespace Construction
open Plant
variable {M : Type} (S : Scheme) (n : ℕ) (L : Message M)

def sitePrior (x : Star) (u : Row Inside) :=
  tuple true x.1 (fun i => number false (u i))
def edgePrior (k : Key) (u : Inside) :=
  edge true (S.estimate true n k.1) (number false u)

def nominal (x : Star) :=
  (asking S n x).E fun u =>
    info (sitePrior x u) (read true x.1 (Rrow S n L u))

def nominalEdge (k : Key) :=
  (S.estimated n false k.2).E fun u =>
    info (edgePrior S n k u) (pair (primary S n L k.1) (combined S n L u))

theorem clause_identity :
    fromStar S.toFrame false (experiments S n L) =
    (S.classes false n).E (fun x =>
      info (S.fitted false n x) (read false x.1 (Lrow S n L x))) := by
  rw [fromStar,Frame.classes,Law.E_joint]
  apply Law.E_congr
  intro a
  refine Eq.trans (iid_local a.ports _ (primary S n L) (adjusted false a)
    (adjusted_congr _ _)).symm ?_
  exact Law.E_congr _ fun t => (equiv a (Lrow S n L (a,t)) (b := false)).symm

theorem site_prior_eq {x : Star} {u : Row Inside}
    (hu : 0 < (asking S n x).atom u) :
    sitePrior x u = tuple true x.1 (rate (Rrow S n L u)) := by
  have he : bits x.1.ports (Survey.val (fun i => number false (u i))) =
      bits x.1.ports (Survey.val (rate (Rrow S n L u))) := by
    unfold bits
    apply Law.batch_congr
    intro i hi
    have hu' : 0 < (S.estimated n false (x.2 i)).atom (u i) := Law.batch_pos hu hi
    simp only [Survey.val,rate,Rrow,combined_rate S n L hu']
  unfold sitePrior tuple source
  rw [he]

theorem site_identity :
    fromStar S.toFrame true (conjunction S.toFrame (experiments S n L)) =
    (S.classes true n).E (nominal S n L) := by
  rw [fromStar,Frame.classes,Law.E_joint,← combined_dist]
  apply Law.E_congr
  intro a
  refine Eq.trans (iid_local a.ports _ (combined S n L) (adjusted true a)
    (adjusted_congr _ _)).symm ?_
  refine Eq.trans (observe (s := a.ports) (fun _ => S.history false n)
    (fun _ => S.estimated n false) (fun u => adjusted true a (Rrow S n L u))).symm ?_
  refine Law.E_congr _ fun t => Law.E_congr_pos (asking S n (a,t)) fun u hu => ?_
  rw [site_prior_eq S n L hu]
  exact (equiv a (Rrow S n L u) (b := true)).symm

theorem edge_identity :
    ((experiments S n L).prod (conjunction S.toFrame (experiments S n L))).E
      (fun z => edgeInfo z.1 z.2) = (S.pairs n).E (nominalEdge S n L) := by
  rw [← combined_dist,experiments,Frame.pairs,Law.E_prod,Law.E_prod,Law.E_map]
  apply Law.E_congr
  intro x
  rw [Law.E_map,Law.E_bind]
  apply Law.E_congr; intro y
  rw [nominalEdge]
  apply Law.E_congr_pos; intro u hu
  rw [edgeInfo,combined_rate S n L hu]
  rfl

theorem cost_ideal :
    evaluate S.toFrame (experiments S n L) =
    S.beta * (S.pairs n).E (nominalEdge S n L)
      - (S.classes true n).E (nominal S n L)
      - S.ratio * (S.classes false n).E (fun x =>
        info (S.fitted false n x) (read false x.1 (Lrow S n L x))) := by
  rw [evaluate,edge_identity,site_identity,clause_identity]

end Construction
end ThreeSat.Binary
