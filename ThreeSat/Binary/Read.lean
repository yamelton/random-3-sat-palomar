module
public import ThreeSat.Binary.Experiments
import all ThreeSat.Binary.Experiments
@[expose] public section


/-! Reprice the actual observation channels and their comparison
channels on the same underlying public extensions. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

variable [Inhabited Ω]
def read (b : Bool) (a : Board) (B : Row (Box Ω)) (c : Configuration) :=
  Law.batch a.ports fun i => (B i).K (incoming b (c i))

theorem adjusted_congr (b : Bool) (a : Board) (A B : Row (Box Ω))
    (h : ∀ i ∈ a.ports, A i = B i) : adjusted b a A = adjusted b a B := by
  have he : base a.ports A = base a.ports B := by
    unfold base bits
    apply Law.batch_congr; intro i hi
    simp only [Survey.val,rate,h i hi]
  have hk : output a.ports A = output a.ports B := by
    funext z; unfold output
    apply Law.batch_congr; intro i hi
    rw [h i hi]
  change info ((base _ A).given _) _ = info ((base _ B).given _) _
  rw [he,hk]

variable {M : Type}

namespace Construction
open Plant
variable (S : Scheme) (n : ℕ) (L : Message M)

def Lrow (u : Star) : Row (Box (Signal M)) := fun i => primary S n L (u.2 i)
def Rrow (u : Row Inside) : Row (Box (Row (Signal M))) := fun i => combined S n L (u i)

def asking (u : Star) := Law.batch u.1.ports fun i => S.estimated n false (u.2 i)

def extended (x : Star) :=
  (asking S n x).E fun u => info (S.paint true n x) (read true x.1 (Rrow S n L u))

def edgeAt (k : Key) :=
  (S.estimated n false k.2).E fun u =>
    info (S.link n k) (pair (primary S n L k.1) (combined S n L u))

def right (S : Scheme) (n : ℕ) (L : Message M) := Plant.advance false (S.H n) L

theorem clause_read {L : Message M} (h : Tied L) (x : Star) :
    (S.build n).starRead false (inward true L) x = read false x.1 (Lrow S n L x) := by
  funext c
  apply Law.batch_congr
  intro i _
  exact top S n h (x.2 i) (c i)

theorem site_read {L : Message M} (h : Tied L) (x : Star) :
    info (S.paint true n x) ((S.build n).starRead true (inward false (right S n L)) x) =
    extended S n L x := by
  let K (c : Configuration) (i : ℕ) (u : Inside) :=
    (combined S n L u).K (incoming true (c i))
  refine Eq.trans ?_ (reveal_batch x.1.ports (S.paint true n x)
    (fun i => S.estimated n false (x.2 i)) K encode (fun _ _ => node_injective S n))
  refine info_congr (fun c _ => ?_)
  apply Law.batch_congr
  intro i _
  exact advance S n h (x.2 i) (c i)

theorem pair_read {L : Message M} (h : Tied L) (k : Key) :
    info (S.link n k) (edgeRead (inward true L) (inward false (right S n L)) k) =
    edgeAt S n L k := by
  let K (s : State) (u : Inside) := (combined S n L u).K (incoming true s)
  let A (s : State) := (primary S n L k.1).K (incoming false s)
  refine Eq.trans ?_ (reveal_pair _ A (S.estimated n false k.2) K encode (node_injective S n))
  refine info_congr (fun s _ => ?_)
  exact congrArg₂ Law.prod (top S n h k.1 s) (advance S n h k.2 s)

theorem cost_read {L : Message M} (h : Tied L) :
    (S.build n).totalMI (inward true L) (inward false (right S n L)) =
    S.beta * (S.pairs n).E (edgeAt S n L)
      - (S.classes true n).E (extended S n L)
      - S.ratio * (S.classes false n).E (fun x =>
        info (S.paint false n x) (read false x.1 (Lrow S n L x))) := by
  have he : (S.build n).edgeMI (inward true L) (inward false (right S n L)) =
      (S.pairs n).E (edgeAt S n L) := Law.E_congr _ (pair_read S n h)
  have ht : (S.build n).starMI true (inward false (right S n L)) =
      (S.classes true n).E (extended S n L) := Law.E_congr _ (site_read S n h)
  rw [Plant.totalMI,he,ht,Plant.starMI]
  simp only [clause_read S n h]
  rfl

end Construction
end ThreeSat.Binary

