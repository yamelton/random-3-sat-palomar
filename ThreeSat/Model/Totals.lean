module
public import ThreeSat.Model.EdgeGap
import all ThreeSat.Model.EdgeGap
public import ThreeSat.Model.VertexGap
import all ThreeSat.Model.VertexGap
@[expose] public section


/-! Marginal sums of the possible hidden decrements. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


variable {x : T.Profile} {a : T.L.A}

theorem exact_chance (u : T.L.Tuple a) (j : T.L.Pattern a) :
    T.starChance (u,j) x = exactSet (T.L.S.pools (T.n x)) (T.m x) (T.L.S.tag u)
      (T.L.all a) j.val := by rw [starChance,T.L.row]; rfl

theorem chance_sum (hs : T.slack x) (ho : T.holes x) (u : T.L.Tuple a) :
    ∑ j : T.L.Pattern a, T.starChance (u,j) x = 1 := by
  have hm := hs.2.2.1 u
  have h₀ := ho u
  rw [T.L.row] at hm h₀
  simp only [T.exact_chance]
  convert exact_norm hs.2.1.1 hm h₀ using 1
  exact (Finset.sum_subtype _ (fun j => Iff.rfl) _).symm

theorem chance_count (hs : T.slack x) (ho : T.holes x) (u : T.L.Tuple a) (i : T.P.I) :
    ∑ j : T.L.Pattern a, T.starChance (u,j) x * (T.L.removed (u,j) i:ℝ) =
    (T.L.S.row u i:ℝ) * ((T.m x i:ℝ) / T.L.S.pools (T.n x) i) := by
  have hm := hs.2.2.1 u
  have h₀ := ho u
  rw [T.L.row] at hm h₀
  rw [T.L.row]
  simp only [T.exact_chance,Face.removed]
  refine Eq.trans ?_ (exact_hist hs.2.1.1 hm h₀ i)
  exact (Finset.sum_subtype (T.L.all a).powerset (fun j => Iff.rfl) (fun j =>
    exactSet (T.L.S.pools (T.n x)) (T.m x) (T.L.S.tag u) (T.L.all a) j *
      (hist (T.L.S.tag u) j i:ℝ))).symm

abbrev Star := Σ a, T.L.Row a
abbrev UnitEdge := Σ k, T.P.Colour k

def posStar (G : T.Profile → Prop) (j : T.Star) (x : T.Profile) :=
  T.trim G (T.count j.1) x * T.starBias j.2 x
def posEdge (G : T.Profile → Prop) (j : T.UnitEdge) (x : T.Profile) :=
  T.trim G (T.edgeCount j.1) x * T.edgeBias j.1 j.2 x

variable {G : T.Profile → Prop}

theorem vertex_total (hx : G x) (hs : T.slack x) (ho : T.holes x) (f : T.L.X → ℝ) :
    ∑ j, T.posStar G j x * f j.2.1 = ∑ u, T.n x u * f u := by
  rw [Fintype.sum_sigma,← sum_colours T.L.S.classOf (fun u => T.n x u * f u)]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  have he (d : T.L.Pattern a) : T.posStar G ⟨a,u,d⟩ x = T.n x u * T.starChance (u,d) x :=
    T.vertex_weight (P := Law.pure x) (I := Law.pure []) x hx hs (u,d)
  simp only [he,← sum_mul,← mul_sum,T.chance_sum hs ho,mul_one]

theorem vertex_pairs (hx : G x) (hs : T.slack x) (ho : T.holes x) (i : T.P.I) :
    ∑ j, T.posStar G j x * (T.L.removed j.2 i:ℝ) = T.m x i := by
  let c := (T.m x i:ℝ) / T.L.S.pools (T.n x) i
  have he : T.m x i ≤ T.L.S.pools (T.n x) i := hs.2.1.1 i
  have hp : (0:ℝ) < T.L.S.pools (T.n x) i := by exact_mod_cast (hs.1 (T.e i)).trans_le he
  trans ∑ u, (T.n x u:ℝ) * ((T.L.S.row u i:ℝ)*c)
  · rw [Fintype.sum_sigma,← sum_colours T.L.S.classOf (fun u => (T.n x u:ℝ) * ((T.L.S.row u i:ℝ)*c))]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    have H (d : T.L.Pattern a) : T.posStar G ⟨a,u,d⟩ x = T.n x u * T.starChance (u,d) x :=
      T.vertex_weight (P := Law.pure x) (I := Law.pure []) x hx hs (u,d)
    simp only [H,mul_assoc,← mul_sum,T.chance_count hs ho]
    rfl
  · have H : ∑ u, (T.n x u:ℝ)*(T.L.S.row u i:ℝ) = T.L.S.pools (T.n x) i := by
      simp only [Side.pools,Nat.cast_sum,Nat.cast_mul]
    simp_rw [← mul_assoc]
    rw [← sum_mul,H]
    exact mul_div_cancel₀ _ hp.ne'

theorem edge_total (hx : G x) (hs : T.slack x) (f : T.P.I → ℝ) :
    ∑ j, T.posEdge G j x * f j.2 = ∑ i, T.m x i * f i := by
  rw [Fintype.sum_sigma,← sum_colours T.P.f (fun i => T.m x i * f i)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  exact congrArg (· * f i) (T.edge_weight (P := Law.pure x) (I := Law.pure []) x hx hs i)


end Template
end ThreeSat.Model
