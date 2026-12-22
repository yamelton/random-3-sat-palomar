module
public import ThreeSat.Encode.Shape
import all ThreeSat.Encode.Shape
@[expose] public section


/-! Any sequence of profiles approaching the target has the same limit
of the explicit coding costs, independent of the planted entropy deficit. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {T : Template}

variable {α : Type} {l : Filter α} {N : α → ℝ} {x : α → T.Profile}


structure Growth (T : Template) (l : Filter α) (N : α → ℝ) (x : α → T.Profile) : Prop where
  top : Tendsto N l atTop
  scale : Scaled l N x (T.goal 0)

namespace Growth
variable (h : Growth T l N x)
include h

theorem flip : Growth T.flip l N x :=
  ⟨h.top,by rw [Template.goal_flip]; exact h.scale⟩

theorem left : Scaled l N (fun z => T.n (x z)) T.L.d :=
  fun i => by simpa only [Template.goal_l] using! h.scale (T.l i)
theorem right : Scaled l N (fun z => T.k (x z)) T.R.d :=
  h.flip.left
theorem edge : Scaled l N (fun z => T.m (x z)) T.P.e :=
  fun i => by simpa only [Template.goal_e,sub_zero,one_mul] using! h.scale (T.e i)
theorem first : Scaled l N (fun z => (T.summary (x z)).1) T.L.mass :=
  h.left.collect _
theorem second : Scaled l N (fun z => (T.summary (x z)).2.1) T.R.mass :=
  h.right.collect _
theorem third : Scaled l N (fun z => (T.summary (x z)).2.2) T.P.mass :=
  h.edge.collect _

theorem n : Tendsto (fun z => (numVars T (x z):ℝ) / N z) l (𝓝 (variableMass T)) :=
  sum_scale h.first
theorem m : Tendsto (fun z => (clauses T (x z):ℝ) / N z) l (𝓝 (clauseMass T)) :=
  sum_scale h.second
theorem w : Tendsto (fun z => (pairs T (x z):ℝ) / N z) l (𝓝 (wireMass T)) :=
  sum_scale h.third
theorem n_top : Tendsto (fun z => numVars T (x z)) l atTop :=
  int_top h.top (var_pos T) h.n
theorem m_top : Tendsto (fun z => clauses T (x z)) l atTop :=
  int_top h.top (cl_pos T) h.m

variable (F : Format T)
theorem capacity : Tendsto (fun z => (F.D.capacity (T.summary (x z)).1:ℝ) / N z)
    l (𝓝 (wireMass T)) := by
  rw [← F.volume]
  exact dot_nat h.first F.D.width
theorem spare : Tendsto (fun z =>
    ((F.D.capacity (T.summary (x z)).1 - pairs T (x z) : ℕ):ℝ)/N z) l (𝓝 0) := by
  simpa only [sub_self] using tsub_scale h.top (h.capacity F) h.w le_rfl
theorem terminals : Tendsto (fun z => (F.D.terminals (T.summary (x z)).1:ℝ) / N z)
    l (𝓝 F.endMass) :=
  dot_nat h.first _
theorem orders : Tendsto (fun z => F.D.orderCost (T.summary (x z)).1 / N z)
    l (𝓝 (Format.orderMass T)) :=
  dot_scale h.first _
include F in
theorem idle : Tendsto (fun z =>
    ((clauses T (x z)*3 - pairs T (x z) : ℕ):ℝ)/N z) l (𝓝 0) := by
  have hm : Tendsto (fun z => ((clauses T (x z)*3 : ℕ):ℝ)/N z) l (𝓝 (wireMass T)) := by
    simpa only [div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat,F.clause_volume] using
      h.m.mul_const 3
  simpa only [sub_self] using tsub_scale h.top hm h.w le_rfl

theorem billing (a b : ℝ) :
    Tendsto (fun z => bill T.L.A T.R.A (numVars T (x z)) (clauses T (x z)) (pairs T (x z))
      (F.D.capacity (T.summary (x z)).1 - pairs T (x z)) (F.D.terminals (T.summary (x z)).1)
      a b / N z) l (𝓝 ((variableMass T * blank a + F.endMass * written a Unit) +
      Format.overhead T b)) := by
  have hu := (h.n.mul_const (blank a)).add ((h.terminals F).mul_const (written a Unit))
  have hl := (h.n.mul_const (blank b)).add ((h.spare F).mul_const (written b T.L.A))
  have hr := ((h.m.mul_const 3).mul_const (blank b)).add ((h.idle F).mul_const (written b T.R.A))
  simpa only [Format.overhead,zero_mul,add_zero,div_mul_eq_mul_div,bill,add_div] using
    hu.add (hl.add hr)

theorem price (a b : ℝ) :
    Tendsto (fun z => F.price (x z) a b / N z) l (𝓝 (F.cost a + Format.overhead T b)) := by
  have he := edge_limit (var_pos T) h.n h.third h.top T.P.pos
  have hl := allocation_limit h.first h.top T.L.pos
  have hr := allocation_limit h.second h.top T.R.pos
  rw [Format.cost,Format.surplus_eq,add_assoc]
  refine (((he.sub (hl.add hr)).add (h.orders F)).add (h.billing F a b)).congr ?_
  intro z
  unfold Format.price pairs
  ring

end Growth

end ThreeSat.Encode

