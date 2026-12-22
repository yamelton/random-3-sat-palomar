module
public import ThreeSat.Model.Vertex
import all ThreeSat.Model.Vertex
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices} {a : T.L.A}

theorem pre_count {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.count a x = T.count a (T.after w x) + 1 := by
  unfold count
  rw [T.pre_n hx w,Face.counts_inc,w.1.property,inc_self]

theorem pre_tuple {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    T.n x w.1 = T.n (T.after w x) w.1 + 1 := by rw [T.pre_n hx w,inc_self]

theorem post_room {x : T.Profile} (hx : T.slack x) (ho : T.holes x) (w : T.L.Row a) :
    T.room (T.after w x) := by
  have he := ho w.1
  unfold openings at he
  have h₀ := (le_tsub_iff_right hx.2.1.1).mp he
  have h₁ : T.m x ≤ T.L.S.pools (T.n (T.after w x)) := by
    conv_rhs at h₀ => rw [T.pre_n hx w,Face.pools_inc]
    rw [add_comm] at h₀
    exact le_of_add_le_add_right h₀
  rw [room,after_k,after_m]
  exact ⟨le_trans tsub_le_self h₁,le_trans tsub_le_self hx.2.1.2⟩

set_option maxHeartbeats 600000 in
theorem vertex_slice {x : T.Profile} (hx : T.slack x) (w : T.L.Row a) :
    (T.law x).Slice (fun z => T.picked a x z = w) (T.splitStar a x) (T.starBias w x)
      ((T.law (T.after w x)).joint (fun p => Law.draw (T.lists w (T.after w x) p))) := by
  have H0 := T.pre_vertices hx w
  letI : DecidableEq T.L.V := fun v u => Classical.propDecidable (v = u)
  have Hv : T.L.vertices (T.n x) = insert (T.last a x) (T.L.vertices (T.n (T.after w x))) := by
    rw [H0]
    ext p
    simp
  have hh := T.fits hx.2.1
  rw [Hv,T.pre_n hx w] at hh
  have H := Fits.vertex (L := T.L.S) (R := T.R.S) (a := Prod.fst) (b := Prod.fst)
    (n := T.n (T.after w x)) (k := T.k x) (m := T.m x) (v := T.last a x)
    (s := T.L.vertices (T.n (T.after w x))) (t := T.R.vertices (T.k x))
    hh (T.last_new hx w) (y := w.1.val) (j := w.2.val)
    w.1.property (T.L.allowed w.2) (T.removed_le hx w)
  rw [T.L.vertex_counts,← Hv] at H
  have ha : inc w.1.val (T.n (T.after w x)) = T.n x := (T.pre_n hx w).symm
  unfold inc at ha
  rw [ha] at H
  have hb : ((T.n (T.after w x) w.1 + 1:ℝ) /
      (T.L.counts (T.n (T.after w x)) (T.last a x).1 + 1:ℝ)) =
      (T.n x w.1:ℝ) / T.count a x := by
    rw [T.pre_count hx w,T.pre_tuple hx w,Nat.cast_succ,Nat.cast_succ]
    rfl
  rw [hb] at H
  apply Law.Slice.event (E := fun z => z.1.1 (T.last a x) = w.1.val ∧
    wiresAt (T.last a x) (T.L.S.width a) z = bunch (T.last a x) w.2.val)
  · unfold law lists requests t
    rw [after_k,after_m,← T.last_fresh hx w]
    exact H
  · intro z hz
    exact (T.picked_iff hx hz w).symm

set_option maxHeartbeats 600000 in
theorem vertex_correct (h : 0 < (T.vertex P G I a).b) : (T.vertex P G I a).Correct := by
  refine ⟨trim_nn _ _ _,h,?_⟩
  intro x hx w
  have hs : T.slack x := (T.trim_pos hx.2).2.1
  have H := (T.vertex_slice hs w).pinned I (T.after w x)
  refine H.change ?_
  intro y _ he
  change T.picked a x y.2 = w at he
  simp only [vertex,dropStar,he]

theorem vertex_weight (x : T.Profile) (hx : G x) (hs : T.slack x) (w : T.L.Row a) :
    (T.vertex P G I a).k w x = (T.n x w.1:ℝ) * T.starChance w x := by
  have h : 0 < (T.count a x:ℝ) := by exact_mod_cast T.count_pos hs a
  change T.trim G (T.count a) x * T.starBias w x = _
  rw [trim,if_pos ⟨hx,hs⟩,starBias,← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem vertex_zero (x : T.Profile) (hx : ¬G x) (w : T.L.Row a) :
    (T.vertex P G I a).k w x = 0 := by
  change T.trim G (T.count a) x * _ = _
  rw [trim,if_neg (mt And.left hx),zero_mul]

def drawVertex (W : Window T.C) (I : ℕ → T.Indices) (a : T.L.A) (b : ℕ) :=
  T.vertex (W.weights b) (W.keep b) (I b) a


end Template
end ThreeSat.Model
