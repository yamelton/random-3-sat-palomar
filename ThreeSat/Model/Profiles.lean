module
public import ThreeSat.Model.Template
import all ThreeSat.Model.Template
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template

variable (T : Template)

def extra (d : Vec T.P.I) : T.Profile := fun c =>
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) d) (T.coord.symm c)

@[simp] theorem extra_l (d : Vec T.P.I) (x : T.L.X) : T.extra d (T.l x) = 0 := by simp [extra,l]
@[simp] theorem extra_r (d : Vec T.P.I) (y : T.R.X) : T.extra d (T.r y) = 0 := by simp [extra,r]
@[simp] theorem extra_e (d : Vec T.P.I) (i : T.P.I) : T.extra d (T.e i) = d i := by simp [extra,e]

theorem extra_pos {d : Vec T.P.I} {c : T.C} (h : 0 < T.extra d c) : ∃ i, c = T.e i := by
  rcases T.coord_cases c with (⟨x,rfl⟩|⟨y,rfl⟩|h')
  · simp at h
  · simp at h
  · exact h'

theorem extra_flip (d : Vec T.P.I) : T.flip.extra d = T.extra d := by
  funext c
  rcases T.coord_cases c with (⟨x,rfl⟩|⟨y,rfl⟩|⟨i,rfl⟩)
  · exact (T.flip.extra_r d x).trans (T.extra_l d x).symm
  · exact (T.flip.extra_l d y).trans (T.extra_r d y).symm
  · exact (T.flip.extra_e d i).trans (T.extra_e d i).symm

@[simp] theorem n_add (x y : T.Profile) : T.n (x+y) = T.n x + T.n y := rfl
@[simp] theorem k_add (x y : T.Profile) : T.k (x+y) = T.k x + T.k y := rfl
@[simp] theorem m_add (x y : T.Profile) : T.m (x+y) = T.m x + T.m y := rfl
@[simp] theorem n_move (u x : T.Profile) : T.n (move u x) = T.n x - T.n u := rfl
@[simp] theorem k_move (u x : T.Profile) : T.k (move u x) = T.k x - T.k u := rfl
@[simp] theorem m_move (u x : T.Profile) : T.m (move u x) = T.m x - T.m u := rfl

@[simp] theorem n_extra (d : Vec T.P.I) : T.n (T.extra d) = 0 := funext (T.extra_l d)
@[simp] theorem k_extra (d : Vec T.P.I) : T.k (T.extra d) = 0 := funext (T.extra_r d)
@[simp] theorem m_extra (d : Vec T.P.I) : T.m (T.extra d) = d := funext (T.extra_e d)

@[simp] theorem n_left (y : T.L.X) : T.n (unitCount (T.l y)) = unitCount y := by
  ext i; simp [n,unitCount,l]
@[simp] theorem k_left (y : T.L.X) : T.k (unitCount (T.l y)) = 0 := by
  ext i; simp [k,unitCount,l,r]
@[simp] theorem m_left (y : T.L.X) : T.m (unitCount (T.l y)) = 0 := by
  ext i; simp [m,unitCount,l,e]
@[simp] theorem n_edge (i : T.P.I) : T.n (unitCount (T.e i)) = 0 := by
  ext j; simp [n,unitCount,e,l]
@[simp] theorem k_edge (i : T.P.I) : T.k (unitCount (T.e i)) = 0 := by
  ext j; simp [k,unitCount,e,r]
@[simp] theorem m_edge (i : T.P.I) : T.m (unitCount (T.e i)) = unitCount i := by
  ext j; simp [m,unitCount,e]

theorem n_del (x : T.Profile) (y : T.L.X) (d : Vec T.P.I) :
    T.n (move (inc (T.l y) (T.extra d)) x) = dec y (T.n x) := by simp [inc,dec]
theorem k_del (x : T.Profile) (y : T.L.X) (d : Vec T.P.I) :
    T.k (move (inc (T.l y) (T.extra d)) x) = T.k x := by simp [inc]
theorem m_del (x : T.Profile) (y : T.L.X) (d : Vec T.P.I) :
    T.m (move (inc (T.l y) (T.extra d)) x) = T.m x - d := by simp [inc]

theorem dec_l (x : T.Profile) (i : T.P.I) : T.n (dec (T.e i) x) = T.n x := by
  change T.n x - T.n (unitCount (T.e i)) = _
  simp
theorem dec_r (x : T.Profile) (i : T.P.I) : T.k (dec (T.e i) x) = T.k x := by
  change T.k x - T.k (unitCount (T.e i)) = _
  simp
theorem dec_e (x : T.Profile) (i : T.P.I) : T.m (dec (T.e i) x) = dec i (T.m x) := by
  change T.m x - T.m (unitCount (T.e i)) = _
  rw [m_edge]; rfl

def room (x : T.Profile) :=
  T.m x ≤ T.L.S.pools (T.n x) ∧ T.m x ≤ T.R.S.pools (T.k x)
def slack (x : T.Profile) : Prop :=
  (∀ c, 0 < x c) ∧ T.room x ∧
  (∀ y : T.L.X, T.L.S.row y ≤ T.m x) ∧ (∀ y : T.R.X, T.R.S.row y ≤ T.m x)

theorem fits {x : T.Profile} (hx : T.room x) :
    Fits T.L.S T.R.S Prod.fst Prod.fst (T.L.vertices (T.n x)) (T.R.vertices (T.k x))
      (T.n x) (T.k x) (T.m x) :=
  ⟨hist_bank _,hist_bank _,hx.1,hx.2⟩

theorem flip_room (x : T.Profile) : T.flip.room x ↔ T.room x := and_comm
theorem flip_slack (x : T.Profile) : T.flip.slack x ↔ T.slack x := by
  unfold slack; rw [flip_room]
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

theorem dec_restore {ι : Type} {x : Vec ι} {i : ι} (h : 0 < x i) :
    inc i (dec i x) = x := by
  funext j
  by_cases he : i = j
  · subst j; rw [inc_self,dec_self]; omega
  · rw [inc_diff he,dec_diff he]

theorem room_dec {x : T.Profile} (h : T.room x) (i : T.P.I) : T.room (dec (T.e i) x) := by
  rw [room,dec_l,dec_r,dec_e]
  exact ⟨le_trans tsub_le_self h.1,le_trans tsub_le_self h.2⟩

end Template
end ThreeSat.Model
