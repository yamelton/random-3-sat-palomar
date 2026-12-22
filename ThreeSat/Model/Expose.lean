module
public import ThreeSat.Model.Transport
import all ThreeSat.Model.Transport
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
namespace Template.Insertion

variable {T : Template} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

def draw (W : Window T.C) (b : ℕ) :=
  D.prior.bind fun y => ((T.sample W b).joint (D.kernel y)).map (Prod.mk y)

def expose (w : Y × T.Record × I) := (T.showAll w.2.1,w.2.2)

omit [Fintype J] [Fintype Y] in
theorem disintegrate (W : Window T.C) (b : ℕ) (f : Y × T.Record × I → ℝ) :
    (D.draw W b).E f =
    (T.seen W b).E (fun g => (D.product W b g).E fun w =>
      (D.kernelAt w).E fun i => f (w.1,w.2,i)) := by
  simp only [draw,Law.E_bind,Law.E_map,Law.E_joint,product,Law.E_prod,kernelAt]
  rw [(T.seen W b).E_comm]
  apply Law.E_congr
  intro y
  unfold seen Template.posterior
  exact ((T.sample W b).cond_E T.showAll
    (fun _ z => (D.kernel y z).E fun i => f (y,z,i))).symm

omit [Fintype J] [Fintype Y] in
theorem exposed (W : Window T.C) (b : ℕ) :
    (D.draw W b).map (expose (T := T)) = (T.seen W b).joint (D.actual W b) := by
  apply Law.ext
  intro f
  rw [Law.E_map,disintegrate,Law.E_joint]
  apply Law.E_congr_pos
  intro g hg
  rw [actual,Law.E_bind]
  apply Law.E_congr_pos
  rintro ⟨y,z⟩ hw
  obtain ⟨_,rfl⟩ := posterior_cases hg ((Law.prod_pos _ _ (y,z)).mp hw).2
  rfl

variable {D}

theorem AccurateLimit.moved (h : D.AccurateLimit) (hw : T.Runs W ε) (d : T.Profile) :
    ∀ᶠ b in atTop, ∀ x, W.keep b x →
    ∀ z, 0 < (T.record (T.pins b) (move d x)).atom z →
    ∀ y, Cap (D.kernel y z) (D.uniform (T.showAll z)) D.bound := by
  have hh := hw.scales.moved d
  filter_upwards [eventually_across.mp (h hw d 1 zero_lt_one),
    eventually_across.mp hh.slack] with b hb hs x hx z hz y
  obtain ⟨p,hp,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
  have hv := (T.support (hs x hx).2.1 _).mp ((Law.prod_pos _ _ p).mp hp).2
  exact (hb x hx).cap _ rfl hv y

theorem AccurateLimit.capped (h : D.AccurateLimit) (hw : T.Runs W ε) :
    ∀ᶠ b in atTop, Capped (T.seen W b) (D.actual W b) D.uniform D.bound :=
  (h.good hw zero_lt_one).mono fun _ hb => hb.cap

end Template.Insertion

namespace Template
variable {T : Template} {W : Window T.C} {ε : ℝ} {M I O Z : Type}
    {d : M → T.Profile} {K : T.Profile → M → T.Record → Law I}
    {P : ℕ → Law (T.Profile × M)} {f : M → Z} {U : T.Public × Z → Law I}
    {B : ℝ}

theorem cap_moved
    (h : ∀ᶠ b in atTop, ∀ x : T.Profile × M, 0 < (P b).atom x → W.keep b x.1)
    (hk : ∀ᶠ b in atTop, ∀ m x, W.keep b x →
      ∀ z, 0 < (T.record (T.pins b) (move (d m) x)).atom z →
      Cap (K (move (d m) x) m z) (U (T.showAll z,f m)) B) :
    ∀ᶠ b in atTop, let L := transport ((P b).map (shift d)) (T.record (T.pins b)) K
      Capped (L.map (Sample.view T.showAll f))
        (Cavity.posterior L (Sample.view T.showAll f) Sample.item) U B := by
  filter_upwards [h,hk] with b hb hk'
  apply transport_cap
  intro q hq z hz
  obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos _ _ _).mp hq
  exact hk' x.2 x.1 (hb x hx) z hz

end Template
end ThreeSat.Model
