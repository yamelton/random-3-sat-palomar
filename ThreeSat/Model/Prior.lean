module
public import ThreeSat.Model.Selection
import all ThreeSat.Model.Selection
@[expose] public section


/-! Conditional colour and tuple laws, with only positive entries. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

variable {ι κ : Type}

def refineAs {p : ι → Prop} [Nonempty {x // p x}] (x : ι) : {x // p x} :=
  if h : p x then ⟨x,h⟩ else Classical.arbitrary _

theorem refineAs_eq {p : ι → Prop} [Nonempty {x // p x}] {x : ι} (h : p x) (y : {x // p x}) :
    refineAs x = y ↔ x = y.val := by simp [refineAs,h,Subtype.ext_iff]

variable [Fintype ι]

theorem aggregate_eq (f : ι → κ) (d : ι → ℝ) (k : κ) :
    aggregate f d k = ∑ x : {x // f x = k}, d x.val := by
  rw [aggregate]
  exact Finset.sum_subtype _ (fun i => by simp) d

theorem sum_colours [Fintype κ] (f : ι → κ) (g : ι → ℝ) :
    (∑ k, ∑ x : {x // f x = k}, g x.val) = ∑ x, g x := by
  simp_rw [← aggregate_eq,aggregate]
  exact sum_fiberwise_of_maps_to (fun i _ => mem_univ (f i)) g

theorem lift_count (f : ι → κ) (u : Vec ι) (k : κ) :
    (collect f u k:ℝ) = aggregate f (fun i => (u i:ℝ)) k := by
  simp only [collect,aggregate,Nat.cast_sum]

theorem collect_pos {f : ι → κ} (hf : Function.Surjective f) {u : Vec ι} (hu : ∀ i, 0 < u i)
    (k : κ) : 0 < collect f u k := by
  obtain ⟨i,hi⟩ := hf k
  exact sum_pos (fun x _ => hu x) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

def prior (f : ι → κ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (k : κ) (hp : 0 < aggregate f d k) :=
  Law.weighted (univ : Finset {x // f x = k}) (fun x => d x.val / aggregate f d k)
    (fun x => div_nonneg (hd _).le hp.le)
    (by rw [← sum_div,← aggregate_eq,div_self hp.ne'])

theorem prior_E (f : ι → κ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (k : κ) (hp : 0 < aggregate f d k) (g : {x // f x = k} → ℝ) :
    (prior f d hd k hp).E g = ∑ x, d x.val / aggregate f d k * g x := rfl

theorem prior_atom (f : ι → κ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (k : κ) (hp : 0 < aggregate f d k) (x : {x // f x = k}) :
    (prior f d hd k hp).atom x = d x.val / aggregate f d k := by
  simp [Law.atom,Law.mass,prior_E,ind]

namespace Palette
variable (P : Palette)

def prior (k : P.K) : Law (P.Colour k) :=
  Model.prior P.f P.e (fun i => (P.active i).1) k (P.pos k)

theorem weight {k : P.K} (i : P.Colour k) :
    (P.prior k).atom i = P.e i / P.mass k := prior_atom _ _ _ _ _ _

end Palette

namespace Face
variable {P : Palette} (L : Face P)

def prior (a : L.A) : Law (L.Tuple a) :=
  Model.prior L.S.classOf L.d (fun i => (L.active i).1) a (L.pos a)

theorem weight {a : L.A} (x : L.Tuple a) :
    (L.prior a).atom x = L.d x / L.mass a := prior_atom _ _ _ _ _ _

end Face

namespace Template
variable (T : Template)

def trim (G : T.Profile → Prop) (b : T.Profile → ℕ) (x : T.Profile) : ℝ :=
  if G x ∧ T.slack x then b x else 0

theorem trim_pos {G : T.Profile → Prop} {b : T.Profile → ℕ} {x : T.Profile}
    (h : 0 < T.trim G b x) : G x ∧ T.slack x ∧ 0 < b x := by
  dsimp only [trim] at h
  split at h
  · exact ⟨by tauto,by tauto,by exact_mod_cast h⟩
  · exact False.elim (lt_irrefl _ h)

theorem trim_nn (G : T.Profile → Prop) (b : T.Profile → ℕ) (x : T.Profile) :
    0 ≤ T.trim G b x := by unfold trim; split <;> positivity

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem trim_close {f : T.Profile → ℕ} {a : ℝ}
    (hf : Near W.region (amp ∘ Prod.fst) (fun z => (f z.2:ℝ) / W.N z.1) a) :
    W.close (fun m => T.trim (W.keep m) f) a := by
  refine ⟨hf.cong ?_,Eventually.of_forall ?_⟩
  · filter_upwards [W.mem,h.scales.slack] with z hz hs
    simp [trim,hz,hs]
  · intro m x hx
    simp [trim,hx]

theorem trim_active {f : T.Profile → ℕ} {a : ℝ}
    (hf : Near W.region (amp ∘ Prod.fst) (fun z => (f z.2:ℝ) / W.N z.1) a)
    (ha : 0 < a) :
    ∀ᶠ m in atTop, 0 < (W.weights m).E (T.trim (W.keep m) f) := by
  filter_upwards [(W.mean (h.trim_close hf)).lim.eventually (lt_mem_nhds ha),
    W.size.top.eventually (eventually_gt_atTop 0)] with m hm hn
  simpa only [zero_mul] using (lt_div_iff₀ hn).mp hm

end Runs
end Template
end ThreeSat.Model
