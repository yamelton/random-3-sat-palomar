module
public import ThreeSat.Scale.Information
import all ThreeSat.Scale.Information
public import ThreeSat.Law.Reweight
import all ThreeSat.Law.Reweight
@[expose] public section


/-!
Sample a profile with a size bias, then a marked configuration.
The transported law records the smaller configuration, hidden deletion
data and former partners. The same description covers either orientation.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale

variable {ι J Ω O I : Type*}

def transport (B : Law (Vec ι × J)) (L : Vec ι → Law O)
    (M : Vec ι → J → O → Law I) :=
  B.bind fun z => ((L z.1).joint (M z.1 z.2)).map (fun p => (z.2,p))

structure Sample (ι J Ω O I : Type*) where
  P : Law (Vec ι)
  g : Vec ι → ℝ
  K : Vec ι → Law Ω
  w : Vec ι → Ω → J
  d : J → Vec ι
  edit : Vec ι → Ω → O × I
  L : Vec ι → Law O
  M : Vec ι → J → O → Law I
  q : J → Vec ι → ℝ

namespace Sample
variable (S : Sample ι J Ω O I)

def b := S.P.E S.g
def k (j : J) (x : Vec ι) := S.g x * S.q j x
def law := (S.P.bias S.g).joint S.K
def tag (z : Vec ι × Ω) := S.w z.1 z.2
def next (z : Vec ι × Ω) := move (S.d (S.tag z)) z.1
def out (z : Vec ι × Ω) := (S.tag z,S.edit z.1 z.2)
def B := S.law.map fun z => (z.1,S.tag z)
def old := S.B.map (shift S.d)
def draws := transport S.old S.L S.M
def possible (x : Vec ι) := 0 < S.P.atom x ∧ 0 < S.g x

structure Correct : Prop where
  nonneg : ∀ x, 0 ≤ S.g x
  positive : 0 < S.b
  cut : ∀ x, S.possible x → ∀ j,
    (S.K x).Slice (fun y => S.w x y = j) (S.edit x) (S.q j x)
      ((S.L (move (S.d j) x)).joint (S.M (move (S.d j) x) j))

variable {S}

theorem Correct.law_pos (h : S.Correct) (z : Vec ι × Ω) :
    0 < S.law.atom z ↔ S.possible z.1 ∧ 0 < (S.K z.1).atom z.2 := by
  rw [law,Law.joint_pos,Law.bias_pos h.nonneg h.positive]
  rfl

theorem Correct.starts (h : S.Correct) (z : Vec ι × J) (hz : 0 < S.B.atom z) :
    S.possible z.1 := by
  obtain ⟨y,hy,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
  exact ((h.law_pos _).mp hy).1

theorem Correct.box (h : S.Correct) {m : ℕ} (hm : boxed m S.P) :
    boxed m (S.B.map Prod.fst) ∧ boxed m (S.old.map Prod.fst) := by
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos _ _ _).mp hx
    exact hm _ (h.starts _ hz).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos S.B (fun z => move (S.d z.2) z.1) _).mp hx
    exact fun i => (Nat.sub_le _ _).trans (hm _ (h.starts _ hz).1 i)

variable [Fintype J]

theorem Correct.represents (h : S.Correct) : Represents S.P S.B S.k S.b := by
  intro f
  rw [B,Law.E_map,law,Law.E_joint,b,Law.bias_E h.nonneg h.positive]
  apply Law.E_congr_pos
  intro x hx
  by_cases hp : 0 < S.g x
  · have H := h.cut x ⟨hx,hp⟩
    change S.g x * ((S.K x).map (S.w x)).E (fun j => f (x,j)) = _
    rw [Law.E_full,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Law.map_atom,(H j).prob,k,mul_assoc]
  · have he := le_antisymm (not_lt.mp hp) (h.nonneg x)
    simp [he,k]

theorem Correct.transport (h : S.Correct) : S.law.map S.out = S.draws := by
  apply Law.ext
  intro f
  simp only [draws,Scale.transport,old,B,Law.E_bind,Law.E_map,law,Law.E_joint]
  apply Law.E_congr_pos
  intro x hx
  have H := h.cut x ((Law.bias_pos h.nonneg h.positive _).mp hx)
  exact congrArg (fun Q => Law.E Q f) (Law.join_slices H)

theorem Correct.after (h : S.Correct) :
    S.law.map (fun z => (S.edit z.1 z.2).1) = (S.law.map S.next).bind S.L := by
  change (S.law.map S.out).map (fun z => z.2.1) = (S.old.map Prod.fst).bind S.L
  rw [h.transport]
  apply Law.ext
  intro f
  simp [draws,Scale.transport]

end Sample

theorem transport_tv (B C : Law (Vec ι × J)) (L : Vec ι → Law O)
    (M : Vec ι → J → O → Law I) :
    (transport B L M).tv (transport C L M) ≤ B.tv C := Law.tv_bind _ _ _

namespace Window
variable {W : Window ι} [Fintype ι] [Fintype J] {G : Type*}

theorem sample_mi {S : ℕ → Sample ι J Ω O I}
    (h : ∀ᶠ m in atTop, (S m).Correct)
    (hp : ∀ m, (S m).P = W.weights m)
    {Q : Law J} {a : ℝ} (ha : 0 < a)
    (hk : ∀ j, W.close (fun m => (S m).k j) (a * Q.atom j))
    {d : J → Vec ι} (hd : ∀ m, (S m).d = d)
    (K : ℕ → Vec ι → Law G) :
    Tendsto (fun m => (((S m).B.map Prod.fst).joint (K m)).MI Prod.fst Prod.snd -
      (((S m).old.map Prod.fst).joint (K m)).MI Prod.fst Prod.snd) atTop (𝓝 0) := by
  have hb : W.Bias (fun m => (S m).B) (fun m => (S m).k) (fun m => (S m).b) Q a := by
    refine ⟨ha,?_,hk⟩
    filter_upwards [h] with m hm
    rw [← hp m]
    exact hm.represents
  have hc : ∀ᶠ m in atTop, boxed m ((S m).B.map Prod.fst) ∧ boxed m ((S m).old.map Prod.fst) := by
    filter_upwards [h] with m hm
    refine hm.box ?_
    rw [hp]
    exact fun _ hx => profile_cap hx
  apply mix_diff (hc.mono fun _ hz => hz.1) (hc.mono fun _ hz => hz.2)
  simpa only [Sample.old,hd,Law.map_map,Function.comp_def,shift] using! hb.tv d

end Window
end ThreeSat.Scale
