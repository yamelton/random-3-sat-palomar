module
public import ThreeSat.Scale.Sample
import all ThreeSat.Scale.Sample
public import ThreeSat.Cavity.Compare
import all ThreeSat.Cavity.Compare
@[expose] public section


/-!
Cost of one deletion under a size-biased profile mixture. The vertex
bound drops the pin at the deleted vertex. This only helps, and avoids
a rare exceptional event in the insertion law. An edge is reversible.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale.Sample

variable {ι J Ω O I G Z A : Type*}

def mixture (P : Law (Vec ι)) (K : Vec ι → Law G) := (P.joint K).MI Prod.fst Prod.snd
def spill (S : Sample ι J Ω O I) (K : Vec ι → Law G) :=
  mixture (S.B.map Prod.fst) K - mixture (S.old.map Prod.fst) K

def posted (S : Sample ι J Ω O I) (g : O → G) := fun x => (S.L x).map g
def view (g : O → G) (z : J → Z) (y : J × O × I) := (g y.2.1,z y.1)
def item (y : J × O × I) := y.2.2
def expense (S : Sample ι J Ω O I) (g : O → G) (z : J → Z) (U : G × Z → Law I) :=
  charge S.draws (view g z) item U

def gap (S : Sample ι J Ω O I) (h : Vec ι → ℝ) :=
  S.B.E fun y => h y.1 - h (move (S.d y.2) y.1)

def credit (S : Sample ι J Ω O I) (g : O → G) (z : J → Z)
    (F : Vec ι × Ω → G) (r : Vec ι × Ω → A) :=
  S.law.entropy (fun y => (F y,r y)) -
  S.law.entropy (fun y => (view g z (S.out y),item (S.out y)))

structure Public (S : Sample ι J Ω O I) (g : O → G) (z : J → Z)
    (F : Vec ι × Ω → G) (r : Vec ι × Ω → A) (code : Vec ι → ℝ)
    (U : G × Z → Law I) (c p : Vec ι × Ω → ℝ) : Prop where
  start : S.law.map F = (S.B.map Prod.fst).bind (S.posted g)
  rank : S.law.condH F r = S.law.E c
  support : ∀ y, 0 < S.law.atom y → 0 < (U (view g z (S.out y))).atom (item (S.out y))
  count : ∀ y, 0 < S.law.atom y → code y.1 + c y - code (S.next y) =
    -log ((U (view g z (S.out y))).atom (item (S.out y))) - p y

variable {S : Sample ι J Ω O I} {g : O → G} {z : J → Z}
    {F : Vec ι × Ω → G} {r : Vec ι × Ω → A} {code : Vec ι → ℝ} {U : G × Z → Law I}
    {c p : Vec ι × Ω → ℝ} {h : Vec ι → ℝ} {D : ℝ} [Fintype J]

theorem gap_eq (hS : S.Correct) (hp : S.Public g z F r code U c p)
    (he : ∀ y, 0 < S.law.atom y → h y.1 - h (S.next y) =
      cost (S.posted g) code y.1 - cost (S.posted g) code (S.next y)) :
    S.gap h = S.expense g z U - S.law.E p + S.spill (S.posted g) -
      S.credit g z F r - S.draws.condH (fun y => g y.2.1) (fun y => z y.1) := by
  let V := S.posted g
  let W := view (I := I) g z
  have hh : S.gap h = (S.B.map Prod.fst).E (cost V code) -
      (S.old.map Prod.fst).E (cost V code) := by
    change S.law.E _ = S.law.E (fun y => cost V code y.1) - S.law.E (fun y => cost V code (S.next y))
    rw [← Law.E_sub]
    exact S.law.E_congr_pos he
  have ha : S.draws.map (fun y => g y.2.1) = (S.old.map Prod.fst).bind V := by
    rw [← hS.transport]
    change (S.law.map (fun y => (S.edit y.1 y.2).1)).map g = _
    rw [hS.after]
    rfl
  have hb : ∀ y, 0 < S.draws.atom y → 0 < (U (W y)).atom (item y) := by
    rw [← hS.transport]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos _ _ _).mp hy
    exact hp.support x hx
  have hc : (S.B.map Prod.fst).E code + S.law.E c - (S.old.map Prod.fst).E code =
      S.draws.E (fun y => -log ((U (W y)).atom (item y))) - S.law.E p := by
    rw [← hS.transport]
    have H := S.law.E_congr_pos hp.count
    rw [Law.E_sub,Law.E_add,Law.E_sub] at H
    exact H
  have hd : S.credit g z F r =
      ((S.B.map Prod.fst).bind V).H + S.law.E c -
      (((S.old.map Prod.fst).bind V).H +
      S.draws.condH (fun y => g y.2.1) (fun y => z y.1) + S.draws.condH W item) := by
    rw [credit,Law.chain,hp.rank,Law.entropy,hp.start]
    change _ - (S.law.map S.out).entropy (fun y => (W y,item y)) = _
    rw [hS.transport,Law.chain]
    unfold W view
    rw [S.draws.chain (fun y => g y.2.1) (fun y => z y.1),Law.entropy,ha]
  rw [hh,profile_identity,profile_identity,hd,expense,charge_eq _ _ _ _ hb]
  unfold publicCost spill mixture
  unfold V W at *
  linarith only [hc]

theorem gap_le (hS : S.Correct) (hp : S.Public g z F r code U c p)
    (he : ∀ y, 0 < S.law.atom y → h y.1 - h (S.next y) =
      cost (S.posted g) code y.1 - cost (S.posted g) code (S.next y))
    (hf : ∀ x y, 0 < S.law.atom x → 0 < S.law.atom y → (F x,r x) = (F y,r y) →
      (view g z (S.out x),item (S.out x)) = (view g z (S.out y),item (S.out y))) :
    S.gap h ≤ S.expense g z U - S.law.E p + S.spill (S.posted g) := by
  have hc : 0 ≤ S.credit g z F r := sub_nonneg.mpr (S.law.entropy_mono _ _ hf)
  rw [gap_eq hS hp he]
  exact (sub_le_self _ (Law.condH_nn _ _ _)).trans (sub_le_self _ hc)

theorem gap_edge (hS : S.Correct)
    {U' : G × Unit → Law I} (hp : S.Public g (fun _ => ()) F r code U' c (fun _ => 0))
    (he : ∀ y, 0 < S.law.atom y → h y.1 - h (S.next y) =
      cost (S.posted g) code y.1 - cost (S.posted g) code (S.next y))
    (hf : ∀ x y, 0 < S.law.atom x → 0 < S.law.atom y →
      ((F x,r x) = (F y,r y) ↔
      (view g (fun _ => ()) (S.out x),item (S.out x)) =
      (view g (fun _ => ()) (S.out y),item (S.out y)))) :
    S.gap h = S.expense g (fun _ => ()) U' + S.spill (S.posted g) := by
  have hc : S.credit g (fun _ => ()) F r = 0 := sub_eq_zero.mpr (S.law.entropy_congr _ _ hf)
  rw [gap_eq hS hp he,hc,Law.E_const,Law.condH_const,sub_zero,sub_zero,sub_zero]

theorem weighted (hS : S.Correct) (h : Vec ι → ℝ) :
    S.b * S.gap h = S.P.E fun x => ∑ j, S.k j x * (h x - h (move (S.d j) x)) :=
  hS.represents (fun y => h y.1 - h (move (S.d y.2) y.1))

end ThreeSat.Scale.Sample
