module
public import ThreeSat.Law.Pack
import all ThreeSat.Law.Pack
public import ThreeSat.Law.Pinned
import all ThreeSat.Law.Pinned
@[expose] public section


/-! Conditional laws under a change of representation and revealed random indices. -/
open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete
namespace Law

variable {ι J K Ω A Γ : Type*}

theorem E_fiber (P : Law Ω) (f : Ω → Γ) {y : Γ} (hy : 0 < (P.map f).atom y) (k : Ω → ℝ) :
    (P.fiber f y).E k = (P.E fun x => ind (f x = y)*k x)/(P.map f).atom y :=
  P.E_given (E := fun x => f x = y) hy k

theorem post_repr {B D : Type*} (P : Law Ω)
    (t : Ω → Γ) (f : Ω → A) (g : Γ → B) (U : Ω → D) (V : Γ → D)
    {x : Ω} (hx : 0 < P.atom x)
    (hf : ∀ y, 0 < P.atom y → (g (t y) = g (t x) ↔ f y = f x))
    (ht : ∀ y, 0 < P.atom y → V (t y) = U y) :
    ((P.map t).post g (t x)).map V = (P.post f x).map U := by
  have ha := hx.trans_le (P.atom_le_map f x)
  have he : (P.map t |>.map g).atom (g (t x)) = (P.map f).atom (f x) :=
    P.E_congr_pos fun y hy => congrArg ind (propext (hf y hy))
  ext k
  rw [E_map,E_map,post,post,E_fiber _ g (ha.trans_eq he.symm),E_fiber _ f ha]
  refine congrArg₂ (· / ·) ?_ he
  rw [E_map]
  exact P.E_congr_pos fun y hy => by rw [hf y hy,ht y hy]

theorem post_arm (Q : Law ι) (P : ι → Law Ω) (f : ι → Ω → Γ)
    {i : ι} {x : Ω} (hi : 0 < Q.atom i) (hx : 0 < (P i).atom x) :
    ((Q.joint P).post (fun z => (z.1,f z.1 z.2)) (i,x)).map Prod.snd =
      (P i).post (f i) x := by
  have ha := hx.trans_le ((P i).atom_le_map (f i) x)
  let g (z : ι × Ω) := (z.1,f z.1 z.2)
  have he (k : Ω → ℝ) :
      (Q.joint P).E (fun z => ind (g z = g (i,x)) * k z.2) =
      Q.atom i * (P i).E (fun y => ind (f i y = f i x) * k y) := by
    rw [E_joint,← Q.indicator i (fun j => (P j).E (fun y => ind (f j y = f i x) * k y))]
    simp only [g,Prod.mk.injEq,ind_and,mul_assoc,E_scale]
  have hb : ((Q.joint P).map g).atom (g (i,x)) = Q.atom i * ((P i).map (f i)).atom (f i x) := by
    simpa only [mul_one] using! he (fun _ => 1)
  ext k
  rw [E_map,post,post,E_fiber _ g ((mul_pos hi ha).trans_eq hb.symm),E_fiber _ (f i) ha,
    he]
  rw [hb,mul_div_mul_left _ _ hi.ne']
  
theorem dependence_map [Fintype J] (P : Law Ω) (f : Ω → Γ) (X : J → Γ → A) :
    (P.map f).dependence X = P.dependence (fun j y => X j (f y)) := rfl

theorem post_dependence [Fintype J] {B : Type*} (P : Law Ω) (t : Ω → Γ)
    (f : Ω → A) (g : Γ → B) (U : J → Ω → K) (V : J → Γ → K)
    {x : Ω} (hx : 0 < P.atom x)
    (hf : ∀ y, 0 < P.atom y → (g (t y) = g (t x) ↔ f y = f x))
    (ht : ∀ j y, 0 < P.atom y → V j (t y) = U j y) :
    ((P.map t).post g (t x)).dependence V = (P.post f x).dependence U := by
  rw [dependence,dependence,post_repr P t f g (fun y j => U j y) _ hx hf
    (fun y hy => funext fun j => ht j y hy)]
  exact congrArg (tv _ ∘ tensor) (funext fun j => post_repr P t f g _ _ hx hf (ht j))

end Law

namespace Pin
variable {ι J K Ω A Γ Δ : Type*} [Fintype J] [Fintype K]

theorem tensor_bound (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K) (R : Law ι) (T : ℕ) [NeZero T]
    (t : List ι × Ω → Δ) (g : Δ → A) (Y : ι → Δ → K)
    (hf : ∀ y x, g (t y) = g (t x) ↔
      (y.1, observe G X y.1 y.2) = (x.1, observe G X x.1 x.2))
    (ht : ∀ i y, Y i (t y) = X i y.2) :
    (let M := (((pins R T).prod P).map t)
     M.E (fun z => (Law.tensor (fun _ : J => R)).E (fun s =>
       (M.post g z).dependence (fun j => Y (s j))))) ^ 2 ≤
        (Fintype.card J:ℝ)^2*log (Fintype.card K)/T := by
  refine le_trans (le_of_eq ?_) (mean_variation P G X R T (Fintype.card J))
  congr 1
  let Q := pins R T
  let F (z : List ι × Ω) := (z.1,observe G X z.1 z.2)
  have he (a : List ι) (x : Ω) (ha : 0 < Q.atom a) (hx : 0 < P.atom x) (s : J → ι) :
      (((Q.prod P).map t).post g (t (a,x))).dependence (fun j => Y (s j)) =
        (P.post (observe G X a) x).dependence (fun j => X (s j)) := by
    rw [Law.post_dependence (Q.prod P) t F g (fun j z => X (s j) z.2) _
      ((Q.prod_pos P (a,x)).mpr ⟨ha,hx⟩) (fun y _ => hf y _) (fun j y _ => ht _ _)]
    rw [← Law.post_arm Q (fun _ => P) (observe G X) ha hx]
    rfl
  rw [Law.E_map,Law.E_prod,average]
  apply Law.E_congr_pos
  intro a ha
  rw [(R.draws _).E_comm]
  apply P.E_congr_pos
  intro x hx
  rw [← Law.E_dependence]
  exact Law.E_congr _ (he a x ha hx)

end Pin
end ThreeSat.Discrete
