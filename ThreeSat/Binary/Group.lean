module
public import ThreeSat.Binary.Bayes
import all ThreeSat.Binary.Bayes
@[expose] public section


/-! A clause combines the two input experiments by conjunction.
Both its prior and its posterior are products, including at a zero prior. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

variable [Inhabited Ω]
def result (s : Finset ℕ) (b : Bool) (x : Bits) : Prop :=
  if b then full s x else ¬ full s x

def group (s : Finset ℕ) (B : Row (Box Ω)) : Box (Row Ω) where
  x := product s (rate B)
  K b := selected s B (result s b)

variable {s : Finset ℕ} (hs : s.Nonempty) (B : Row (Box Ω))

include hs in
theorem group_val :
    (group s B).x.val = ∏ i ∈ s, val (rate B) i := by
  simp [group,product,hs]

include hs in
theorem group_test (b : Bool) :
    (base s B).mass (result s b) = (group s B).prior.atom b := by
  rw [Box.prior,coin_atom (rate_valid _),group_val hs]
  cases b
  · simp only [result,Law.mass,Bool.false_eq_true,if_false,ind_not,Law.E_sub,Law.E_const]
    exact congrArg ((1:ℝ) - ·) (prob_full (val_valid (rate B)) _)
  · exact prob_full (val_valid (rate B)) _

include hs in
theorem group_ref : (group s B).ref = reference s B := by
  apply Law.atom_ext
  intro y
  rw [Box.ref_atom]
  have ht := select_atom s B (result s true) y
  have hf := select_atom s B (result s false) y
  rw [group_test hs,Box.prior,coin_atom (rate_valid _),if_pos rfl] at ht
  rw [group_test hs,Box.prior,coin_atom (rate_valid _),if_neg (by decide)] at hf
  change _ * (selected s B (result s true)).atom y +
      _ * (selected s B (result s false)).atom y = _
  rw [ht,hf,← mul_add]
  have he : like s B (result s true) y + like s B (result s false) y = 1 := by
    simp [like,Law.mass,result,ind_not]
  rw [he,mul_one]

include hs in
theorem group_post {z : Row Ω} (hz : 0 < (reference s B).atom z) :
    (group s B).post z = ∏ i ∈ s, updated B z i := by
  have he := select_atom s B (result s true) z
  rw [group_test hs,Box.prior,coin_atom (rate_valid _),if_pos rfl] at he
  change _ = _ * (bits s (updated B z)).mass (full s) at he
  rw [prob_full (valid_updated B z)] at he
  apply mul_left_cancel₀ hz.ne'
  rw [← group_ref hs B,Box.bayes,group_ref hs B]
  exact he

def multiply (s : Finset ℕ) (u : Row Info.Point) : Info.Point :=
  (product s (fun i => (u i).1),⟨∏ i ∈ s, Info.X (u i),ok_prod fun i _ => Info.Xr (u i)⟩)

include hs in
theorem group_law :
    (group s B).law = (Law.batch s fun i => (B i).law).map (multiply s) := by
  rw [Box.law,group_ref hs,← distribution s B,Law.map_map]
  apply Law.map_congr
  intro z hz
  apply Prod.ext
  · apply Subtype.ext
    dsimp only [Function.comp_apply,Box.reading,multiply]
    rw [group_val hs]
    simp only [product,dif_pos hs]
    refine prod_congr rfl fun i hi => ?_
    dsimp only [Survey.val]; rw [Law.trim_val _ hi]; rfl
  · apply Subtype.ext
    dsimp only [Function.comp_apply,Box.reading,multiply]
    rw [group_post hs B hz]
    exact prod_congr rfl fun i hi => by rw [Law.trim_val _ hi]; rfl

end ThreeSat.Binary
