module
public import ThreeSat.Encode.Ambiguity
import all ThreeSat.Encode.Ambiguity
public import ThreeSat.Encode.Formula
import all ThreeSat.Encode.Formula
@[expose] public section


/-! A finite length entropy comparison against the iid literal model. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

open OAI.DilutedSpinGlass

variable {A B K : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {n m : ℕ} [NeZero n] {D : Plan A B K} {P : Law (Page A B n m)}
    {w e t : ℕ} {tax u v : ℝ}

def bill (A B : Type) [Fintype A] [Fintype B] (n m w e t : ℕ) (u v : ℝ) :=
  (n * blank u + t * written u Unit) +
    ((n * blank v + e * written v A) +
      (m * 3 * blank v + ((m*3-w : ℕ):ℝ) * written v B))

namespace Bound
variable (h : Bound P D w e t tax)
include h

omit [NeZero n] in
theorem side_cost (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    P.entropy (fun x => x.extras D) ≤ bill A B n m w e t u v := by
  have ha := sparse hu P (fun x => x.flags D) t h.flags
  have hb := sparse hv P (fun x => x.extraL D) e (fun x hx =>
    (x.extraL_le D).trans (h.spare x hx))
  have hc := sparse hv P Page.extraR (m*3-w) (fun x hx => by
    rw [x.extraR_pos,(h.good _ hx).freeL_card,h.links x hx,card_univ]
    simp [Place])
  simp only [Place,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at ha hb hc
  exact (pair_le _ _ _).trans (add_le_add ha ((pair_le _ _ _).trans (add_le_add hb hc)))

theorem comparison (hd : D.Readable)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    KL ((paper P D).map toFormula).asFinite FiniteLaw.uniform ≤
      w*log (n*2:ℝ) - P.H + tax + bill A B n m w e t u v := by
  have ha := h.ambiguity hd
  rw [h.writeOut_H] at ha
  have hh : (writeOut P D).entropy (visible D) ≤
      (paper P D).H + bill A B n m w e t u v := by
    have hc := pair_le (writeOut P D) Prod.snd (fun z => z.1.extras D)
    have he : (writeOut P D).map (fun z => z.1.extras D) = P.map (fun x => x.extras D) := by
      exact Law.ext fun g => by simp [writeOut]
    rw [Law.entropy,Law.entropy,Law.entropy,he] at hc
    exact hc.trans (add_le_add le_rfl (h.side_cost hu hv))
  rw [KL_text]
  linarith only [ha,hh]

end Bound

end ThreeSat.Encode
