module
public import ThreeSat.Batch.Endpoint
import all ThreeSat.Batch.Endpoint
@[expose] public section


/-! A quantitative lower bound from the same Gram residual that is
used for the sign of the information functional. -/

open Finset
noncomputable section

namespace ThreeSat.Linear

theorem strict_approx {n : ℕ} {e s m : ℝ} {H F : Mat}
    (h : ∀ i < n, ∀ j < n, |H i j - gramForm n F i j - eye s i j| ≤ e)
    (hs : n*e + m ≤ s) (y : Vec) : m*len n y ≤ quad n H y := by
  have hh := abs_le.mp (quad_big n e _ h y)
  rw [quad_sub n (fun i j => H i j-gramForm n F i j) (eye s),
    quad_sub,quad_eye] at hh
  have hw : 0 ≤ len n y := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hh.1,quad_gram n F y,mul_le_mul_of_nonneg_right hs hw]

theorem strict_verified {n : ℕ} {s e : ℤ} {h : Grid} {H : Mat} {r m : ℝ}
    (hc : check n h s e = true)
    (hh : ∀ i < n, ∀ j < n, |H i j-decode h i j| ≤ r)
    (hs : n*(r+e/(norm:ℝ)) + m ≤ s/(norm:ℝ)) (y : Vec) :
    m*len n y ≤ quad n H y := by
  apply strict_approx (F:=factor (proposal n h s)) _ hs
  intro i hi j hj
  have hw := gram_check (a:=proposal n h s) (h:=h) (s:=s) (e:=e) hc hi hj
  rw [show H i j - _ - _ = (H i j-decode h i j) +
    (decode h i j - gramForm n (factor (proposal n h s)) i j - eye (s/(norm:ℝ)) i j) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hh _ hi _ hj) hw)

end ThreeSat.Linear

namespace ThreeSat.Batch

open ThreeSat.Mesh ThreeSat.Spectrum ThreeSat.Enclosure
open ThreeSat.Curvature (design)

theorem strict_result {A : Densities} (ha : Canonical A) (hw : Safe)
    {L : Support} {a : Array ℤ} (h : check L a (run L false false) (run L false true)
      (run L true false) (run L true true) = true)
    (hr : ∀ i < L.size, Ready (Phase.lookup L i))
    (hu : ∀ i < L.size, |readU (Phase.lookup a i)| ≤ 9)
    (hn : L.size = 336) (y : Linear.Vec) :
    (1/1000)*Linear.len L.size y ≤ Linear.quad L.size (form A L a) y := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hc⟩ := h
  refine Linear.strict_verified (r:=3/10^6) hc ?_ ?_ y
  · intro i hi j hj
    refine entry_error _ _ _ _ _ _ (hu _ hi) (hu _ hj) ?_
    exact signs (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₁)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₂)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₃)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₄)
  rw [hn]
  norm_num [slack,tol,Linear.norm]

theorem strict_certificate {A : Densities} (ha : Canonical A) (hw : Safe)
    (y : Split.Vector) :
    (design.cap+1/100000)*Split.dot design.S (design.amps y) (design.amps y) +
      (1/1000)*(∑ p ∈ design.S, y p^2) ≤ (∑ p ∈ design.S, y p^2) + measured A y := by
  have h := strict_result (L:=positions) (a:=sizes) ha hw certified
    (fun i hi => (ready i hi).1) (fun i hi => (ready i hi).2)
    (by rw [positions,List.size_toArray,Curvature.length_ok]) (input y)
  have he : Linear.len positions.size (input y) = ∑ p ∈ design.S, y p^2 := by
    rw [expand]; rfl
  rw [he,quad_sum,base_matrix] at h
  linarith only [h]

end ThreeSat.Batch
