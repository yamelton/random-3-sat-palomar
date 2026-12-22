module
public import ThreeSat.Binary.Bayes
import all ThreeSat.Binary.Bayes
@[expose] public section


/-! Exact information cost of one conditioning operation. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

def value (p q : ℝ) := q * log q / p - log p

theorem value_info (z : Info.Point) :
    value (1-Info.x z) (1-Info.X z) = Info.info z := rfl

theorem KL_density {P Q : Law Ω} {p : ℝ} (hp : 0 < p) (q : Ω → ℝ)
    (h : ∀ y, P.atom y = Q.atom y * (q y/p)) :
    P.KL Q = Q.E (fun y => value p (q y)) := by
  have he : Q.E (fun y => q y/p) = 1 := by
    simpa only [Law.E_const,mul_one] using (Law.E_of_density h (fun _ => 1)).symm
  rw [Law.KL,Law.E_of_density h]
  let g (y : Ω) := q y * log (q y) / p - q y/p*log p
  have hh : Q.E g = Q.E (fun y => value p (q y)) := by
    simp only [g,value,Law.E_sub,Law.E_mul,Law.E_const,he,one_mul]
  refine Eq.trans ?_ hh
  apply Law.E_congr_pos
  intro y hy
  rw [h,mul_div_cancel_left₀ _ hy.ne']
  rcases eq_or_ne (q y) 0 with hz|hz
  · simp [g,hz]
  rw [log_div hz hp.ne']
  unfold g
  ring

theorem AC_children {P : Law Ω} {K : Ω → Law Γ} {Q : Law Γ}
    (h : (P.bind K).AC Q) (x : Ω) (hx : 0 < P.atom x) : (K x).AC Q :=
  fun y hy => h y ((Law.atom_bind_pos _ _ _).mpr ⟨x,hx,hy⟩)

theorem info_cost {P : Law Ω} {K : Ω → Law Γ} {Q : Law Γ} {p : ℝ} (hp : 0 < p) (q : Γ → ℝ)
    (h : ∀ y, (P.bind K).atom y = Q.atom y * (q y/p)) :
    info P K = P.E (fun x => (K x).KL Q) - Q.E (fun y => value p (q y)) := by
  rw [← KL_density hp q h,info,← Law.bind_info _ _ _ (AC_children (Law.ac_of_density h)),add_sub_cancel_left]

variable [Inhabited Ω]
theorem output_kl (s : Finset ℕ) (B : Row (Box Ω)) {x : Bits}
    (hx : 0 < (base s B).atom x) :
    (output s B x).KL (reference s B) = ∑ i ∈ s, ((B i).K (x i)).KL (B i).ref :=
  by
    unfold output reference
    apply Law.batch_KL
    intro i hi
    apply (B i).ac
    change 0 < (Law.batch s (fun j => (B j).prior)).atom x at hx
    exact Law.batch_pos hx hi

def adjusted (b : Bool) (a : Board) (B : Row (Box Ω)) :=
  info (source b a (rate B)) (output a.ports B)
def gain (b : Bool) (a : Board) (B : Row (Box Ω)) :=
  (reference a.ports B).E fun y =>
    value (Survey.charge b a (val (rate B))) (Survey.charge b a (updated B y))

theorem equiv {b : Bool} (a : Board) (B : Row (Box Ω)) :
    info (tuple b a (rate B))
      (fun c => Law.batch a.ports (fun i => (B i).K (incoming b (c i)))) =
      adjusted b a B := by
  rw [tuple,info_restrict]
  exact info_congr (fun x _ => Law.batch_congr fun i hi => by rw [emit_into hi])

theorem star_info {b : Bool} {a : Board} (ha : Good b a) (B : Row (Box Ω)) :
    adjusted b a B =
      (∑ i ∈ a.ports, (B i).price (send b ⟨a,i⟩ (rate B))) - gain b a B := by
  let z := Survey.charge b a (val (rate B))
  have hz : 0 < z := charge_pos ha _
  have he : (base a.ports B).mass (clean b a) = z := prob_clean (val_valid _) _ _
  have hd (y : Row Ω) : ((source b a (rate B)).bind (output a.ports B)).atom y =
      (reference a.ports B).atom y * (Survey.charge b a (updated B y)/z) := by
    have hh := density a.ports B (he.symm ▸ hz : 0 < (base a.ports B).mass (clean b a)) y
    rw [part,like,he,prob_clean (valid_updated B y)] at hh
    exact hh
  rw [adjusted,info_cost hz _ hd]
  refine congrArg (· - gain b a B) ?_
  let f (i : ℕ) (x : Bits) := ((B i).K (x i)).KL (B i).ref
  refine Eq.trans (b := (source b a (rate B)).E (fun x => ∑ i ∈ a.ports, f i x))
    (Law.E_congr_pos _ fun _ hx => output_kl _ _ (source_pos ha _ hx).1) ?_
  rw [Law.E_sum]
  refine sum_congr rfl fun i hi => ?_
  let v : Focus := ⟨a,i⟩
  let g (s : State) := ((B i).K (incoming b s)).KL (B i).ref
  have hh := congrArg (fun P => Law.E P g) (tuple_at (v := v) (b := b) ⟨hi,ha⟩ (rate B))
  refine Eq.trans ?_ (hh.trans ?_)
  · exact Law.E_congr _ fun x => by
      change f i x = g (emit b a x i)
      unfold g; rw [emit_into hi]
  · rw [← (B i).charge b (send b v (rate B)),edge_flip]
    rfl

end ThreeSat.Binary
