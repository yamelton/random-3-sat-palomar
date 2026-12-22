module
public import ThreeSat.Stability.Model
import all ThreeSat.Stability.Model
@[expose] public section


/-! A rational bound for the expectation of the dual polynomials.
The only data are five two-sided moments, upper bounds through order 52,
and the first two moments of the independent fields. -/

namespace ThreeSat.Stability

open Set

/-- Each row contains an order and bounds in billionths. Repeated orders
provide upper bounds on intervening moments by monotonicity. -/
def panel : Array (ℕ × ℕ × ℕ) := #[
  (0, 1000000000, 1000000000),
  (1, 429054628, 429395728),
  (2, 266963950, 267660523),
  (3, 191471189, 192289436),
  (4, 147991373, 148838932),
  (5, 119808713, 120647982),
  (6, 100110244, 100926025),
  (7, 85600906, 86387245),
  (8, 74493041, 75247579),
  (9, 65732402, 66455848),
  (10, 58658603, 59351484),
  (11, 52835504, 53500347),
  (12, 47965462, 48603693),
  (13, 43837388, 44450448),
  (14, 40297613, 40887211),
  (15, 37231898, 37799635),
  (16, 34553394, 35100986),
  (17, 32195210, 32724020),
  (18, 30104731, 30616114),
  (19, 28240277, 28735261),
  (20, 26568278, 27047669),
  (21, 25061341, 25525932),
  (22, 23696916, 24147574),
  (23, 22456198, 22894086),
  (24, 21323848, 21749628),
  (24, 21323848, 21749628),
  (26, 19333816, 19737255),
  (26, 19333816, 19737255),
  (28, 17643686, 18027425),
  (28, 17643686, 18027425),
  (30, 16192955, 16558562),
  (30, 16192955, 16558562),
  (32, 14935889, 15284775),
  (32, 14935889, 15284775),
  (34, 13837235, 14171263),
  (34, 13837235, 14171263),
  (36, 12870049, 13190531),
  (36, 12870049, 13190531),
  (38, 12013012, 12320981),
  (38, 12013012, 12320981),
  (40, 11249038, 11545443),
  (40, 11249038, 11545443),
  (42, 10564301, 10850076),
  (42, 10564301, 10850076),
  (44, 9947601, 10223518),
  (44, 9947601, 10223518),
  (46, 9389734, 9656398),
  (46, 9389734, 9656398),
  (48, 8882916, 9141081),
  (48, 8882916, 9141081),
  (48, 8882916, 9141081),
  (48, 8882916, 9141081),
  (52, 7997714, 8240999)]

def lo (j : ℕ) : ℚ := if j ≤ 5 then (panel[j]!.2.1:ℚ)/10^9 else 0
def hi (j : ℕ) : ℚ := (panel[j]!.2.2:ℚ)/10^9

def fl : ℚ := 3072/10000
def fu : ℚ := 3079/10000
def sl : ℚ := 1489/10000
def su : ℚ := 15/100

def MomentBounds (b : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 52 → b j ∈ Icc (lo j:ℝ) (hi j:ℝ)

def FieldBounds (x y : ℝ) : Prop :=
  x ∈ Icc (fl:ℝ) (fu:ℝ) ∧ y ∈ Icc (sl:ℝ) (su:ℝ)

def upper (k : ℤ) (l h : ℚ) : ℚ := if 0 ≤ k then k*h else k*l

def Row.cost (r : Row) : ℚ :=
  (r.c + upper r.v1 (lo 1) (hi 1) + upper r.v2 (lo 2) (hi 2) +
    upper r.v3 (lo 3) (hi 3) + upper r.v4 (lo 4) (hi 4) + upper r.v5 (lo 5) (hi 5) +
    upper r.m10 fl fu + upper r.m11 (fl*fl) (fu*fu) + upper r.m20 sl su +
    upper r.m21 (sl*fl) (su*fu) + upper r.m22 (sl*sl) (su*su)) / denom

noncomputable def Row.mean (r : Row) (b : ℕ → ℝ) (x y : ℝ) :=
  r.c + r.v1*b 1 + r.v2*b 2 + r.v3*b 3 + r.v4*b 4 + r.v5*b 5 +
    r.m10*x + r.m11*(x*x) + r.m20*y + r.m21*(y*x) + r.m22*(y*y)

theorem denom_pos : (0:ℝ) < denom := by norm_num [denom]

theorem upper_spec (k : ℤ) {l h : ℚ} {v : ℝ} (hv : v ∈ Icc (l:ℝ) (h:ℝ)) :
    k*v ≤ (upper k l h:ℝ) := by
  unfold upper
  split
  next hk =>
    rw [Rat.cast_mul,Rat.cast_intCast]
    exact mul_le_mul_of_nonneg_left hv.2 (by exact_mod_cast hk)
  next hk =>
    rw [Rat.cast_mul,Rat.cast_intCast]
    exact mul_le_mul_of_nonpos_left hv.1 (by exact_mod_cast (le_of_not_ge hk))

theorem prod_spec {l h l' h' : ℚ} {u v : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hu : u ∈ Icc (l:ℝ) (h:ℝ)) (hv : v ∈ Icc (l':ℝ) (h':ℝ)) :
    u*v ∈ Icc (↑(l*l'):ℝ) (↑(h*h'):ℝ) := by
  rw [Rat.cast_mul,Rat.cast_mul]
  have hu₀ : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hv₀ : (0:ℝ) ≤ l' := by exact_mod_cast hl'
  exact ⟨mul_le_mul hu.1 hv.1 hv₀ (hu₀.trans hu.1),
    mul_le_mul hu.2 hv.2 (hv₀.trans hv.1) (hu₀.trans (hu.1.trans hu.2))⟩

theorem Row.price_bound (r : Row) {b : ℕ → ℝ} {x y : ℝ}
    (hb : MomentBounds b) (h : FieldBounds x y) :
    r.mean b x y / denom ≤ (r.cost:ℝ) := by
  have hx : 0 ≤ fl := by norm_num [fl]
  have hy : 0 ≤ sl := by norm_num [sl]
  unfold Row.mean Row.cost
  simp only [Rat.cast_div,Rat.cast_add,Rat.cast_intCast]
  apply div_le_div_of_nonneg_right _ denom_pos.le
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    le_rfl (upper_spec _ (hb 1 (by decide) (by decide))))
    (upper_spec _ (hb 2 (by decide) (by decide))))
    (upper_spec _ (hb 3 (by decide) (by decide))))
    (upper_spec _ (hb 4 (by decide) (by decide))))
    (upper_spec _ (hb 5 (by decide) (by decide))))
    (upper_spec _ h.1)) (upper_spec _ (prod_spec hx hx h.1 h.1)))
    (upper_spec _ h.2)) (upper_spec _ (prod_spec hy hx h.2 h.1)))
    (upper_spec _ (prod_spec hy hy h.2 h.2))

end ThreeSat.Stability
