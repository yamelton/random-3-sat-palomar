module
public import TrackTint.Shade
import all TrackTint.Shade
public import TrackTint.Tolls
import all TrackTint.Tolls
public import SatPole
import all SatPole
@[expose] public section


/-!
Exact formulas for the trial levels and the endpoints used by every
window. The formulas include the default values returned off the grid.
-/
noncomputable section
namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability

def ball (a : ℕ) :=
  (B.rat (Z.mk a 1000000000000) 1000000000000).grow (3*d/1000000000000)

theorem ball_eq (a : ℕ) :
    (ball a).val = (Box.rat ((a:ℤ)-Tint.cent) Tint.cent).grow (3*D/Tint.cent) := by
  simp only [ball,B.val_grow,B.val_rat,Z.val,Int.natCast_ediv,Int.natCast_mul,cast_d,
    Nat.cast_ofNat,Tint.cent]
  rfl

theorem entry_eq {j k : ℕ} (hj : j < 81) (hk : k < 729) :
    (ball (digit j k)).val = Tint.entry Tint.shade j k := by
  rw [ball_eq,Tint.entry,raw_eq hj hk]

def point (j k : ℕ) := rate.mul (((ball (digit j k)).grow (budget t14 j k)).sub B.one)

def level (j k : ℕ) := if j < 81 ∧ k < 729 then point j k else B.zero

theorem arr_lookup {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    Radar.get (Radar.arr n f) i = f i := by
  rw [Radar.get,Radar.arr,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using hi),Array.getElem_ofFn]
  rfl

theorem arr_out {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : n ≤ i) :
    Radar.get (Radar.arr n f) i = default := by
  rw [Radar.get,Radar.arr,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_none (by simpa using hi)]
  rfl

theorem point_eq {j k : ℕ} (hj : j < 81) (hk : k < 729) :
    (point j k).val = Phase.cell (Tint.levels Tint.shade) j k := by
  simp only [point,B.val_mul,rate_eq,B.val_sub,B.val_grow,B.val_one,entry_eq hj hk,
    budget_eq cert14 j hk,Phase.budget,Phase.cell,Tint.levels,
    show @Phase.lookup = @Radar.get from rfl,Tint.J,Tint.K,
    arr_lookup _ hj,arr_lookup _ hk,Radar.D0]

theorem level_eq (j k : ℕ) :
    (level j k).val = Phase.cell (Tint.levels Tint.shade) j k := by
  by_cases hj : j < 81
  · by_cases hk : k < 729
    · rw [level,if_pos ⟨hj,hk⟩,point_eq hj hk]
    · simp only [level,if_neg (show ¬(j < 81 ∧ k < 729) by omega),Phase.cell,Tint.levels,
        show @Phase.lookup = @Radar.get from rfl,Tint.J,Tint.K,arr_lookup _ hj,
        arr_out _ (Nat.le_of_not_gt hk)]
      rfl
  · simp only [level,if_neg (show ¬(j < 81 ∧ k < 729) by omega),Phase.cell,Tint.levels,
      show @Phase.lookup = @Radar.get from rfl,Tint.J,Tint.K,arr_out _ (Nat.le_of_not_gt hj)]
    change _ = Radar.get (#[] : Array Box) k
    simp [Radar.get,Array.getD_eq_getD_getElem?]
    rfl

theorem level_mid_nonpos (j k : ℕ) : (level j k).val.mid ≤ 0 := by
  unfold level
  split
  · next h =>
      have hd : 0 < D := by decide +kernel
      have hc : 0 < Tint.cent := by decide +kernel
      have hp : (ball (digit j k)).val.mid ≤ D := by
        rw [ball_eq]
        change (((digit j k:ℕ):ℤ)-Tint.cent)*D/Tint.cent ≤ D
        apply Int.ediv_le_of_le_mul hc
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_right (by
          have hm := digit_bound h.1 h.2
          change (digit j k:ℤ)-1000000000000 ≤ 1000000000000
          omega) hd.le
      simp only [point,B.val_mul,B.val_sub,B.val_one,B.val_grow,rate_eq]
      change Phase.rateBox.mid * ((ball (digit j k)).val.mid + -D) / D ≤ 0
      apply Int.ediv_nonpos_of_nonpos_of_neg _ hd
      exact mul_nonpos_of_nonneg_of_nonpos (by decide +kernel) (by omega)
  · exact le_rfl

def R := 70368744177664
def hiR (v : B) :=
  (((v.c.add (.pos v.e)).smul R).byNat d).add (.pos 1)
def loR (v : B) :=
  ((v.c.add ⟨0,v.e⟩).smul R).byNat d

theorem hiR_eq (v : B) : (hiR v).val = v.val.hi * Tint.R / D + 1 := by
  simp only [hiR,Z.val_add,Z.val_pos,Z.val_byNat,Z.val_smul,cast_d,Int.natCast_one]
  rfl

theorem loR_eq (v : B) : (loR v).val = v.val.lo * Tint.R / D := by
  simp only [loR,Z.val_byNat,Z.val_smul,Z.val_add,cast_d]
  have e : (Z.mk 0 v.e).val = -(v.e:ℤ) := by simp [Z.val]
  rw [e]
  rfl

def negPart (x : Z) := x.n-x.p

theorem negPart_eq (x : Z) : -(negPart x:ℤ) = min 0 x.val := by
  unfold negPart Z.val
  omega

def ceiling (j : ℕ) := negPart (hiR (level j 0))
def top (j k : ℕ) := max (ceiling j) (negPart (hiR (level j k)))
def bot (j k : ℕ) := min (26*R) (negPart (loR (level j k)))

theorem ceiling_eq (j : ℕ) :
    -(ceiling j:ℤ) = Tint.ceiling (Tint.levels Tint.shade) j := by
  rw [ceiling,negPart_eq,hiR_eq,level_eq,Tint.ceiling]

private theorem neg_max (a b : ℤ) : -max a b = min (-a) (-b) := by omega
private theorem neg_min (a b : ℤ) : -min a b = max (-a) (-b) := by omega

theorem top_eq (j k : ℕ) :
    -(top j k:ℤ) = Tint.top (Tint.levels Tint.shade) j k := by
  rw [top,Nat.cast_max,neg_max,ceiling_eq,negPart_eq,hiR_eq,level_eq,Tint.top,Tint.ceiling]
  omega

theorem bot_eq (j k : ℕ) :
    -(bot j k:ℤ) = Tint.bot (Tint.levels Tint.shade) j k := by
  have hm : (loR (level j k)).val ≤ 0 := by
    rw [loR_eq]
    apply Int.ediv_nonpos_of_nonpos_of_neg _ (by decide +kernel)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by decide +kernel)
    have h := level_mid_nonpos j k
    unfold Box.lo
    exact (sub_le_self _ (Int.natCast_nonneg (level j k).e)).trans h
  rw [bot,Nat.cast_min,neg_min,negPart_eq,min_eq_right hm,loR_eq,level_eq,
    Int.natCast_mul,Nat.cast_ofNat,← neg_mul,Tint.bot]
  rfl

#print axioms level_eq
#print axioms ceiling_eq
#print axioms top_eq
#print axioms bot_eq

end TrackTint
