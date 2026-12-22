module
public import TrackReference.WindowCodec
import all TrackReference.WindowCodec
public import TrackReference.Pivot
import all TrackReference.Pivot
@[expose] public section


/-!
For each loss parameter there are only 25 nontrivial columns of
side bounds. Encode the successive running minima once, in descending
order of the prefix length. The resulting 72 digits reproduce every
branch of Limit.side, including a zero-length prefix.
-/

namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower
open ThreeSat.Window.Seed (rawB rawR rawL)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def meet (a b : ℕ) := Nat.sub a (Nat.sub a b)
theorem meet_eq (a b : ℕ) : meet a b = min a b := by
  change a - (a-b) = min a b
  omega

def fetch (a : Array ℕ) := Dense.digit 40 (Dense.word 40 a.toList)

theorem fetch_eq (a : Array ℕ) (i : ℕ) (hi : i < a.size)
    (ha : a.toList.all (Dense.fits 40) = true) :
    fetch a i = a[i]?.getD 0 := by
  simp [fetch,Dense.unpack ha _ (by simpa using hi : i < a.toList.length),hi]

theorem fetchB (i : ℕ) (hi : i < 97) :
    fetch rawB i = ThreeSat.Window.Seed.constants.B i :=
  fetch_eq _ _ hi (by decide +kernel)

theorem fetchR (i : ℕ) (hi : i < 71) :
    fetch rawR i = ThreeSat.Window.Seed.constants.R i :=
  fetch_eq _ _ (hi.trans_le (show 71 ≤ rawR.size from by decide)) (by decide +kernel)

theorem fetchL (i : ℕ) (hi : i ≤ 24) :
    fetch rawL i = ThreeSat.Window.Seed.constants.L i :=
  fetch_eq _ _ (show i < 25 from by omega) (by decide +kernel)

def natBend (r k l : ℕ) :=
  let b := fetch rawB (Nat.add (Nat.add k 2) l)
  let a := Nat.mul (Nat.mul b b) (10^8)
  let c := Nat.mul (Nat.mul (fetch rawR k) (fetch rawL l)) r
  Nat.succ (Nat.div (Nat.mul (Nat.add a c) d) (10^26))

theorem bend_eq {h : ℤ} {r : ℕ} (hr : (r : ℤ) = Limit.loss h) (k l : ℕ)
    (hk : k < 71) (hl : l ≤ 24) :
    (natBend r k l : ℤ) = Limit.bend ThreeSat.Window.Seed.constants h k l := by
  change (((((fetch rawB (k+2+l) * fetch rawB (k+2+l) * 10^8 +
      fetch rawR k * fetch rawL l * r) * d) / (10^26) + 1 : ℕ) : ℤ)) = _
  rw [fetchB _ (by omega),fetchR k hk,fetchL l hl]
  simp only [Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,Int.natCast_pow,
    Nat.cast_ofNat,cast_d,hr,Limit.bend,Limit.span,pow_two]
  rfl

def natBest (r l : ℕ) : ℕ → ℕ :=
  Nat.rec d fun k a => meet a (natBend r k l)

theorem best_succ (r l k : ℕ) :
    natBest r l (k+1) = meet (natBest r l k) (natBend r k l) := rfl

theorem best_bound (r l k : ℕ) : natBest r l k < 2^264 := by
  induction k with
  | zero => change d < 2^264; decide
  | succ k ih => rw [best_succ,meet_eq]; exact lt_of_le_of_lt (min_le_left ..) ih

theorem best_eq {h : ℤ} {r : ℕ} (hr : (r : ℤ) = Limit.loss h)
    (l : ℕ) (hl : l ≤ 24) (k : ℕ) (hk : k ≤ 71) :
    (natBest r l k : ℤ) = Limit.best ThreeSat.Window.Seed.constants h l k := by
  induction k with
  | zero => exact cast_d
  | succ k ih =>
    rw [best_succ,meet_eq,Nat.cast_min,ih (by omega),bend_eq hr k l (by omega) hl,
      Limit.best]

def tier (r l : ℕ) : ℕ → ℕ :=
  Nat.rec d fun k z =>
    Dense.push 264 (meet (Dense.digit 264 z 0) (natBend r k l)) z

theorem tier_get (r l k i : ℕ) (hi : i ≤ k) :
    Dense.digit 264 (tier r l k) (k-i) = natBest r l i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    change Dense.digit 264 d 0 = d
    decide
  | succ k ih =>
    have top := ih k (by omega)
    rw [Nat.sub_self] at top
    have step : tier r l (k+1) = Dense.push 264 (natBest r l (k+1)) (tier r l k) := by
      rw [best_succ,← top]
      rfl
    rw [step]
    by_cases h : i = k+1
    · subst i
      rw [Nat.sub_self,Dense.first (best_bound ..)]
    rw [show k+1-i = k-i+1 by omega,Dense.rest (best_bound ..),ih _ (by omega)]

def tiers (r : ℕ) := (List.range 25).map (fun l => tier r l 71)

def side (T : List ℕ) (a l : ℕ) :=
  bif Nat.ble l 24 then
    Dense.digit 264 (kth T l) (Nat.sub 71 (meet (Nat.sub a 1) 71))
  else d

theorem side_eq {h : ℤ} {r : ℕ} (hr : (r : ℤ) = Limit.loss h)
    (a l : ℕ) :
    (side (tiers r) a l : ℤ) = Limit.side ThreeSat.Window.Seed.constants h a l := by
  unfold side Limit.side
  by_cases hl : l ≤ 24
  · have hl' : l < (List.range 25).length := by rw [List.length_range];omega
    rw [Nat.ble_eq_true_of_le hl,cond_true,if_pos hl,meet_eq]
    have ht : kth (tiers r) l = tier r l 71 := by
      rw [kth,tiers,List.getElem?_map,List.getElem?_eq_getElem hl',List.getElem_range,
        Option.map_some,Option.getD_some]
    rw [ht]
    change (Dense.digit 264 (tier r l 71) (71-min (a-1) 71) : ℤ) = _
    rw [tier_get _ _ _ _ (min_le_right ..),best_eq hr _ hl _ (min_le_right ..)]
  · have hf : Nat.ble l 24 = false := by simp [← Bool.not_eq_true,hl]
    rw [hf,cond_false,if_neg hl]
    exact cast_d

def bound (T : List ℕ) (a l x y : ℕ) :=
  let z := meet (side T a l) (meet x y)
  hi (Nat.succ (Nat.div (Nat.mul z (2^92)) d))

theorem bound_eq {h : ℤ} {r : ℕ} (hr : (r : ℤ) = Limit.loss h)
    (a l x y : ℕ) : (bound (tiers r) a l x y : ℤ) =
      Limit.upper ThreeSat.Window.Seed.constants h a l x y := by
  change (hi ((meet (side (tiers r) a l) (meet x y) * 2^92)/d+1) : ℤ) = _
  rw [highRoot_eq,meet_eq,meet_eq,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,
    Nat.cast_min,Nat.cast_min,side_eq hr,cast_d]
  rfl

def R : ℕ := 2^46
def top (x v : ℕ) :=
  let y := Nat.add x v
  Nat.mul (Nat.mul 3 (Nat.mul y y)) R

def diagonal (x v : ℕ) :=
  hi (Nat.succ (Nat.div (top x v) (Nat.mul 4 (Nat.add x (Nat.mul 2 v)))))

theorem diagonal_value (x v : ℕ) :
    (diagonal x v : ℤ) = Limit.diag x v := by
  change (hi (3*((x+v)*(x+v))*R/(4*(x+2*v))+1) : ℤ) = _
  rw [highRoot_eq]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_ediv,Nat.cast_ofNat,
    Limit.diag,pow_two]
  rfl

def proper (x v z : ℕ) :=
  Nat.ble 1 z && Nat.ble (Nat.mul 100 z) (Nat.mul 68 R) &&
    Nat.ble (top x v) (Nat.mul (Nat.mul 4 (Nat.mul z z)) (Nat.add x (Nat.mul 2 v)))

theorem proper_ok (x v z : ℕ) (h : proper x v z = true) :
    Limit.proper ⟨x,v,z⟩ = true := by
  simp only [proper,Bool.and_eq_true,Nat.ble_eq] at h
  change (1 ≤ z ∧ 100*z ≤ 68*R) ∧ 3*((x+v)*(x+v))*R ≤ 4*(z*z)*(x+2*v) at h
  apply decide_eq_true
  change (0:ℤ) ≤ x ∧ 0 < (z:ℤ) ∧ 100*(z:ℤ) ≤ 68*(R:ℤ) ∧
    3*((x:ℤ)+v)^2*(R:ℤ) ≤ 4*(z:ℤ)^2*((x:ℤ)+2*v)
  refine ⟨Int.natCast_nonneg _,by omega,?_,?_⟩
  · exact_mod_cast h.1.2
  · simp only [pow_two]
    exact_mod_cast h.2

end TrackReference.Windows
