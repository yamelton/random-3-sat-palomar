module
public import ThreeSat.Reference.Gap
import all ThreeSat.Reference.Gap
@[expose] public section


/-!
Pack the moments of a signed rule into natural digits. The zeroth
through (n-1)st digits are biased by J per term. The unbounded leading
coefficient is the sum of absolute weights at step n. Point updates
preserve the bound J, so adding the per-point codes causes no carries.
Every signed division is the same Euclidean floor as in the submission.
-/

namespace TrackReference.Cell
open ThreeSat ThreeSat.Quadrature
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def J : ℕ := 2^336
def B : ℕ := 2^368
def limit : ℕ := 2^30

def Fits (D : ℤ) (p : Point) : Prop :=
  D ≤ 2*p.1 ∧ p.1 ≤ D ∧ |p.2| ≤ (J:ℤ)

def Small (D : ℤ) (L : Rule) : Prop :=
  ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ D ∧ |p.2| ≤ (J:ℤ)

def shift (w : ℤ) : ℕ := (w+(J:ℤ)).toNat

def magnitude (s : ℕ) := Nat.add (Nat.sub s J) (Nat.sub J s)

def turn (b p q s : ℕ) :=
  Nat.div (Nat.sub (Nat.add (Nat.mul p s) q) (Nat.mul b s)) b

def digits (b p q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec magnitude (fun _ ih s => Nat.add s (Nat.mul B (ih (turn b p q s))))

def column (D : ℤ) (n : ℕ) (p : Point) :=
  digits (3*D).toNat (4*p.1).toNat (Nat.mul J (6*D-4*p.1).toNat) n (shift p.2)

def packed (D : ℤ) (n : ℕ) : Rule → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ a => Nat.add (column D n p) a)

def localRead : ℕ → ℕ → ℕ → ℤ
  | 0, _, x => 2*x
  | n+1, k, x =>
    |(↑(x%B):ℤ) - (J:ℤ)*k| + 2*k + localRead n k (x/B)

variable {D : ℤ} {p : Point} {L : Rule}

theorem shift_cast {w : ℤ} (h : |w| ≤ (J:ℤ)) : (shift w:ℤ) = w+(J:ℤ) := by
  rw [shift,Int.toNat_of_nonneg]
  have := (abs_le.mp h).1
  omega

theorem magnitude_eq {w : ℤ} (h : |w| ≤ (J:ℤ)) : (magnitude (shift w) : ℤ) = |w| := by
  have := shift_cast h
  change (((shift w-J + (J-shift w)):ℕ):ℤ) = |w|
  rw [abs_eq_max_neg]
  omega

theorem bounded_numerator (hd : 0 < D) (hp : Fits D p) :
    |p.2*(4*p.1-3*D)| ≤ (J:ℤ)*(3*D) := by
  rcases hp with ⟨hl,hh,hw⟩
  rw [abs_mul]
  exact mul_le_mul hw (abs_le.mpr ⟨by omega,by omega⟩) (abs_nonneg _) (by positivity)

theorem fits_center (hd : 0 < D) (hp : Fits D p) : Fits D (center D p) := by
  obtain ⟨hl,hh⟩ := abs_le.mp (bounded_numerator hd hp)
  refine ⟨hp.1,hp.2.1,abs_le.mpr ⟨?_,?_⟩⟩
  · apply (Int.le_ediv_iff_mul_le (by omega : 0 < 3*D)).mpr
    rwa [neg_mul]
  · exact Int.ediv_le_of_le_mul (by omega : 0 < 3*D) hh

theorem turn_eq (hd : 0 < D) (hp : Fits D p) :
    turn (3*D).toNat (4*p.1).toNat (Nat.mul J (6*D-4*p.1).toNat) (shift p.2)
      = shift (center D p).2 := by
  have hnum := (abs_le.mp (bounded_numerator hd hp)).1
  have h0 := hp.1
  have h1 := hp.2.1
  let b := (3*D).toNat
  let r := (4*p.1).toNat
  let q := J * (6*D-4*p.1).toNat
  let s := shift p.2
  have hb : (b:ℤ) = 3*D := Int.toNat_of_nonneg (by omega)
  have he : ((r*s+q : ℕ):ℤ) - ((b*s : ℕ):ℤ) =
      p.2*(4*p.1-3*D) + (J:ℤ)*(3*D) := by
    unfold r q s
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,hb,
        shift_cast hp.2.2,Int.toNat_of_nonneg (by omega : 0 ≤ 4*p.1),
        Int.toNat_of_nonneg (by omega : 0 ≤ 6*D-4*p.1)]
    ring
  have hlo : b*s ≤ r*s+q := by omega
  change (r*s+q-b*s)/b = shift (center D p).2
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv,Int.natCast_sub hlo,he,hb,Int.add_mul_ediv_right _ _ (by omega),
    shift_cast (fits_center hd hp).2.2]
  rfl

theorem column_succ (hd : 0 < D) (hp : Fits D p) (n : ℕ) :
    column D (n+1) p = shift p.2 + B*column D n (center D p) := by
  change shift p.2 + B*digits _ _ _ n (turn (3*D).toNat (4*p.1).toNat
    (Nat.mul J (6*D-4*p.1).toNat) (shift p.2)) = _
  rw [turn_eq hd hp]
  rfl

theorem packed_zero (h : ∀ p ∈ L, Fits D p) : (packed D 0 L:ℤ) = variation L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change ((magnitude (shift p.2) + packed D 0 L:ℕ):ℤ) = variation (p::L)
    rw [Int.natCast_add,magnitude_eq hp.2.2,ht]
    simp [variation]

theorem packed_succ (hd : 0 < D) (h : ∀ p ∈ L, Fits D p) (n : ℕ) :
    (packed D (n+1) L:ℤ) =
      mass L + (J:ℤ)*L.length + (B:ℤ)*packed D n (L.map (center D)) := by
  induction L with
  | nil =>
    change ((0:ℕ):ℤ) = mass [] + (J:ℤ)*([] : Rule).length + (B:ℤ)*(0:ℕ)
    simp [mass]
  | cons p L ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change ((column D (n+1) p + packed D (n+1) L:ℕ):ℤ) = _
    rw [List.map_cons,column_succ hd hp,Int.natCast_add,ht,Int.natCast_add,shift_cast hp.2.2,
        Int.natCast_mul,List.length_cons,Int.natCast_add,Int.natCast_one,
        show mass (p::L) = p.2 + mass L by simp [mass],
        show packed D n (center D p :: L.map (center D)) =
          column D n (center D p)+packed D n (L.map (center D)) by rfl,
        Int.natCast_add]
    ring

theorem mass_le (h : ∀ p ∈ L, Fits D p) : |mass L| ≤ (J:ℤ)*L.length := by
  induction L with
  | nil => simp [mass]
  | cons p L ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [show mass (p::L) = p.2 + mass L by simp [mass],List.length_cons,
      Int.natCast_add,Int.natCast_one,mul_add,mul_one,add_comm]
    exact (abs_add_le ..).trans (add_le_add ht hp.2.2)

theorem radix_bound (hlen : L.length ≤ limit) (h : ∀ p ∈ L, Fits D p) :
    0 ≤ mass L + (J:ℤ)*L.length ∧ mass L + (J:ℤ)*L.length < B := by
  have hh := abs_le.mp (mass_le h)
  have h₂ : (J:ℤ)*L.length ≤ (J:ℤ)*limit :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h₃ : 2*(J:ℤ)*limit < B := by decide
  rw [mul_assoc] at h₃
  omega

theorem localRead_eq (hd : 0 < D) (hlen : L.length ≤ limit)
    (h : ∀ p ∈ L, Fits D p) (n : ℕ) :
    localRead n L.length (packed D n L) = localCost D n L := by
  induction n generalizing L with
  | zero => rw [localRead,localCost,packed_zero h]
  | succ n ih =>
    let r := (mass L+(J:ℤ)*L.length).toNat
    let T := L.map (center D)
    have hr : (r:ℤ) = mass L+(J:ℤ)*L.length :=
      Int.toNat_of_nonneg (radix_bound hlen h).1
    have hrB : r < B := by
      have := (radix_bound hlen h).2
      omega
    have he : packed D (n+1) L = r + B*packed D n T := by
      apply Int.ofNat_inj.mp
      rw [packed_succ hd h,Int.natCast_add,Int.natCast_mul,hr]
    have ht : ∀ p ∈ T, Fits D p := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact fits_center hd (h q hq)
    have htlen : T.length = L.length := List.length_map _
    have ht' := ih (show T.length ≤ limit from htlen ▸ hlen) ht
    rw [htlen] at ht'
    rw [localRead,localCost,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hrB,
      Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt hrB,zero_add,hr,
      add_sub_cancel_right,ht']

end TrackReference.Cell
