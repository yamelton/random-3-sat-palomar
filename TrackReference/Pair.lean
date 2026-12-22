module
public import TrackReference.Log
import all TrackReference.Log
@[expose] public section


/-! Express both fixed-log tests as sums over two rules. The site
formula is the same sum on the complementary abscissae. -/

namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.FixedLog ThreeSat.Quadrature
set_option maxRecDepth 8192

theorem total_add (L : Rule) (f : ℤ → ℤ) (a : ℤ) :
    L.foldl (fun s p => s+p.2*f p.1) a = a + total L f := by
  induction L generalizing a with
  | nil => simp [total]
  | cons p L ih =>
    rw [List.foldl_cons,ih]
    conv_rhs => unfold total; rw [List.foldl_cons,ih]
    simp [add_assoc]

theorem total_cons (p : Point) (L : Rule) (f : ℤ → ℤ) :
    total (p::L) f = p.2*f p.1 + total L f := by
  unfold total
  rw [List.foldl_cons,zero_add,total_add]
  rfl

theorem total_append (L R : Rule) (f : ℤ → ℤ) :
    total (L++R) f = total L f + total R f := by
  unfold total
  rw [List.foldl_append,total_add]
  rfl

theorem total_one (L : Rule) : total L (fun _ => 1) = mass L := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [total_cons,mul_one,ih]; simp [mass]

theorem total_cross (Q R : Rule) (f : ℤ → ℤ) :
    total (cross Q R) f = total Q (fun x => total R (fun y => f (x*y))) := by
  induction Q with
  | nil => rfl
  | cons p Q ih =>
    rw [show cross (p::Q) R = R.map (fun q => (p.1*q.1,p.2*q.2)) ++ cross Q R from rfl,
        total_append,ih,total_cons]
    congr 1
    clear ih
    induction R with
    | nil => simp [total]
    | cons q R ih =>
      rw [List.map_cons,total_cons,ih,total_cons,mul_add,mul_assoc]

def complement (Q : Rule) := Q.map fun p => ((2:ℤ)^154-p.1,p.2)

theorem total_complement (Q : Rule) (f : ℤ → ℤ) :
    total (complement Q) f = total Q (fun x => f (2^154-x)) := by
  induction Q with
  | nil => rfl
  | cons p Q ih =>
    rw [show complement (p::Q) = (2^154-p.1,p.2)::complement Q from rfl,total_cons,ih,total_cons]

theorem site_pair (Q : Rule) :
    FixedLog.site Q = pairLog 308 (complement Q) (complement Q) := by
  unfold FixedLog.site pairLog
  rw [total_cross,total_complement]
  apply congrArg (total Q)
  funext x
  rw [total_complement]
  apply congrArg (total Q)
  funext y
  rw [show (2:ℤ)^308-(2^154-x)*(2^154-y)=2^154*(x+y)-x*y by rw [show 308=154+154 by rfl,pow_add]; ring]

def weighted (f : ℕ → ℕ) : Rule → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ s =>
    Nat.add (Nat.mul p.2.toNat (f p.1.toNat)) s)

theorem total_nat {L : Rule} {D : ℤ} {f : ℤ → ℤ} {g : ℕ → ℕ}
    (h : OnMsg D L)
    (hf : ∀ x : ℕ, (x:ℤ) < D → f x = (g x:ℤ)) :
    total L f = (weighted g L:ℤ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p (List.mem_cons_self ..)
    have hL : OnMsg D L := fun q hq => h q (List.mem_cons_of_mem _ hq)
    change total (p::L) f = ((p.2.toNat*g p.1.toNat + weighted g L:ℕ):ℤ)
    rw [total_cons,ih hL,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hp.2.2,
        ← hf _ (by rw [Int.toNat_of_nonneg hp.1]; exact hp.2.1),
        Int.toNat_of_nonneg hp.1]

def pairNat (e : ℕ) (Q R : Rule) : ℕ :=
  weighted (fun x => weighted (fun y =>
    fixedNat e (Nat.sub (Nat.pow 2 e) (Nat.mul x y))) R) Q

theorem pairNat_eq {e : ℕ} {D E : ℤ} {Q R : Rule}
    (hQ : OnMsg D Q) (hR : OnMsg E R) (he : e < 512) (h : D*E = 2^e) :
    pairLog e Q R = (pairNat e Q R : ℤ) := by
  unfold pairLog pairNat
  rw [total_cross]
  refine total_nat hQ fun x hx => total_nat hR fun y hy => ?_
  have hxy : (x:ℤ)*y < 2^e := by
    rw [← h]
    exact (mul_le_mul_of_nonneg_right hx.le (by omega)).trans_lt
      (mul_lt_mul_of_pos_left hy (by omega))
  have hlt : x*y < 2^e := by exact_mod_cast hxy
  change fixed e (2^e-(x:ℤ)*y) = (fixedNat e (2^e-x*y):ℤ)
  rw [← fixedNat_eq he (Nat.sub_pos_of_lt hlt) (Nat.sub_le ..),Int.natCast_sub hlt.le]
  push_cast
  rfl

def checkMsg (D : ℤ) (L : Rule) :=
  L.all fun p => decide (0 ≤ p.1 ∧ p.1 < D ∧ 0 ≤ p.2)

theorem checked_msg {D L} (h : checkMsg D L = true) : OnMsg D L :=
  fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem weighted_append (f : ℕ → ℕ) (P Q : Rule) :
    weighted f (P++Q) = weighted f P + weighted f Q := by
  induction P with
  | nil => exact (zero_add _).symm
  | cons p P ih =>
    change p.2.toNat * f p.1.toNat + weighted f (P++Q) =
      p.2.toNat * f p.1.toNat + weighted f P + weighted f Q
    rw [ih,add_assoc]

def block (e : ℕ) (Q R : Rule) (i n : ℕ) := pairNat e ((Q.drop i).take n) R

theorem step (e : ℕ) (Q R : Rule) (i n a b : ℕ)
    (ha : pairNat e (Q.take i) R = a) (hb : block e Q R i n = b) :
    pairNat e (Q.take (i+n)) R = a+b := by
  rw [← ha,← hb,List.take_add]
  exact weighted_append _ _ _

theorem init (e : ℕ) (Q R : Rule) : pairNat e (Q.take 0) R = 0 := rfl

theorem complete (e : ℕ) (Q R : Rule) (i a : ℕ)
    (h : pairNat e (Q.take i) R = a) (hi : Q.length = i) : pairNat e Q R = a := by
  rwa [List.take_of_length_le hi.le] at h

end TrackReference
