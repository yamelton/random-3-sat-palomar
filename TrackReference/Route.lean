module
public import TrackReference.Cell
import all TrackReference.Cell
@[expose] public section


/-! Route every point to its exact dyadic cell once, and sum its
biased moment digits in that cell. The remainder cell uses only
variation. Concatenation is pointwise addition of the lists. -/

namespace TrackReference.Cell
open ThreeSat ThreeSat.Quadrature
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def payload (D : ℤ) (n : ℕ) (p : Point) := Nat.succ (Nat.mul B (column D n p))

def route (D : ℤ) (n : ℕ) : ℕ → Point → ℕ × ℕ :=
  Nat.rec (fun p => (0,p.2.natAbs))
    (fun _ ih p =>
      if D < 2*p.1 then (0,payload D n p)
      else
        let z := ih (dilate p)
        (z.1.succ,z.2))

def lookup (i : ℕ) : List (ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ a =>
    Bool.rec (motive := fun _ => ℕ) a (Nat.add p.2 a) (Nat.beq i p.1))

def get (D : ℤ) (n k : ℕ) (L : Rule) (i : ℕ) :=
  lookup i (L.map (route D n k))

def collect : ℕ → (ℕ → ℕ) → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih f => f 0 :: ih (fun i => f i.succ))

def summary (D : ℤ) (n k : ℕ) (L : Rule) :=
  collect (k+1) (get D n k L)

def readCell (n x : ℕ) := localRead n (x%B) (x/B)

def readSummary (n : ℕ) : List ℕ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: xs => readCell n x + readSummary n (y :: xs)

theorem lookup_cons (i j x : ℕ) (L : List (ℕ × ℕ)) :
    lookup i ((j,x)::L) = (if i = j then x + lookup i L else lookup i L) := by
  change Bool.rec (motive := fun _ => ℕ) (lookup i L) (x+lookup i L)
    (Nat.beq i j) = _
  cases h : Nat.beq i j <;> simp [← Nat.beq_eq,h]

theorem get_cons (D : ℤ) (n k : ℕ) (p : Point) (L : Rule) (i : ℕ) :
    get D n k (p::L) i =
      (if i = (route D n k p).1 then (route D n k p).2 + get D n k L i
       else get D n k L i) := by
  unfold get
  rw [List.map_cons]
  exact lookup_cons .. 

theorem route_succ (D : ℤ) (n k : ℕ) (p : Point) :
    route D n (k+1) p =
      if D < 2*p.1 then (0,payload D n p)
      else ((route D n k (dilate p)).1.succ,(route D n k (dilate p)).2) := rfl

theorem get_zero (D : ℤ) (n : ℕ) (L : Rule) :
    (get D n 0 L 0:ℤ) = variation L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [get_cons,show route D n 0 p = (0,p.2.natAbs) by rfl]
    simp [ih,variation] at *

theorem get_head (D : ℤ) (n k : ℕ) (L : Rule) :
    get D n (k+1) L 0 = (high D L).length + B*packed D n (high D L) := by
  induction L with
  | nil => simp [high,packed,get,lookup]
  | cons p L ih =>
    rw [get_cons,route_succ]
    by_cases h : D < 2*p.1
    · rw [if_pos h,if_pos rfl,ih,show high D (p::L) = p :: high D L by simp [high,h]]
      change (B*column D n p + 1) + _ =
        _ + B*(column D n p + packed D n (high D L))
      rw [List.length_cons,mul_add]
      omega
    · rw [if_neg h,if_neg ((Nat.succ_ne_zero _).symm),ih,
        show high D (p::L) = high D L by simp [high,h]]

theorem get_tail (D : ℤ) (n k : ℕ) (L : Rule) (i : ℕ) :
    get D n (k+1) L (i+1) = get D n k (low D L) i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [get_cons,route_succ]
    by_cases h : D < 2*p.1
    · rw [if_pos h,if_neg (Nat.succ_ne_zero _),ih,
        show low D (p::L) = low D L by simp [low,not_le_of_gt h]]
    · rw [if_neg h,ih,show low D (p::L) = dilate p :: low D L by simp [low,le_of_not_gt h],
        get_cons]
      simp

theorem summary_succ (D : ℤ) (n k : ℕ) (L : Rule) :
    summary D n (k+1) L =
      ((high D L).length + B*packed D n (high D L)) :: summary D n k (low D L) := by
  change get D n (k+1) L 0 :: collect (k+1) (fun i => get D n (k+1) L (i+1)) = _
  simp_rw [get_head,get_tail]
  rfl

theorem sum_append (D : ℤ) (n k : ℕ) (Q R : Rule) (i : ℕ) :
    get D n k (Q++R) i = get D n k Q i + get D n k R i := by
  induction Q with
  | nil => exact (zero_add _).symm
  | cons p Q ih =>
    rw [List.cons_append,get_cons,get_cons,ih]
    split <;> simp [add_assoc]

theorem collect_add (m : ℕ) (f g : ℕ → ℕ) :
    collect m (fun i => f i + g i) = List.zipWith Nat.add (collect m f) (collect m g) := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    change (f 0+g 0)::collect m (fun i => f i.succ + g i.succ) =
      (f 0+g 0)::List.zipWith Nat.add (collect m (fun i => f i.succ)) (collect m (fun i => g i.succ))
    exact congrArg (List.cons _) (ih _ _)

theorem summary_append (D : ℤ) (n k : ℕ) (Q R : Rule) :
    summary D n k (Q++R) =
      List.zipWith Nat.add (summary D n k Q) (summary D n k R) := by
  have he : get D n k (Q++R) = fun i => get D n k Q i + get D n k R i :=
    funext (sum_append D n k Q R)
  rw [summary,he]
  exact collect_add .. 

variable {D : ℤ} {L : Rule}

theorem small_low (h : Small D L) : Small D (low D L) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hq,hb⟩ := List.mem_filter.mp hq
  have hs := h q hq
  refine ⟨?_,of_decide_eq_true hb,hs.2.2⟩
  change 0 ≤ 2*q.1
  omega

theorem fit_high (h : Small D L) : ∀ p ∈ high D L, Fits D p := by
  intro p hp
  obtain ⟨hq,hb⟩ := List.mem_filter.mp hp
  exact ⟨(of_decide_eq_true hb).le,(h p hq).2⟩

theorem readCell_eq (hd : 0 < D) (hlen : L.length ≤ limit)
    (h : ∀ p ∈ L, Fits D p) (n : ℕ) :
    readCell n (L.length+B*packed D n L) = localCost D n L := by
  have hB : L.length < B := lt_of_le_of_lt hlen (by decide)
  rw [readCell,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB,
    Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt hB,zero_add]
  exact localRead_eq hd hlen h n

theorem summary_eq (hd : 0 < D) (hlen : L.length ≤ limit) (h : Small D L) (n k : ℕ) :
    readSummary n (summary D n k L) = cost D n k L := by
  induction k generalizing L with
  | zero =>
    rw [cost]
    exact get_zero D n L
  | succ k ih =>
    have hh : (high D L).length ≤ limit := le_trans (List.length_filter_le _ _) hlen
    have hl : (low D L).length ≤ limit := by
      rw [low,List.length_map]
      exact le_trans (List.length_filter_le _ _) hlen
    rw [summary_succ,cost]
    change readCell n ((high D L).length + B*packed D n (high D L)) +
      readSummary n (summary D n k (low D L)) = _
    rw [readCell_eq hd hh (fit_high h),ih hl (small_low h)]

end TrackReference.Cell
