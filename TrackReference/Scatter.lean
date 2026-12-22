module
public import TrackReference.Route
import all TrackReference.Route
@[expose] public section


namespace TrackReference.Cell
open ThreeSat ThreeSat.Quadrature
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def tracker (D n : ℕ) (w : ℤ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (fun _ i => (i,w.natAbs))
    (fun _ ih x i =>
      Bool.rec (motive := fun _ => ℕ × ℕ)
        (i,payload D n (x,w))
        (ih (Nat.add x x) (Nat.succ i)) (Nat.ble (Nat.add x x) D))

theorem tracker_eq (D n k x : ℕ) (w : ℤ) (i : ℕ) :
    tracker D n w k x i =
    (i + (route D n k (x,w)).1, (route D n k (x,w)).2) := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    rw [route_succ]
    change Bool.rec (motive := fun _ => ℕ × ℕ)
        (i,payload D n (x,w))
        (tracker D n w k (x+x) (i+1)) (Nat.ble (x+x) D) = _
    cases h : Nat.ble (x+x) D with
    | false =>
      have hn : ¬(x+x ≤ D) := by rw [← Nat.ble_eq,h]; decide
      rw [if_pos (show (D:ℤ) < 2*(x:ℤ) by omega)]
      rfl
    | true =>
      rw [Nat.ble_eq] at h
      rw [if_neg (show ¬(D:ℤ) < 2*(x:ℤ) by omega)]
      have hd : dilate (x,w) = (↑(x+x),w) := by
        unfold dilate
        simp [two_mul]
      rw [hd]
      change tracker D n w k (x+x) (i+1) = _
      rw [ih]
      simp only [Nat.succ_add,Nat.add_succ]

def fastRoute (D : ℤ) (n k : ℕ) (p : Point) :=
  if 0 ≤ D ∧ 0 ≤ p.1 then tracker D.toNat n p.2 k p.1.toNat 0
  else route D n k p

theorem fastRoute_eq (D : ℤ) (n k : ℕ) (p : Point) :
    fastRoute D n k p = route D n k p := by
  unfold fastRoute
  split
  · rename_i h
    rw [tracker_eq,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2,zero_add]
  · rfl

def increment (i x : ℕ) : List ℕ → List ℕ :=
  Nat.rec (fun l => List.casesOn (motive := fun _ => List ℕ) l [] (fun a l => Nat.add x a :: l))
    (fun _ ih l => List.casesOn (motive := fun _ => List ℕ) l [] (fun a l => a :: ih l)) i

theorem increment_collect (m i x : ℕ) (f : ℕ → ℕ) :
    increment i x (collect m f) =
      collect m (fun j => if j = i then x+f j else f j) := by
  induction m generalizing i f with
  | zero => cases i <;> rfl
  | succ m ih =>
    cases i with
    | zero =>
      change (x+f 0)::collect m (fun j => f j.succ) =
        (if 0=0 then x+f 0 else f 0) ::
          collect m (fun j => if j.succ = 0 then x+f j.succ else f j.succ)
      simp
    | succ i =>
      change f 0 :: increment i x (collect m (fun j => f j.succ)) =
        (if 0=i.succ then x+f 0 else f 0) ::
          collect m (fun j => if j.succ = i.succ then x+f j.succ else f j.succ)
      simp [ih]

def scatter (D : ℤ) (n k : ℕ) : Rule → List ℕ :=
  List.rec (motive := fun _ => List ℕ) (collect (k+1) (fun _ => 0))
    (fun p _ a =>
      let r := fastRoute D n k p
      increment r.1 r.2 a)

theorem scatter_eq (D : ℤ) (n k : ℕ) (L : Rule) :
    scatter D n k L = summary D n k L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change increment (fastRoute D n k p).1 (fastRoute D n k p).2 (scatter D n k L) = _
    rw [fastRoute_eq,ih,summary,increment_collect,summary]
    exact congrArg (collect (k+1)) (funext fun i => (get_cons D n k p L i).symm)

end TrackReference.Cell
