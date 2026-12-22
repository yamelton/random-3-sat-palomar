module
public import TrackQuadrature.Packet
import all TrackQuadrature.Packet
@[expose] public section


/-! A finite dot product with explicit arity, so the kernel can evaluate
the arithmetic as one expression on the input lists. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


def massHead : List B → B
  | [] => B.z
  | b::_ => b
def angleHead : List A → A
  | [] => A.z
  | a::_ => a
def massTail : List B → List B
  | [] => []
  | _::bs => bs
def angleTail : List A → List A
  | [] => []
  | _::as => as

def dotN : ℕ → List B → List A → A
  | 0,_,_ => A.z
  | n+1,m,v => (A.mass (massHead m) (angleHead v)).plus (dotN n (massTail m) (angleTail v))

theorem dotN_eq (n : ℕ) (m : List B) (v : List A) (hm : m.length=n) (hv : v.length=n) :
    dot m v = dotN n m v := by
  induction n generalizing m v with
  | zero =>
    simp only [List.length_eq_zero_iff] at hm hv
    subst m v
    rfl
  | succ n ih =>
    cases m with
    | nil => simp at hm
    | cons b m =>
      cases v with
      | nil => simp at hv
      | cons a v =>
        have step := ih m v (by simpa using hm) (by simpa using hv)
        unfold dot at step ⊢
        rw [List.zipWith_cons_cons,dotN,massHead,angleHead,massTail,angleTail,
          ←List.singleton_append,total_append,step]
        have he (x : A) : A.total [x] = x := by
          simp [A.total,A.plus,D.plus,A.z,A.fromB,B.z,D.ofNat]
        rw [he]

def dotIf (n : ℕ) (f : List B → List A → A) (m : List B) (v : List A) :=
  if Nat.beq m.length n && Nat.beq v.length n then f m v else dot m v

theorem dotIf_ok (n : ℕ) {f : List B → List A → A} (h : dotN n = f) : dot = dotIf n f := by
  subst f
  funext m v
  unfold dotIf
  split
  · next hv =>
      simp only [Bool.and_eq_true,Nat.beq_eq] at hv
      exact dotN_eq n m v hv.1 hv.2
  · rfl

end TrackQuadrature
