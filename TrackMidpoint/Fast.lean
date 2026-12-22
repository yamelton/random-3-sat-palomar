module
public import TrackMidpoint.FastKernel
import all TrackMidpoint.FastKernel
@[expose] public section

namespace TrackMidpoint.Fast
open ThreeSat TrackBatch Charge
set_option maxHeartbeats 60000
set_option maxRecDepth 1024
set_option exponentiation.threshold 1024

private theorem top_eq (n gain offset : Nat) (x y : Radix.Data) :
    topNum n gain offset x y =
      (product (128*(n-1)) x.word y.word <<< 466) +
      ((n <<< 575)+(gain <<< 261)+(offset <<< 260)) := by
  let d := product (128*(n-1)) x.word y.word
  change ((d + n * (2^47 * 2^62)) <<< 466) + ((gain <<< 261) + (offset <<< 260)) =
    (d <<< 466) + ((n <<< 575) + (gain <<< 261) + (offset <<< 260))
  simp only [Nat.shiftLeft_eq]
  ring

private theorem low_eq (gain z : Nat) (x y : Radix.Data) :
    lowNum gain z x y = ((y.total <<< 513)+(x.total <<< 528)) + gain*z := by
  change ((2^47*y.total+2^62*x.total) <<< 466)+gain*z = _
  simp only [Nat.shiftLeft_eq]
  ring

theorem emit_eq (n : Nat) (y : Radix.Data) (h u v : Axis) (b j k w : Nat)
    (x z : Radix.Data) :
    emit n y h u v b j k w x.word z.word (x.total <<< 528) (z.total <<< 528) =
      pairCost n (h j) b (u k) (v k) w x z y := by
  simp only [pairCost,component,top_eq,low_eq,show Nat.mul 0 w = 0 from Nat.zero_mul w,Nat.zero_shiftLeft,Nat.add_zero]
  rfl

theorem write_eq (n : Nat) (y : Radix.Data) (h u v : Axis) (b : Nat) (p : PackedBeam) :
    write p (emit n y h u v b) (emit n y h u (fun k => Nat.sub (2^262) (v k)) b) =
      estimate n y h u v b p := by
  by_cases hk : 0 ≤ p.key.2
  · simp only [write,if_pos hk,estimate,sign]
    exact emit_eq n y h u v b _ _ _ p.re p.im
  · simp only [write,if_neg hk,estimate,sign]
    exact emit_eq n y h u _ b _ _ _ p.re p.im

theorem lower_eq (both : Bool) (n : Nat) (xs : List PackedBeam)
    (y : Radix.Data) (h u v : Axis) (b : Nat) (take : Bool) :
    lower both xs Nat.add (emit n y h u v b)
      (emit n y h u (fun k => Nat.sub (2^262) (v k)) b) take =
    visit both (estimate n y h u v b) xs take := by
  induction xs generalizing take with
  | nil => rfl
  | cons p xs ih =>
    cases take with
    | false => exact ih true
    | true =>
      exact congrArg₂ Nat.add (write_eq n y h u v b p) (ih (!both))

theorem execute_eq (both : Bool) (n : Nat) (xs : List PackedBeam) :
    execute both n (code both xs) = original both n xs := by
  funext y h u v b
  simp only [execute,code,original,bound,lower_eq]

theorem start (both : Bool) (n : Nat) : original both n [] = zero := by
  cases both <;> rfl

theorem step (both : Bool) (n : Nat) (xs : List PackedBeam) (rest : List (List PackedBeam))
    (c : Code) (f : Cost) (hc : code both xs = c) (he : xs.length % 2 = 0)
    (ht : original both n rest.flatten = f) :
    original both n (xs::rest).flatten = join (execute both n c) f := by
  rw [← hc,execute_eq,← ht]
  funext y h u v b
  rw [List.flatten_cons,original,bound_append both _ xs rest.flatten (fun _ => he)]
  rfl

end TrackMidpoint.Fast
