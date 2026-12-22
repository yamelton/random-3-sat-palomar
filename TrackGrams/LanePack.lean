module
public import TrackGrams.LaneRound
import all TrackGrams.LaneRound
@[expose] public section

namespace TrackGrams.Lane
open TrackBatch Radix Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def pack (C : ℕ) (f : ℕ → Score) : Score :=
  ⟨forward width C (fun i => (f i).ll),forward width C (fun i => (f i).lr),
    forward width C (fun i => (f i).hl),forward width C (fun i => (f i).hr)⟩

def take (z : Score) (i : ℕ) : Score :=
  ⟨Lanes.lane width z.ll i,Lanes.lane width z.lr i,Lanes.lane width z.hl i,Lanes.lane width z.hr i⟩

def Fits (z : Score) (n : ℕ) :=
  z.ll ≤ n*2^1160 ∧ z.lr ≤ n*2^1160 ∧ z.hl ≤ n*2^1160 ∧ z.hr ≤ n*2^1160

variable {C : ℕ}

theorem pack_congr {f g : ℕ → Score} (h : ∀ i < C, f i = g i) :
    pack C f = pack C g := by
  simp only [pack,Score.mk.injEq]
  exact ⟨Lanes.forward_congr _ _ fun i hi => by rw [h i hi],
    Lanes.forward_congr _ _ fun i hi => by rw [h i hi],
    Lanes.forward_congr _ _ fun i hi => by rw [h i hi],
    Lanes.forward_congr _ _ fun i hi => by rw [h i hi]⟩

theorem take_pack {f : ℕ → Score} {n i : ℕ} (h : ∀ c < C, Fits (f c) n)
    (hn : n ≤ 768) (hi : i < C) : take (pack C f) i = f i := by
  have hb : n*2^1160 < base width :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide +kernel)
  unfold take pack
  simp only
  rw [Lanes.lane_forward (fun c hc => (h c hc).1.trans_lt hb) _ hi,
    Lanes.lane_forward (fun c hc => (h c hc).2.1.trans_lt hb) _ hi,
    Lanes.lane_forward (fun c hc => (h c hc).2.2.1.trans_lt hb) _ hi,
    Lanes.lane_forward (fun c hc => (h c hc).2.2.2.trans_lt hb) _ hi]

theorem pack_zero (C : ℕ) : pack C (fun _ => zero) = zero := by
  simp [pack,forward,zero]

theorem fits_add {z : Score} {x : SignedBox} {n : ℕ} (h : Fits z n) (hx : Small 1160 x) :
    Fits (z.add x) (n+1) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  rcases hx with ⟨l,u⟩
  unfold Score.add
  cases x.negative <;>
    simp only [Fits,Nat.add_eq,cond_true,cond_false,Nat.succ_mul] <;> omega

private theorem land_eq (x y : ℕ) : Nat.land x y = x &&& y := rfl

theorem route {a : ℕ → ℕ} (s : ℕ → Bool) (ha : ∀ i < C, a i ≤ 2^1160) :
    Nat.land (forward width C a) (forward width C (fun i => maskOf (s i))) =
      forward width C (fun i => cond (s i) (a i) 0) := by
  rw [land_eq,Lanes.land (fun i hi => (ha i hi).trans_lt (by decide +kernel))
    (fun _ _ => mask_lt _)]
  exact Lanes.forward_congr _ _ fun i hi => select_eq (ha i hi) _

theorem routed_update (f : ℕ → Score) (x : ℕ → SignedBox)
    (h : ∀ i < C, Small 1160 (x i)) :
    let a := forward width C (fun i => (x i).lo)
    let b := forward width C (fun i => (x i).hi)
    let s := forward width C (fun i => maskOf (x i).negative)
    let v := Nat.land a s
    let w := Nat.land b s
    Score.mk (Nat.add (pack C f).ll (Nat.sub a v)) (Nat.add (pack C f).lr w)
      (Nat.add (pack C f).hl (Nat.sub b w)) (Nat.add (pack C f).hr v) =
      pack C (fun i => (f i).add (x i)) := by
  dsimp only
  rw [route (fun i => (x i).negative) (fun i hi => (h i hi).1),
    route (fun i => (x i).negative) (fun i hi => (h i hi).2)]
  have he (a : ℕ → ℕ) : forward width C a -
      forward width C (fun i => cond (x i).negative (a i) 0) =
      forward width C (fun i => a i - cond (x i).negative (a i) 0) :=
    Lanes.sub _ _ _ _ fun i _ => by cases (x i).negative <;> simp
  simp only [Nat.sub_eq,Nat.add_eq,he,pack,Lanes.add,Score.mk.injEq]
  refine ⟨Lanes.forward_congr _ _ ?_,Lanes.forward_congr _ _ ?_,
    Lanes.forward_congr _ _ ?_,Lanes.forward_congr _ _ ?_⟩ <;>
    intro i hi <;> unfold Score.add <;> cases (x i).negative <;> simp

theorem blend_eq {x : SignedBox} {y : ℕ → SignedBox} (f : ℕ → Score)
    (hx : Small 900 x) (hy : ∀ i < C, Small 640 (y i)) :
    blend C x (encode C y) (pack C f) = pack C (fun i => (f i).add (x.prod (y i))) := by
  have he := sign_eq C x.negative y
  unfold blend
  simp only [he]
  simp only [encode,low_eq hx.1 (fun i hi => (hy i hi).1),
    high_eq hx.2 (fun i hi => (hy i hi).2)]
  exact routed_update f (fun i => x.prod (y i)) fun i hi => productBound hx (hy i hi)

end TrackGrams.Lane

