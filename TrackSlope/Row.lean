module
public import TrackSlope.Acc
import all TrackSlope.Acc
public import TrackPower.Window
import all TrackPower.Window
@[expose] public section


/-! Read any completed row as the original price table, the biased
reverse vector needed for the transpose operation, and its totals. -/
namespace TrackSlope.Acc
open ThreeSat TrackBatch TrackPower Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem head (w n : ℕ) (f : ℕ → ℕ) :
    Radix.forward w (n+1) f = Dense.push w (f 0)
      (Radix.forward w n (fun i => f (i+1))) := by
  rw [Dense.push_eq,Radix.forward,Radix.forward,sum_range_succ',sum_mul]
  simp only [pow_zero,mul_one,pow_succ,← mul_assoc,Radix.base,add_comm]

theorem digit_forward (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^w)
    (i : ℕ) (hi : i < n) : Dense.digit w (Radix.forward w n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [head]
    cases i with
    | zero => exact Dense.first (h 0 (by omega)) _
    | succ i =>
      rw [Dense.rest (h 0 (by omega))]
      exact ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

private theorem total_eq (n : ℕ) (f : ℕ → ℤ) :
    Radar.total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Radar.total]; rfl
  | succ n ih =>
    rw [Radar.total,Array.range_succ,Array.foldl_append,sum_range_succ,← ih]
    rfl

namespace Valid
variable {f : ℕ → Slope.Cell} {start n s : ℕ} {x : Acc}

theorem prices (h : Valid f start n x) (ok : x.bad = 0) (j : ℕ) (hj : j < n) :
    (f (start+j)).q = (Dense.digit 32 x.q j:ℤ) ∧ Dense.digit 32 x.q j ≤ 65536 := by
  have c := h ok
  have hb (i : ℕ) (hi : i < n) : price f start i ≤ 65536 := by
    have := (c.bound i hi).2.1
    unfold price
    omega
  have he : x.q = Radix.forward 32 n (price f start) := c.q
  rw [he,digit_forward _ _ _ (fun i hi => (hb i hi).trans_lt (by decide)) _ hj]
  exact ⟨(Int.toNat_of_nonneg (c.bound j hj).1).symm,hb j hj⟩

theorem represents (h : Valid f start n x) (ok : x.bad = 0) :
    Radix.Represents true 128 n (2^50) (2^51) x.data (fun i => (f (start+i)).a) := by
  have c := h ok
  refine ⟨alpha f start,c.a,?_⟩
  intro j hj
  have hb := (c.bound j hj).2.2
  simp only [alpha,Int.natCast_pow,Nat.cast_ofNat]
  omega

theorem alpha (h : Valid f 0 s x) (ok : x.bad = 0) :
    Radix.Represents true 128 s (2^50) (2^51) ⟨x.aw,x.atot⟩
      (Linear.val (Linear.tab s (fun j => (f j).a))) := by
  obtain ⟨v,hv,he⟩ := h.represents ok
  refine ⟨v,hv,?_⟩
  intro j hj
  rw [Linear.val_tab _ hj]
  simpa only [Nat.zero_add] using he j hj

theorem totals (h : Valid f 0 s x) (ok : x.bad = 0) :
    TrackPower.Window.TotalsOK (Slope.tally s (fun j => Slope.addend (f j)))
      x.vp x.vn x.a2 x.b2 x.e2 := by
  have c := h ok
  have hv := c.v
  have ha := c.a2
  have hb := c.b2
  have he := c.e2
  simp only [Nat.zero_add] at hv ha hb he
  simp only [TrackPower.Window.TotalsOK,Slope.tally,Slope.addend,total_eq,hv,ha,hb,he]

theorem group_prices {L : Array Slope.Cell} (h : Valid (Radar.get L) 0 s x)
    (ok : x.bad = 0) (m : ℕ) (bt : Radar.Parts s) (j : ℕ) (hj : j < s) :
    Linear.val (Slope.group m s L bt).prices j = (Dense.digit 32 x.q j:ℤ) ∧
      Dense.digit 32 x.q j ≤ 65536 := by
  rw [Slope.group,Linear.val_tab _ hj]
  simpa only [Nat.zero_add] using h.prices ok j hj

theorem group_totals {L : Array Slope.Cell} (h : Valid (Radar.get L) 0 s x)
    (ok : x.bad = 0) (m : ℕ) (bt : Radar.Parts s) :
    TrackPower.Window.TotalsOK (Slope.group m s L bt).sum x.vp x.vn x.a2 x.b2 x.e2 :=
  h.totals ok

theorem arr (h : Valid f 0 s x) : Valid (Radar.get (Radar.arr s f)) 0 s x := by
  apply h.congr
  intro j hj
  simp [Radar.get,Radar.arr,Array.getD,hj]

theorem pricesOK {r : ℕ} {L : ℕ → Array Slope.Cell} {a : ℕ → Acc}
    (h : ∀ i < r, Valid (Radar.get (L i)) 0 s (a i)) (ok : ∀ i < r, (a i).bad = 0)
    (m : ℕ) (bt : Radar.Parts s) :
    TrackPower.Window.PricesOK (Radar.arr r (fun i => (Slope.group m s (L i) bt).prices))
      r s (fun i j => Dense.digit 32 (a i).q j) := by
  intro i hi j hj
  have hu {α : Type} [Inhabited α] (f : ℕ → α) : Radar.get (Radar.arr r f) i = f i := by
    simp [Radar.get,Radar.arr,Array.getD,hi]
  rw [hu]
  exact (h i hi).group_prices (ok i hi) m bt j hj

end Valid
end TrackSlope.Acc
