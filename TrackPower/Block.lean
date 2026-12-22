module
public import TrackPower.Evaluate
import all TrackPower.Evaluate
public import TrackPower.Blend
import all TrackPower.Blend
public import TrackMidpoint.Charge
import all TrackMidpoint.Charge
public import TrackSlope.Row
import all TrackSlope.Row
@[expose] public section


/-! A segment of the original beam order can be specialized once.
The resulting function accepts every front row and band. Its
correctness is uniform over all matching inputs and all valid prefixes. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def Aligned (n : ℕ) (A : Chart) (i : ℕ) (xs : List PackedBeam) :=
  ∀ (j : ℕ) (hj : j < xs.length),
    i+j < A.size ∧ Agreement n (beam A (i+j)) xs[j] ∧ Limits xs[j]

variable {n i m : ℕ} {A : Chart} {xs ys : List PackedBeam}

theorem aligned (h : Representation n A xs) (hw : ready n A = true) : Aligned n A 0 xs := by
  intro j hj
  rw [Nat.zero_add]
  have ha : j < A.size := h.size ▸ hj
  have hb := h.get j hj
  refine ⟨ha,hb,limits hb ?_⟩
  simp only [ready,Bool.and_eq_true,rangeAll,List.all_eq_true,List.mem_range] at hw
  exact hw.2 j ha

theorem Aligned.left (h : Aligned n A i (xs++ys)) : Aligned n A i xs := by
  intro j hj
  have g := h j (by simp;omega)
  simpa only [List.getElem_append_left hj] using g

theorem Aligned.right (h : Aligned n A i (xs++ys)) : Aligned n A (i+xs.length) ys := by
  intro j hj
  have g := h (xs.length+j) (by simp [hj])
  simpa only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    Nat.add_assoc] using g

theorem Aligned.head {q : PackedBeam} (h : Aligned n A i (q::xs)) :
    i < A.size ∧ Agreement n (beam A i) q ∧ Limits q := by
  simpa only [Nat.add_zero,List.getElem_cons_zero] using! h 0 (by simp)

theorem Aligned.tail {q : PackedBeam} (h : Aligned n A i (q::xs)) : Aligned n A (i+1) xs := by
  intro j hj
  simpa only [List.getElem_cons_succ,show i+(j+1) = i+1+j by omega] using! h (j+1) (by simpa)

abbrev Evaluator := Mode → Bag

def Program (i n : ℕ) (e : Evaluator) : Prop :=
  ∀ {b : Band} {F : Phase.Table} {k : ℕ} {u : Mode}, Frame b F k u →
    i+n ≤ b.s → b.s ≤ rearData.size → Bag.Valid rearData (value b F k) i n (e u)

noncomputable def accumulate : List PackedBeam → Evaluator
  | [] => fun _ => Bag.empty
  | q::qs => fun u =>
    Bag.join 1 (Bag.single q (useBeam (act u) q)) (accumulate qs u)

theorem cumulative (h : Aligned 91 rearData i xs) : Program i xs.length (accumulate xs) := by
  induction xs generalizing i with
  | nil => exact fun _ _ _ => Bag.Valid.zero _ _ _
  | cons q qs ih =>
    intro b F k u hu hi hs
    rw [List.length_cons] at hi
    have hc := scalar hu h.head.2.1 h.head.2.2 (by omega) hs
    have ht := ih h.tail hu (by omega) hs
    rw [accumulate,List.length_cons,Nat.add_comm qs.length 1]
    exact (Bag.Valid.single hc h.head.2.1).join ht

theorem certified (i n : ℕ) (xs : List PackedBeam) (g : Evaluator)
    (h : Aligned 91 rearData i xs) (hn : xs.length = n)
    (he : g = accumulate xs) : Program i n g := by
  subst g n
  exact cumulative h

def glue (n _m : ℕ) (f g : Evaluator) : Evaluator := fun u => Bag.join n (f u) (g u)

theorem glued (i n m : ℕ) (f g : Evaluator) (h : Program i n f) (w : Program (i+n) m g) :
    Program i (n+m) (glue n m f g) := by
  intro b F k u hu hi hs
  exact (h hu (by omega) hs).join (w hu (by omega) hs)

theorem calculated {s k : ℕ} {g : Evaluator} {b : Band} {F : Phase.Table}
    {u : Mode} {x : Bag} (he : Program 0 s g) (hu : Frame b F k u) (hn : s = b.s)
    (hs : b.s ≤ rearData.size) (hx : g u = x) : Bag.Valid rearData (value b F k) 0 b.s x := by
  subst s x
  exact he hu (by omega) hs

end TrackPower.Window
