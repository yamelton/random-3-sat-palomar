module
public import TrackPower.Blocks
import all TrackPower.Blocks
public import TrackMidpoint.Charge
import all TrackMidpoint.Charge
@[expose] public section


/-! A projected vector for one radar sample. The bias is inserted
before division so that all computations after specialization are on
nonnegative integers. The check explicitly guards against clipping. -/
namespace TrackPower.Signal
open ThreeSat Packet Radar Enclosure TrackMidpoint TrackBatch
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def raw (x : B) := Nat.add (2^272) x.c.p
def digit (x : B) := Nat.shiftRight (Nat.sub (raw x) x.c.n) 210
def legal (x : B) := Nat.ble (Nat.mul x.e (2^50)) d &&
  Nat.ble x.c.n (raw x) && Nat.ble (digit x) (2^63)

theorem legal_digit (x : B) (h : legal x = true) :
    tight x.val = true ∧ digit x ≤ 2^63 ∧ (digit x : ℤ) = center x.val + ((2^62 : ℕ) : ℤ) := by
  simp only [legal,Bool.and_eq_true,Nat.ble_eq] at h
  refine ⟨?_,h.2,?_⟩
  · rw [tight,decide_eq_true_eq]
    have := Int.ofNat_le.mpr h.1.1
    change ((x.e * 2^50 : ℕ) : ℤ) ≤ d at this
    simpa [B.val,unit] using this
  have he : x.c.n ≤ raw x := h.1.2
  change (((raw x - x.c.n) >>> 210 : ℕ) : ℤ) = _
  rw [show ((2^62 : ℕ) : ℤ) = 2^62 by norm_num,Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_sub he,center,
    show D = 2^210*unit by decide,Int.mul_ediv_mul_of_pos_left _ _ (by decide)]
  rw [show (raw x : ℤ) - x.c.n = x.val.mid + 2^62*2^210 by
        change (((2^272+x.c.p : ℕ) : ℤ) - x.c.n) = _
        simp only [B.val,TrackStability.Z.val, Int.natCast_add,Nat.cast_ofNat,Int.natCast_pow]
        ring,
    Int.natCast_pow,Nat.cast_ofNat, Int.add_mul_ediv_right _ _ (by decide)]

def pack : List B → Radix.Data
  | [] => ⟨0,0⟩
  | x::xs =>
    let t := pack xs
    ⟨Nat.add (Nat.shiftLeft (digit x) (Nat.mul 128 xs.length)) t.word,
      Nat.add (digit x) t.total⟩

theorem pack_eq (xs : List B) :
    pack xs = Radix.packed true 128 xs.length (fun i => (xs.map digit).getD i 0) := by
  induction xs with
  | nil => simp [Radix.packed,Radix.backward];rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm,Radix.packed_add,Radix.packed_one]
    have ht : (fun i => ((x::xs).map digit).getD (1+i) 0) =
        (fun i => (xs.map digit).getD i 0) := by
      funext i
      simp [List.getD_eq_getElem?_getD,Nat.add_comm]
    rw [ht,← ih]
    rfl

theorem coordinate (x : B) (h : legal x = true) (t : ℕ) (u : ℤ)
    (ht : t = digit x) (hu : u = center x.val) :
    t ≤ 2^63 ∧ (t:ℤ) = u + ((2^62 : ℕ) : ℤ) := by
  subst t u
  exact (legal_digit _ h).2

theorem passage (as : Array Box) (xs : List B)
    (hi : xs.all legal = true) (hx : xs.map B.val = as.toList)
    (i : ℕ) (h : i < as.size) :
    (xs.map digit).getD i 0 ≤ 2^63 ∧
    ((xs.map digit).getD i 0:ℤ) = Linear.val (as.map center) i + ((2^62 : ℕ) : ℤ) := by
  have he : xs.length = as.size := by simpa using congrArg List.length hx
  have h₂ : i < xs.length := by omega
  have h₃ : i < (xs.map digit).length := by simpa
  apply coordinate xs[i] (List.all_eq_true.mp hi _ (List.getElem_mem h₂))
  · rw [List.getD_eq_getElem _ _ h₃,List.getElem_map]
  · have hg : xs[i].val = as[i] := by
      have hh := congrArg (fun l : List Box => l[i]?) hx
      simpa [List.getElem?_eq_getElem,h,h₂] using hh
    simp [hg,Linear.val,Array.getD_eq_getD_getElem?,h]

theorem map_all {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (as : Array β) (xs : List α) (hi : xs.all p = true) (hx : xs.map f = as.toList)
    (h : ∀ x, p x = true → q (f x) = true) : as.all q = true := by
  rw [← Array.all_toList,← hx,List.all_map,List.all_eq_true]
  intro x hm
  exact h _ (List.all_eq_true.mp hi x hm)

theorem tight_proof (as : Array Box) (xs : List B)
    (hi : xs.all legal = true) (hx : xs.map B.val = as.toList) : as.all tight = true :=
  map_all B.val legal tight as xs hi hx (fun x h => (legal_digit x h).1)

theorem ok_proof (as : Array Box) (xs : List B)
    (hi : xs.all legal = true) (hx : xs.map B.val = as.toList) :
    Charge.VectorOK as.size (pack xs) (as.map center) := by
  have he : xs.length = as.size := by simpa using congrArg List.length hx
  refine ⟨fun i => (xs.map digit).getD i 0,?_,passage as xs hi hx⟩
  rw [← he,pack_eq]

theorem rep (n : ℕ) (as : Array Box) (xs : List B)
    (hi : xs.all legal = true) (hn : n = as.size) (hx : xs.map B.val = as.toList) :
    Charge.VectorOK n (pack xs) (as.map center) ∧ as.all tight = true := by
  subst n
  exact ⟨ok_proof as xs hi hx,tight_proof as xs hi hx⟩

def signal (a neg : Bool) (x : Q) (t : B) (m : Mark) :=
  let p := x.pow neg m.degree
  let y := if a then p.sub (x.into neg) else p
  let v := if a then B.one else t.mul t
  ((lens m).mul y).mul v

def signals (a neg : Bool) (l : List Mark) (m e p n r : ℕ) :=
  l.map (signal a neg ⟨m,e⟩ ⟨⟨p,n⟩,r⟩)

theorem signal_val (a neg : Bool) (x : Q) (t : B) (m : Mark)
    (hd : m.degree < 2^62) :
    (signal a neg x t m).val = m.scale * m.power a (x.into neg).val *
      (if a then 1 else t.val*t.val) := by
  cases a <;> simp only [signal,lens,Mark.scale,prec,Mark.power,Bool.false_eq_true,
    ↓reduceIte,B.val_mul,B.val_one,B.val_sub,B.val_rat,TrackStability.Z.val_int,
    Q.val_pow _ _ _ hd,Int.natCast_pow,Nat.cast_ofNat]

abbrev Painter := ℕ → ℕ → ℕ → ℕ → ℕ → List B

def render (paint : Painter) (neg : Bool) (w : B) :=
  let y := Q.take (arg w) neg
  let t := ex w
  paint y.m y.e t.c.p t.c.n t.e

theorem render_eq (a neg : Bool) (L : Nodes) (paint : Painter)
    (he : paint = signals a neg L.toList) (hv : valid L.toList = true)
    (w : B) (h : Q.agrees (arg w) neg = true) :
    (render paint neg w).map B.val = (project a L (-w.val).evalExp).toList := by
  subst paint
  simp only [render,signals,List.map_map,project,Array.toList_map]
  apply List.map_congr_left
  intro m hm
  have hd := List.all_eq_true.mp hv _ hm
  rw [Nat.ble_eq] at hd
  change (signal a neg (Q.take (arg w) neg) (ex w) m).val = _
  rw [signal_val _ _ _ _ _ (by omega),Q.val_take _ neg h]
  simp [arg,ex]

theorem render_ok (a neg : Bool) (L : Nodes) (paint : Painter)
    (he : paint = signals a neg L.toList) (hv : valid L.toList = true)
    (w : B) (h : Q.agrees (arg w) neg = true)
    (hp : (render paint neg w).all legal = true) :
    Charge.VectorOK L.size (pack (render paint neg w)) (Charge.vectorData a L w.val) ∧
    (project a L (-w.val).evalExp).all tight = true :=
  rep L.size _ _ hp (by simp [project]) (render_eq a neg L paint he hv w h)

end TrackPower.Signal
