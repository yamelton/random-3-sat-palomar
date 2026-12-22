module
public import TrackPower.Pow
import all TrackPower.Pow
public import SatPacket
import all SatPacket
@[expose] public section


/-! The two sums in `Packet.values` can be evaluated from one list,
in the original order, with exactly the original roundings. -/
namespace TrackPower
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet TrackStability

theorem collect_eq {α : Type} [Inhabited α] (N : Array α) (f : α → Box) :
    collect N.size (fun i => f (N.getD i default)) =
      N.toList.foldl (fun x m => x + f m) 0 := by
  have he : (List.range N.size).map (fun i => N.getD i default) = N.toList := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    have hi' : i < N.size := by simpa using hj
    simp [Array.getD_eq_getD_getElem?,hi']
  unfold collect
  rw [← Array.foldl_toList,Array.toList_range]
  conv => rhs; rw [← he,List.foldl_map]

theorem collect_proj {α : Type} [Inhabited α] (N : Nodes) (f : Mark → α)
    (g : α → Box) :
    collect N.size (fun i => g ((N.map f).getD i default)) =
      N.toList.foldl (fun x m => x + g (f m)) 0 := by
  have h := collect_eq (N.map f) g
  simpa only [Array.size_map,Array.toList_map,List.foldl_map] using h

def valid (l : List Mark) : Bool := l.all (fun m => Nat.ble m.degree (2^62-1))
def lens (m : Mark) := B.rat (Z.int m.coeff) (2^90)
def bend (m : Mark) := B.rat (Z.int m.angle) (2^90)
def readQ (a neg : Bool) (x : Q) (m : Mark) :=
  let v := lens m
  let p := x.pow neg m.degree
  let t := (v.mul v).mul (if a then p.sub (x.into neg) else p)
  (t,t.mul (bend m))

theorem val_readQ (a neg : Bool) (x : Q) (m : Mark) (hd : m.degree < 2^62) :
    ((readQ a neg x m).1.val, (readQ a neg x m).2.val) =
      readTerm a m (x.into neg).val := by
  cases a <;> simp only [readQ,lens,bend,readTerm,Mark.power,Mark.scale,Mark.factor,
    prec,B.val_mul,B.val_rat,B.val_sub,Q.val_pow _ _ _ hd,Z.val_int,
    Int.natCast_pow,Nat.cast_ofNat,Bool.false_eq_true,↓reduceIte]

def sums (a neg : Bool) (x : Q) (l : List Mark) (u v : B) :=
  l.foldl (fun s m =>
    let t := readQ a neg x m
    (s.1.add t.1,s.2.add t.2)) (u,v)

theorem val_pair (f : Mark → B × B) (g : Mark → Box × Box)
    (e : ∀ m : Mark, m.degree < 2^62 → ((f m).1.val,(f m).2.val) = g m)
    (l : List Mark) (u v : B) (h : valid l = true) :
    (let t := l.foldl (fun s m => (s.1.add (f m).1,s.2.add (f m).2)) (u,v)
     (t.1.val,t.2.val)) =
    (l.foldl (fun z m => z+(g m).1) u.val, l.foldl (fun z m => z+(g m).2) v.val) := by
  induction l generalizing u v with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨hd,hh⟩ : m.degree ≤ 2^62-1 ∧ valid l = true := by
      simpa only [valid,List.all_cons,Nat.ble_eq,Bool.and_eq_true] using h
    rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,← e m (by omega)]
    exact (ih (u.add (f m).1) (v.add (f m).2) hh).trans (by rw [B.val_add,B.val_add])

theorem val_sums (a neg : Bool) (x : Q) (l : List Mark) (u v : B)
    (h : valid l = true) :
    ((sums a neg x l u v).1.val,(sums a neg x l u v).2.val) =
      (l.foldl (fun z m => z+(readTerm a m (x.into neg).val).1) u.val,
       l.foldl (fun z m => z+(readTerm a m (x.into neg).val).2) v.val) :=
  val_pair _ (fun m => readTerm a m (x.into neg).val) (val_readQ a neg x) l u v h

def ex (w : B) := w.neg.evalExp
def arg (w : B) := B.one.sub (ex w)
def results (a neg : Bool) (l : List Mark) (w : B) :=
  let t := ex w
  let s := sums a neg (Q.take (arg w) neg) l B.zero B.zero
  if a then
    (s.1.add (w.mul t),s.2.sub ((t.sub ((w.neg.scale 2).div 3).evalExp).scale 3))
  else
    ((((t.mul t).mul t).mul s.1).sub (t.mul t),
      ((t.mul t).mul s.2).sub ((w.neg.scale 3).div 2).evalExp)

theorem val_results (a neg : Bool) (N : Nodes) (w : B)
    (h : valid N.toList = true) (hs : Q.agrees (arg w) neg = true) :
    ((results a neg N.toList w).1.val,(results a neg N.toList w).2.val) =
      values a N w.val := by
  have s := val_sums a neg (Q.take (arg w) neg) N.toList B.zero B.zero h
  rw [Q.val_take _ neg hs,B.val_zero] at s
  have e₁ := congrArg Prod.fst s
  have e₂ := congrArg Prod.snd s
  dsimp only at e₁ e₂
  dsimp only [values]
  rw [collect_proj N (fun m => readTerm a m (1 - (-w.val).evalExp)) Prod.fst,
      collect_proj N (fun m => readTerm a m (1 - (-w.val).evalExp)) Prod.snd]
  cases a <;> simp only [results,Bool.false_eq_true,↓reduceIte,
    B.val_add,B.val_sub,B.val_mul,B.val_scale,B.val_div,B.val_evalExp,B.val_neg,e₁,e₂]
    <;> simp only [arg,ex,B.val_sub,B.val_one,B.val_evalExp,B.val_neg,Nat.cast_ofNat]

end TrackPower
