module
public import TrackGrams.Reduce
import all TrackGrams.Reduce
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev TaylorState := MProd I I

def termStep (x : I) (i : ℕ) (s : TaylorState) : TaylorState :=
  let t := overNat (mul s.snd x) i
  ⟨add s.fst t,t⟩

def termLoop (x : I) : TaylorState :=
  forIn (m:=Id) [1:57] (⟨one,one⟩:TaylorState) (fun i a => .yield (termStep x i a))

def squareLoop (s : I) (n : ℕ) : I := sweep n s (fun _ x => mul x x)

structure TaylorOK (s : TaylorState) (v : PartialSum) : Prop where
  term : NonnegI s.snd
  total : NonnegI s.fst
  min : unit ≤ s.fst.lo
  eqTerm : s.snd.lo = v.term
  eqSum : s.fst.lo = v.total

theorem taylor_ok_step {x : I} (h : NonnegI x) {a : ℕ} (e : x.lo=a)
    (i : ℕ) (s : TaylorState) (v : PartialSum) (H : TaylorOK s v) :
    TaylorOK (termStep x (i+1) s) (taylorStep a i v) := by
  let t := overNat (mul s.snd x) (i+1)
  have D : 0 < i+1 := Nat.succ_pos _
  have P := H.term.prod h
  have K : NonnegI t := P.over D
  have E : t.lo=↑((downMul v.term a)/(i+1):ℕ) := by
    rw [Int.natCast_ediv]
    unfold t
    rw [over_eq P.valid D]
    dsimp only
    rw [H.term.low_mul h H.eqTerm e]
  have F : (add s.fst t).lo=s.fst.lo+t.lo := by rw [add_eq H.total.valid K.valid]
  refine ⟨K,H.total.sum K,?_,E,?_⟩
  · exact H.min.trans (F.symm ▸ le_add_of_nonneg_right K.nonneg)
  change (add s.fst t).lo = (↑(v.total+downMul v.term a/(i+1)):ℤ)
  rw [F,H.eqSum,E,Nat.cast_add]

theorem term_result {x : I} (h : NonnegI x) {a : ℕ} (e : x.lo=a) :
    TaylorOK (termLoop x) (taylor a 56) := by
  rw [termLoop,sweep_from 1 56 (⟨one,one⟩:TaylorState) (termStep x)]
  let P (i : ℕ) (s : TaylorState) := TaylorOK s (taylor a i)
  apply sweeping P
  · exact ⟨one_nonneg,one_nonneg,by decide,rfl,rfl⟩
  · intro i _ s H
    exact taylor_ok_step h e i s _ H

structure ExpOK (s : I) (x : ℕ) : Prop where
  nn : NonnegI s
  cap : s.hi ≤ unit
  exactHi : s.hi = x

theorem term_recip {x : I} (h : NonnegI x) {a : ℕ} (e : x.lo=a) :
    ExpOK (recipPos (add (termLoop x).fst ⟨0,1⟩)) (upInv (taylor a 56).total) := by
  have H := term_result h e
  have δ : NonnegI ⟨0,1⟩ := ⟨by decide,by decide⟩
  have T := H.total.sum δ
  have E : (add (termLoop x).fst ⟨0,1⟩).lo = (termLoop x).fst.lo := by
    simp only [add_eq H.total.valid δ.valid,add_zero]
  have K := H.min.trans_eq E.symm
  have L := unitP.trans_le K
  exact ⟨T.inv L,T.inv_bound K,T.high_inv L (E.trans H.eqSum)⟩

theorem square_result {s : I} {x : ℕ} (h : ExpOK s x) (n : ℕ) :
    ExpOK (squareLoop s n) (upSquares x n) := by
  induction n with
  | zero => rw [squareLoop,sweep_zero]; exact h
  | succ n ih =>
    rw [squareLoop,sweep_succ]
    exact ⟨ih.nn.prod ih.nn,(ih.nn.mul_bound ih.nn ih.cap).trans ih.cap,
      ih.nn.high_mul ih.nn ih.exactHi ih.exactHi⟩

end TrackGrams
