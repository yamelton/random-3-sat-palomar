module
public import TrackGrams.Reference
import all TrackGrams.Reference
public import TrackGrams.Seed
import all TrackGrams.Seed
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def gw (n j : ℕ) := overNat (g n j) (if j=0 then 32 else 16)

def Acc (t : Term) (n j h : ℕ) (a : Box) :=
  a.size=64 ∧ ∀ r < 64, a[r]! = SiteQuadrature.sum h (termAt t n j r)

theorem acc_zero (t : Term) (n j : ℕ) : Acc t n j 0 (Array.replicate 64 zero) := by
  refine ⟨Array.size_replicate,?_⟩
  intro r hr
  rw [get_rep _ hr,sum_zero]

theorem acc_next {t : Term} {n j h : ℕ} {a b : Box} (ha : Acc t n j h a)
    (hs : b.size=64)
    (step : ∀ r < 64, b[r]! = add a[r]! (termAt t n j r h)) :
    Acc t n j (h+1) b := by
  refine ⟨hs,?_⟩
  intro r hr
  rw [step r hr,ha.2 _ hr,sum_succ]

theorem Data.acc_hit {n j h : ℕ} {a b : Box} (D : Data)
    (hn : n ≤ 18) (hj : j ≤ 64) (hh : h < 256)
    (ha : Acc basisTerm n j h a) (hb : Acc curveTerm n j h b)
    (hit : segments[h]!.l = segments[h]!.u) :
    Acc basisTerm n j (h+1) (a.modify segments[h]!.l (add · (aVal n j (h+1)).re)) ∧
    Acc curveTerm n j (h+1) b := by
  constructor
  · apply acc_next ha (by rw [Array.size_modify,ha.1])
    intro r hr
    rw [get_modify _ _ (by rw [ha.1]; exact hr)]
    simp only [termAt,basisTerm,if_pos hit]
    split
    · rfl
    · rw [add_zero_ok (by rw [ha.2 r hr]; exact (D.partial_valid hn hj hh.le r).1)]
  · apply acc_next hb hb.1
    intro r hr
    simp only [termAt,curveTerm,hit,ne_eq,not_true_eq_false,decide_false,Bool.false_and,
      Bool.false_eq_true,if_false]
    rw [add_zero_ok (by rw [hb.2 r hr]; exact (D.partial_valid hn hj hh.le r).2)]

theorem Data.acc_miss {n j h : ℕ} {a b : Box} (D : Data)
    (hn : n ≤ 18) (hj : j ≤ 64) (hh : h < 256)
    (ha : Acc basisTerm n j h a) (hb : Acc curveTerm n j h b)
    (miss : segments[h]!.l ≠ segments[h]!.u) :
    let p := segments[h]!
    let z := (aVal n j (h+1)).re
    let v := overNat z p.length
    Acc basisTerm n j (h+1) ((a.modify p.l (add · (scale v p.fromLeft))).modify p.u
      (add · (scale v p.fromRight))) ∧
    Acc curveTerm n j (h+1) (b.modify p.prior (add · (mul (absI z) p.curvature))) := by
  dsimp only
  constructor
  · apply acc_next ha (by rw [Array.size_modify,Array.size_modify,ha.1])
    intro r hr
    rw [get_modify _ _ (by rw [Array.size_modify,ha.1]; exact hr),
      get_modify _ _ (by rw [ha.1]; exact hr)]
    simp only [termAt,basisTerm,if_neg miss]
    by_cases e : segments[h]!.l = r
    · rw [if_neg (by exact fun H => miss (e.trans H.symm)),if_pos e,if_pos e]
    · rw [if_neg e,if_neg e]
      split
      · rfl
      · rw [add_zero_ok (by rw [ha.2 r hr]; exact (D.partial_valid hn hj hh.le r).1)]
  · apply acc_next hb (by rw [Array.size_modify,hb.1])
    intro r hr
    rw [get_modify _ _ (by rw [hb.1]; exact hr)]
    simp only [termAt,curveTerm,decide_eq_true miss,Bool.true_and,decide_eq_true_eq]
    split
    · rfl
    · rw [add_zero_ok (by rw [hb.2 r hr]; exact (D.partial_valid hn hj hh.le r).2)]

def WAt (n j h : ℕ) (a : Box) :=
  a.size = rankAt h ∧ ∀ r < rankAt h, a[r]! = w n j r

theorem w_push {n j h : ℕ} {a : Box} (H : WAt n j h a)
    (R : rankAt (h+1)=rankAt h+1) :
    WAt n j (h+1) (a.push (w n j (rankAt h))) := by
  refine ⟨by rw [Array.size_push,H.1,R],?_⟩
  intro i hi
  by_cases lt : i < rankAt h
  · rw [get_push_lt _ (by rw [H.1]; exact lt),H.2 i lt]
  have e : i=rankAt h := by omega
  subst i
  rw [← H.1,get_push_eq]

theorem Data.w_hit {n j h : ℕ} {special : Box} (D : Data)
    (hs : HarmAt 256 special) (hh : h < 256) (hit : segments[h]!.l = segments[h]!.u) :
    (if j=0 && n=0 then special[segments[h]!.l]! else
      mul (gw n j) (scale (aVal n j (h+1)).re (h+1))) = w n j (rankAt h) := by
  obtain ⟨L,lt,K,_⟩ := D.hits hh hit
  rw [← L,w_eq K hh,hs.2 _ (by simpa only [show rankAt 256=64 by decide] using lt),K,Nat.add_sub_cancel]
  rfl

structure Low (n j : ℕ) (high : Box) (h : ℕ) (s : CellState) : Prop where
  z : s.fst = aVal n j h
  basis : Acc basisTerm n j h s.snd.fst
  curve : Acc curveTerm n j h s.snd.snd.fst
  band : s.snd.snd.snd.fst = high
  weights : WAt n j h s.snd.snd.snd.snd

theorem Data.low_progress {n j : ℕ} {special : Box} (D : Data)
    (hs : HarmAt 256 special) (hn : n ≤ 18) (hj : j ≤ 64) (high : Box) :
    Low n j high 256 (cell 64 segments special (gw n j) n j 64 high) := by
  rw [cell,D.seg_size,if_pos hj]
  apply continuing
  · exact ⟨rfl,acc_zero _ _ _,acc_zero _ _ _,rfl,rfl,by rw [show rankAt 0=0 by decide]; simp⟩
  intro h hh s P
  simp only [cellStep,P.z,←aVal.eq_2,if_pos hj]
  by_cases hit : segments[h]!.l = segments[h]!.u
  · obtain ⟨A,C⟩ := D.acc_hit hn hj hh P.basis P.curve hit
    rw [if_pos hit,D.w_hit hs hh hit]
    exact ⟨_,rfl,rfl,A,C,P.band,w_push P.weights (D.hits hh hit).2.2.2⟩
  · obtain ⟨A,C⟩ := D.acc_miss hn hj hh P.basis P.curve hit
    rw [if_neg hit]
    exact ⟨_,rfl,rfl,A,C,P.band,by simpa only [WAt,(D.misses hh hit).1] using P.weights⟩

theorem Data.low_end {n j : ℕ} {special : Box} (D : Data)
    (hs : HarmAt 256 special) (hn : n ≤ 18) (hj : j ≤ 64) (high : Box) :
    cell 64 segments special (gw n j) n j 64 high =
      ⟨aVal n j 256,(node n j).coeff,(node n j).curv,high,(node n j).weights⟩ := by
  have P := D.low_progress hs hn hj high
  generalize cell 64 segments special (gw n j) n j 64 high = s at P ⊢
  rcases s with ⟨z,a,b,t,u⟩
  obtain ⟨Z,A,B,T,U⟩ := P
  change z = _ at Z
  change t=high at T
  have Qa : a=(node n j).coeff := by
    refine arr_eq (A.1.trans (by simp [node])) ?_
    intro r hr
    have H := hr.trans_eq A.1
    exact (A.2 r H).trans (ref_coeff _ _ r H).symm
  have Qb : b=(node n j).curv := by
    refine arr_eq (B.1.trans (by simp [node])) ?_
    intro r hr
    have H := hr.trans_eq B.1
    exact (B.2 r H).trans (ref_curv _ _ r H).symm
  have Qu : u=(node n j).weights := by
    refine arr_eq (U.1.trans (by simp [node,show rankAt 256=64 by decide])) ?_
    intro r hr
    have H := hr.trans_eq U.1
    exact (U.2 r H).trans (ref_weight _ _ r (by simpa only [show rankAt 256=64 by decide] using H)).symm
  rw [Z,Qa,Qb,T,Qu]

end TrackGrams
