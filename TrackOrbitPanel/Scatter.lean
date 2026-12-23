module
public import TrackOrbitPanel.Linear
import all TrackOrbitPanel.Linear
public import TrackOrbitPanel.Tail
import all TrackOrbitPanel.Tail
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackGrams (PackedRow aVal termAt)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Pair where
  a : R
  c : R

def scatter (s : Seg) (x : R) : Pair :=
  bif Nat.beq s.l s.u then ⟨x.atIndex s.l,R.zero⟩
  else
    let y := x.over s.den
    ⟨((y.scale s.a).atIndex s.l).plus ((y.scale s.b).atIndex s.u),
      (x.abs.mul s.c).atIndex s.p⟩

private theorem spot_zero (v : I) : rawPlus v zero=v ∧ rawPlus zero v=v := by
  simp [rawPlus,zero,whole]

theorem scatter_ok {s : Seg} (hs : s.Valid) (x : R) :
    Encodes (scatter s x).a (basisTerm s.read x.asI) ∧
    Encodes (scatter s x).c (curveTerm s.read x.asI) := by
  by_cases e : s.l=s.u
  · simp only [scatter,Bool.cond_eq_ite,Nat.beq_eq,if_pos e]
    constructor
    · refine (encode_spot hs.1 x).congr ?_
      intro r _
      simp [basisTerm,spot,Seg.read,e]
    · refine encode_zero.congr ?_
      intro r _
      simp [curveTerm,Seg.read,e]
  · simp only [scatter,Bool.cond_eq_ite,Nat.beq_eq,if_neg e]
    constructor
    · refine (enc_plus (encode_spot hs.1 _) (encode_spot hs.2.1 _)).congr ?_
      intro r _
      simp only [basisTerm,spot,R.scale_eq,R.over_eq,Seg.read]
      erw [if_neg e]
      by_cases hl : s.l=r
      · have hu : s.u≠r := fun h => e (hl.trans h.symm)
        erw [if_pos hl,if_neg hu,(spot_zero _).1,if_pos hl]
      · erw [if_neg hl,(spot_zero _).2,if_neg hl]
        by_cases hu : s.u = r
        · erw [if_pos hu]
        · erw [if_neg hu]
    · refine (encode_spot hs.2.2 _).congr ?_
      intro r _
      simp [curveTerm,spot,Seg.read,e,R.mul_eq,R.abs_eq,decide_eq_true_eq] <;> split_ifs <;> first | rfl | simp_all

def scatterAll (t : Tables) (p : PackedRow) (n : ℕ) : Pair :=
  iter n ⟨R.zero,R.zero⟩ fun h s =>
    let q := scatter (t.seg h) (reAt p h)
    ⟨s.a.plus q.a,s.c.plus q.c⟩

def innerSum (f : TrackGrams.Term) (n j len r : ℕ) :=
  SiteQuadrature.sum len (termAt f n j r)

theorem scatterAll_ok {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {n j len : ℕ} (hn : n<19) (hj : j<65) (hk : len≤256) :
    Encodes (scatterAll b.t (b.rows n j) len).a (innerSum basisTerm n j len) ∧
    Encodes (scatterAll b.t (b.rows n j) len).c (innerSum curveTerm n j len) := by
  have hnn : n≤18 := by omega
  have hjj : j≤64 := by omega
  induction len with
  | zero =>
    refine ⟨encode_zero.congr ?_,encode_zero.congr ?_⟩ <;> intro i hi <;>
      rw [innerSum,TrackGrams.sum_zero]
  | succ h ih =>
    obtain ⟨prevA,prevC⟩ := ih (by omega)
    have ea := reAt_eq hb hn (by omega : j<513) hk
    obtain ⟨hs,he⟩ := hb.t.segs h hk
    obtain ⟨qa,qc⟩ := scatter_ok hs (reAt (b.rows n j) h)
    rw [he,ea] at qa qc
    rw [scatterAll,iter_succ]
    constructor
    · refine (enc_plus prevA qa).congr ?_
      intro r _
      have h₁ := (D.partial_valid hnn hjj (by omega : h≤256) r).1
      have h₂ := (D.term_bounds hnn hjj hk r).1.1
      simp only [innerSum,TrackGrams.sum_succ]
      rw [add,if_pos (Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)]
      rfl
    · refine (enc_plus prevC qc).congr ?_
      intro r _
      have h₁ := (D.partial_valid hnn hjj (by omega : h≤256) r).2
      have h₂ := (D.term_bounds hnn hjj hk r).2.1
      simp only [innerSum,TrackGrams.sum_succ]
      rw [add,if_pos (Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)]
      rfl

end OrbitPanel

