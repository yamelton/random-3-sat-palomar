module
public import TrackQuadrature.Law
import all TrackQuadrature.Law
public import TrackQuadrature.Trig
import all TrackQuadrature.Trig
@[expose] public section


/-! The header contains all quantities independent of density and Fourier
node. Each square-root witness is accompanied by two integer inequalities. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


structure M where
  mass : B
  root : B
  base : C
  deriving Inhabited, Repr, DecidableEq

structure M.R (a : M) (m : Mark) : Prop where
  mass : B.R a.mass m.weight
  root : B.R a.root m.root
  trig : ∃ t : I, Pos t ∧ t.hi ≤ unit ∧ C.R a.base (cisUnit t) ∧ m.cosines = phases (cisUnit t) 1024

def warningMark (p : I × I) : Mark :=
  ⟨p.2,sqrtI (sub one p.1),phases (cisUnit (overNat (logCost p.1) 16)) 1024⟩

theorem makeMarks_repr (xs : Law) : makeMarks xs = (xs.map warningMark).toArray := by
  simp [makeMarks,warningMark]

def roots (l : Points) := l.map fun p => (B.o.minus p.x).root
def mark (two : A) (a : Point) (r : B) : M :=
  ⟨a.w,r,trig ((cost two a.x).over 16)⟩
def markOK (two : A) (a : Point) (r : B) :=
  B.rootOK (B.o.minus a.x) r && Nat.ble ((cost two a.x).over 16).h U

def marksOK (two : A) (xs : Points) (rs : List B) :=
  (xs.length == rs.length) && (xs.zipWith (markOK two) rs).all id

theorem mark_ok {a : Point} {p : I × I} (hp : Point.R a p)
    {r : B} {two : A} (ht : A.R two ln2) (hc : costOK two a.x = true)
    (h : markOK two a r = true) : M.R (mark two a r) (warningMark p) := by
  have v := cost_ok ht hp.1 hc
  simp only [markOK,Bool.and_eq_true,Nat.ble_eq] at h
  simp only [costOK,Bool.and_eq_true,Nat.ble_eq] at hc
  have root := (B.R.o.minus hp.1 (show a.x.h ≤ U by omega)).root h.1
  have t := v.over (show 0<16 by decide)
  refine ⟨hp.2,root,_,t.pos,?_,trig_ok t h.2,rfl⟩
  rw [←t.hi,←castU]
  exact_mod_cast h.2

theorem marks_ok {l : Points} {zs : Law} (h : LawR l zs) {two : A} (ht : A.R two ln2)
    (hc : l.all (fun a => costOK two a.x) = true) {rs : List B} (hr : marksOK two l rs = true) :
    List.Forall₂ M.R (l.zipWith (mark two) rs) (zs.map warningMark) := by
  induction h generalizing rs with
  | nil => simp
  | @cons a p _ _ hp _ ih =>
    cases rs with
    | nil => simp [marksOK] at hr
    | cons r rs =>
      simp only [marksOK,Bool.and_eq_true,List.length_cons,beq_iff_eq,
        Nat.succ.injEq,List.zipWith_cons_cons,List.all_cons,id_eq] at hr
      rw [List.all_cons,Bool.and_eq_true] at hc
      refine .cons (mark_ok hp ht hc.1 hr.2.1) (ih hc.2 ?_)
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hr.1,hr.2.2⟩

structure Header where
  ms : List M
  ey : B
  ey2 : B
  clause : B
  field : B
  deriving Inhabited, Repr, DecidableEq

def makeHeader (two : A) (w c : Points) (rs : List B) : Header :=
  ⟨w.zipWith (mark two) rs,ev w (cost two),ev w (fun x => (cost two x).power 2),
    ev c (cost two), field w⟩

def ready (two : A) (w c : Points) (rs : List B) :=
  w.all (fun p => costOK two p.x) && c.all (fun p => costOK two p.x) && marksOK two w rs

def warns (r : Trial) := products (atoms r) (r.k-1)
def clauses (r : Trial) := products (atoms r) r.k

structure Header.R (h : Header) (r : Trial) : Prop where
  ms : List.Forall₂ M.R h.ms ((warns r).map warningMark)
  ey : B.R h.ey (expectation (warns r) logCost)
  ey2 : B.R h.ey2 (expectation (warns r) fun x => powI (logCost x) 2)
  clause : B.R h.clause (expectation (clauses r) logCost)
  field : ∀ {a : B} {x : I}, B.R a x → B.R (a.times h.field) (fieldCap (warns r) x)

theorem header_ok {two : A} (ht : A.R two ln2) {r : Trial} {w c : Points}
    (hw : LawR w (warns r)) (hc : LawR c (clauses r)) {rs : List B} (h : ready two w c rs = true) :
    Header.R (makeHeader two w c rs) r := by
  simp only [ready,Bool.and_eq_true] at h
  exact ⟨marks_ok hw ht h.1.1 h.2,
    ev_ok hw (fun p hp _ hx => cost_ok ht hx (List.all_eq_true.mp h.1.1 p hp)),
    ev_ok hw (f:=fun a => (cost two a).power 2) (g:=fun x => powI (logCost x) 2)
      (fun p hp _ hx => (cost_ok ht hx (List.all_eq_true.mp h.1.1 p hp)).power 2),
    ev_ok hc (fun p hp _ hx => cost_ok ht hx (List.all_eq_true.mp h.1.2 p hp)),
    fun hx => field_ok hw hx h.1.1⟩

theorem header_direct {two : A} (ht : A.R two ln2) {r : Trial} (hr : 0<r.xden ∧ 0<r.wden)
    (w c : Points) (rs : List B) (hw : expand (sample r) (r.k-1) = w)
    (hc : expand (sample r) r.k = c) (h : ready two w c rs = true) :
    Header.R (makeHeader two w c rs) r := by
  have hw' : LawR w (warns r) := hw ▸ expand_ok (sample_ok hr) _
  have hc' : LawR c (clauses r) := hc ▸ expand_ok (sample_ok hr) _
  exact header_ok ht hw' hc' h

end TrackQuadrature
