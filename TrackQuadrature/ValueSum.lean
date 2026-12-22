module
public import TrackQuadrature.ValueTerm
import all TrackQuadrature.ValueTerm
@[expose] public section


/-! Row reductions preserve all four sums, including the zero on the
unused side of each linear/squared choice. -/
namespace TrackWindowScore
open ThreeSat Packet Enclosure Cascade TrackPower TrackPower.Window
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def sum (n : ℕ) (f : ℕ → Answer) :=
  ((List.range n).map f).foldl Answer.add Answer.zero

def sumBoxes (n : ℕ) (f : ℕ → Value.Term) : Value.Term :=
  ⟨collect n (fun i => (f i).cost),collect n (fun i => (f i).height),
   collect n (fun i => (f i).linear),collect n (fun i => (f i).squared)⟩

private theorem project (proj : Answer → B) (hz : proj Answer.zero=B.zero)
    (ha : ∀ a b,proj (a.add b)=(proj a).add (proj b)) (n : ℕ) (f : ℕ → Answer) :
    (proj (sum n f)).val = collect n (fun i => (proj (f i)).val) := by
  have loop (xs : List ℕ) (s : Answer) :
      (proj ((xs.map f).foldl Answer.add s)).val =
        xs.foldl (fun x i => x+(proj (f i)).val) (proj s).val := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.foldl_cons,ih,List.foldl_cons,ha,B.val_add]
  rw [sum,loop,hz,B.val_zero,collect,← Array.foldl_toList,Array.toList_range]

theorem val_sum (n : ℕ) (f : ℕ → Answer) :
    (sum n f).val=sumBoxes n (fun i => (f i).val) := by
  unfold Answer.val sumBoxes
  rw [project Answer.cost rfl (fun _ _ => rfl),project Answer.height rfl (fun _ _ => rfl),
    project Answer.linear rfl (fun _ _ => rfl),project Answer.squared rfl (fun _ _ => rfl)]

private theorem collect_congr (n : ℕ) {f g : ℕ → Box} (h : ∀ i<n,f i=g i) :
    collect n f=collect n g := by
  have m : (List.range n).map f=(List.range n).map g :=
    List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
  have eq := congrArg (fun l : List Box => l.foldl (· + ·) 0) m
  rw [collect,collect,←Array.foldl_toList,←Array.foldl_toList,Array.toList_range]
  simpa only [List.foldl_map] using eq

private theorem boxes_congr (n : ℕ) {f g : ℕ → Value.Term} (h : ∀ i<n,f i=g i) :
    sumBoxes n f=sumBoxes n g := by
  have lift (proj : Value.Term → Box) :
      collect n (fun i => proj (f i))=collect n (fun i => proj (g i)) :=
    collect_congr n (fun i hi => congrArg proj (h i hi))
  rw [sumBoxes,sumBoxes,lift Value.Term.cost,lift Value.Term.height,
    lift Value.Term.linear,lift Value.Term.squared]

private theorem at_arr {α} [Inhabited α] (n : ℕ) (f : ℕ → α) (j : ℕ) (hj : j<n) :
    Radar.get (Radar.arr n f) j=f j := by
  simp [Radar.get,Radar.arr,Array.getD_eq_getD_getElem?,hj]

def allBoxes (N M : Nodes) (f : ℕ → ℕ → Value.Term) :=
  sumBoxes N.size (fun i => sumBoxes M.size (f i))

theorem combine_eq (N M : Nodes) (P : Prior.PriorTable) (G : Limit.Grid)
    (b : Band) (Y : Limit.Inputs) :
    Value.combine N M P G b Y=allBoxes N M (Value.row N M P G b Y) := by
  let a := Value.terms N M P G b Y
  let atTerm := fun i j => Radar.get (Radar.get a i) j
  change allBoxes N M atTerm=_
  apply boxes_congr
  intro i hi
  apply boxes_congr
  intro j hj
  simp only [atTerm,a,Value.terms]
  rw [at_arr _ _ i hi,at_arr _ _ j hj]

noncomputable def beginRow (b : Band) (x v g u : Mat) (i : ℕ) :=
  sum 91 (cell b x v g u i)

noncomputable def rows (b : Band) (x v g u : Mat) (is : List ℕ) :=
  is.map (beginRow b x v g u)

def evalRow (f : Eval) (b : Band) (x v g u : Mat) (i : ℕ) (ss : List Frame) :=
  let work := (List.range 91).zipWith (fun j s => run f b s (x i j) (v i j) (g i j) (u i j)) ss
  work.foldl Answer.add Answer.zero

theorem row_ok (f : Eval) (hf : term=f) (b : Band) (x v g u : Mat) (i : ℕ)
    (ss : List Frame) (hs : frames i=ss) (result : Answer)
    (h : evalRow f b x v g u i ss=result) :
    beginRow b x v g u i=result := by
  subst f
  subst ss
  rw [←h,beginRow,sum,evalRow]
  apply congrArg (fun l : List Answer => l.foldl Answer.add Answer.zero)
  apply List.ext_getElem
  · simp [frames]
  · intro j hj hj'
    simp only [cell,frames,List.getElem_map,List.getElem_zipWith]

theorem rows_cons (b : Band) (x v g u : Mat) (i : ℕ) (is : List ℕ)
    (a : Answer) (as : List Answer) (h : beginRow b x v g u i=a)
    (tail : rows b x v g u is=as) : rows b x v g u (i::is)=a::as := by
  unfold rows at *
  rw [List.map_cons,h,tail]

noncomputable def Table (b : Band) (x v g u : Mat) (as : List Answer) :=
  rows b x v g u (List.range 166)=as

theorem summary (b : Band) {G : Limit.Grid} {Y : Limit.Inputs}
    {x v g u : Mat} (hg : GridOK G x v g) (hy : DualOK Y u)
    {as : List Answer} (h : Table b x v g u as) :
    Value.combine left right ThreeSat.Window.Seed.initial G b Y =
       (as.foldl Answer.add Answer.zero).val := by
  rw [combine_eq]
  unfold Table rows at h
  subst as
  unfold allBoxes
  have hl : left.size=166 := by decide +kernel
  have hr : right.size=91 := by decide +kernel
  rw [hl,hr]
  change _=(sum 166 (beginRow b x v g u)).val
  rw [val_sum]
  apply boxes_congr
  intro i hi
  rw [beginRow,val_sum]
  apply boxes_congr
  intro j hj
  exact (cell_ok b hg hy i j hi hj).symm

#print axioms TrackWindowScore.summary
end TrackWindowScore
