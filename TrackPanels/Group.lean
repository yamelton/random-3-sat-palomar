module
public import TrackPanels.Tail
import all TrackPanels.Tail
@[expose] public section


/-! Execute the hull, head and tail loops symbolically and recover the
original panel and positivity tests. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open SurveyPropagation.TrialLaw (panelFaces)
def positiveFirst (k i : ℕ) : Bool :=
  match groupBox k i with | none => false | some b => 0 < b.lower[0]!.lo

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {k i s n : ℕ} {a : Box}

def prefixAt (k : ℕ) (a : Box) (n : ℕ) : Heads :=
  ⟨tab (top k a) n,tab (bottom a) n,total a n⟩

theorem ForGroup.loop (g : ForGroup k i a) :
    forIn (m:=Option) [1:headSize+1] initHeads (headStep (inverseCap k) a) =
      some (prefixAt k a headSize) := by
  let f := fun t => prefixAt k a (t-1)
  have e := run (headStep (inverseCap k) a) f 1 headSize (by
    intro t l r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    have h : j<headSize := by omega
    have q := (g.terms j h).guards g.prof h
    simp only [f,Nat.succ_eq_add_one,Nat.add_sub_cancel,prefixAt,tab_succ,total,
      headStep,← show sample a j = interpolated a segments[j]! from rfl,q,guard,if_true,pure_bind]
    rfl)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa only [Std.Legacy.Range.size,f,show 1+headSize-1=headSize by omega,show 1-1=0 by decide,prefixAt,
    tab_zero,total,initHeads] using! e

theorem last_tab (k : ℕ) (a : Box) :
    (tab (top k a) headSize).back! = last k a := by
  change (tab (top k a) (255+1)).back! = top k a 255
  rw [tab_succ,Array.back!_push]

def output (k s n : ℕ) (a : Box) : MomentBounds :=
  ⟨s+1,s+n,endpoint k s,endpoint k (s+n),tab (bottom a) headSize,tab (top k a) headSize,
    upperPt (tail k a),inverseCap k⟩

theorem ForGroup.finish (g : ForGroup k i a) (v : Valid k)
    (hn : 0<n) (h : s+n≤count k) :
    finishGroup (domains k) s n (prefixAt k a headSize) = some (output k s n a) := by
  have ts := q_valid g.tailBound
  have tn := g.tailNN v
  have eq : overNat (mul (powI (last k a) (k-2))
      (sub (sub (inverseCap k) one) (total a headSize))) 2 = tail k a := rfl
  simp only [finishGroup,prefixAt,domain_get (by omega : s<count k),
    domain_get (by omega : s+n-1<count k),domain,last_tab,
    show s+n-1+1=s+n by omega]
  rw [eq]
  simp only [ts,decide_eq_true tn,Bool.and_self,guard,if_true,pure_bind]
  rfl

theorem ForGroup.result (g : ForGroup k i (accum k s (n-1))) (v : Valid k)
    (hn : 0<n) (h : s+n≤count k) :
    boundsGroup (domains k) s n = some (output k s n (accum k s (n-1))) := by
  have size : s+n≤(domains k).size := by simpa [domains] using h
  have kt : (domains k)[s]!.k=k := by rw [domain_get (by omega : s<count k)]; rfl
  rw [group_eq]
  simp only [decide_eq_true hn,decide_eq_true size,Bool.and_self,guard,if_true,
    runHull hn h,kt,g.loop,pure_bind,Option.bind_eq_bind,Option.bind_some,g.finish v hn h]

theorem ForGroup.tailTest_ok (g : ForGroup k i a) (s n : ℕ) :
    tailTest k (output k s n a) = true := by
  have hm : headMass (output k s n a) = mass a headSize := by
    unfold headMass mass
    apply Finset.sum_congr rfl
    intro j hj
    rw [output,tab_get _ (Finset.mem_range.mp hj)]
  have t := g.tailBound
  have u := q_upper (q_valid t)
  unfold tailTest
  apply decide_eq_true
  rw [hm,output,tab_get _ (by decide : headSize-1<headSize)]
  exact t.2.trans u.2

def base (k i : ℕ) := i/smallStride k*smallStride k
def hull (k i : ℕ) := accum k (base k i) (smallStride k-1)
def block (k i : ℕ) := output k (base k i) (smallStride k) (hull k i)

theorem Valid.indices (v : Valid k) (hi : i<count k) :
    0<smallStride k ∧ base k i+smallStride k≤count k ∧ base k i ≤ i ∧ i<base k i+smallStride k := by
  rcases v.small with rfl|rfl <;> norm_num [count,base,smallStride] at * <;> omega

theorem Valid.forGroup (v : Valid k) (p : Profile) (hi : i<count k) :
    ForGroup k i (hull k i) := by
  obtain ⟨e,h,l,r⟩ := v.indices hi
  obtain ⟨supp,sp⟩ := v.accum (by omega : base k i+(smallStride k-1)<count k)
  exact ⟨p,supp,fun _ hj => matched v p hi supp (sp i l (by omega)) hj⟩

theorem Valid.group (v : Valid k) (p : Profile) (hi : i<count k) :
    groupBox k i = some (block k i) := by
  obtain ⟨e,h,_⟩ := v.indices hi
  rw [groupBox,v.family,Option.bind_eq_bind,Option.bind_some]
  exact (v.forGroup p hi).result v e h

theorem Valid.input (v : Valid k) (p : Profile) (hi : i<count k) :
    panelInputTest k i=true := by
  have g := v.forGroup p hi
  simp only [panelInputTest,v.group p hi,v.prints hi,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨List.all_eq_true.mpr ?_,g.tailTest_ok _ _⟩,q_cap k,q_endpoint _ _,
    q_endpoint _ _,cell_pos _ _⟩
  intro j hj
  have h := List.mem_range.mp hj
  exact (g.terms j h).head p h (tab_get _ h) (tab_get _ h)

theorem Valid.inputs (v : Valid k) (p : Profile) :
    (List.range (count k)).all (panelInputTest k)=true :=
  List.all_eq_true.mpr fun _ h => v.input p (List.mem_range.mp h)

theorem Valid.positive (v : Valid k) (p : Profile) :
    (List.range (count k)).all (TrackPanels.positiveFirst k)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  simp only [TrackPanels.positiveFirst,v.group p h,decide_eq_true_eq]
  rw [block,output,tab_get _ (by decide : 0<headSize)]
  exact (v.forGroup p h).first

#print axioms Valid.positive
#print axioms Valid.inputs
end TrackPanels

