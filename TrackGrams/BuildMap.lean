module
public import TrackGrams.Pack
import all TrackGrams.Pack
public import TrackGrams.Bounds
import all TrackGrams.Bounds
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.Global.PackedMap SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open private SPA.Global.packAux from GlobalAudit.Packed

abbrev ColState := MProd (Option (Option PackedMap)) (MProd (Array ℤ) (MProd ℤ (MProd ℤ ℤ)))
abbrev MapState := MProd (Option (Option PackedMap)) (MProd ℤ (MProd (Array ℕ) (MProd ℕ (Array ℤ))))

def colInit (rows : ℕ) (err : ℤ) : ColState := ⟨none,Array.mkEmpty rows,0,err,0⟩

def colStep (f : ℕ → I) (i : ℕ) (s : ColState) : Id (ForInStep ColState) :=
  let v := f i
  if !ok v then .done ⟨some none,s.snd⟩ else
    let g := toGrid v
    let c := grMid g
    .yield ⟨none,s.snd.fst.push c,min s.snd.snd.fst c,
      max s.snd.snd.snd.fst (grRadius g),max s.snd.snd.snd.snd c⟩

def column (rows : ℕ) (f : ℕ → I) (err : ℤ) : ColState :=
  forIn (m:=Id) [:rows] (colInit rows err) (colStep f)

def mapInit (cols : ℕ) : MapState := ⟨none,0,Array.mkEmpty cols,0,Array.mkEmpty cols⟩

def packedCol (rows : ℕ) (a : Array ℤ) (bottom : ℤ) : ℕ :=
  SPA.Global.packAux a bottom 0 rows (rows.log2-3)

def mapStep (rows : ℕ) (f : ℕ → ℕ → I) (j : ℕ) (s : MapState) : Id (ForInStep MapState) :=
  let r := column rows (f j) s.snd.fst
  match r.snd with
  | ⟨a,bottom,err,top⟩ =>
    match r.fst with
    | none => .yield ⟨none,err,s.snd.snd.fst.push (packedCol rows a bottom),
        s.snd.snd.snd.fst+(top-bottom).toNat,s.snd.snd.snd.snd.push bottom⟩
    | some z => .done ⟨some z,err,s.snd.snd⟩

def buildRows (rows cols : ℕ) (f : ℕ → ℕ → I) : MapState :=
  forIn (m:=Id) [:cols] (mapInit cols) (mapStep rows f)

def finish (rows : ℕ) (s : MapState) : Option PackedMap :=
  match s.snd with
  | ⟨err,packed,ranges,shifts⟩ =>
    match s.fst with
    | none => some ⟨rows,packed,shifts,ranges,err⟩
    | some z => z

theorem build_repr {rows cols : ℕ} (f : ℕ → ℕ → I) (hr : 0 < rows) (hc : 0 < cols) :
    buildMap rows cols f = finish rows (buildRows rows cols f) := by
  unfold buildMap
  have hn : (rows == 0 || cols == 0) = false := by simp [Nat.ne_of_gt hr,Nat.ne_of_gt hc]
  rw [hn]
  rfl


/-- Partial column invariant. Each stored midpoint is in the running span and each
radius is bounded by the running maximum. -/
structure GoodCol (f : ℕ → I) (err : ℤ) (i : ℕ)
    (a : Array ℤ) (bot e top : ℤ) : Prop where
  size : a.size = i
  err_mono : err ≤ e
  bot_ge : -maxMid ≤ bot
  top_le : top ≤ maxMid
  row : ∀ r < i, a[r]! = grMid (toGrid (f r)) ∧ bot ≤ a[r]! ∧ a[r]! ≤ top ∧
    grRadius (toGrid (f r)) ≤ e

theorem col_good {rows : ℕ} {f : ℕ → I} (h : ∀ i < rows, Within (f i) maxCoeff) (err : ℤ) :
    ∃ a bot e top, column rows f err = ⟨none,a,bot,e,top⟩ ∧ GoodCol f err rows a bot e top := by
  let P (i : ℕ) (s : ColState) := ∃ a bot e top, s = ⟨none,a,bot,e,top⟩ ∧
    GoodCol f err i a bot e top
  change P rows _
  apply continuing
  · exact ⟨Array.mkEmpty rows,0,err,0,rfl,rfl,le_rfl,neg_nonpos.mpr maxMid_nonneg,
      maxMid_nonneg,by simp⟩
  intro i hi s hs
  obtain ⟨a,b,e,t,rfl,C⟩ := hs
  let g := toGrid (f i)
  let c := grMid g
  let b' := min b c
  let e' := max e (grRadius g)
  let t' := max t c
  refine ⟨⟨none,a.push c,b',e',t'⟩,?_,_,_,_,_,rfl,?_⟩
  · simp only [colStep,(h i hi).1,Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have B := grid_midbound (h i hi)
  refine ⟨by rw [Array.size_push,C.size], C.err_mono.trans (le_max_left _ _),
    le_min C.bot_ge B.1,max_le C.top_le B.2,?_⟩
  intro r hr
  by_cases lt : r < i
  · rw [get_push_lt _ (C.size.symm ▸ lt)]
    obtain ⟨he,hb,ht,he'⟩ := C.row r lt
    exact ⟨he,(min_le_left _ _).trans hb,ht.trans (le_max_left _ _),he'.trans (le_max_left _ _)⟩
  · have eq : r=i := by omega
    subst r
    rw [show (a.push c)[i]! = c by rw [← C.size,get_push_eq]]
    exact ⟨rfl,min_le_right _ _,le_max_right _ _,le_max_right _ _⟩

theorem col_packed {f : ℕ → I} {err : ℤ} {rows : ℕ} {a : Array ℤ} {bot e top : ℤ}
    (c : GoodCol f err rows a bot e top) :
    packedCol rows a bot < 1 <<< (laneBits*rows) ∧
    ∀ i < rows, pieces (packedCol rows a bot) i ≤ (top-bot).toNat ∧
      (pieces (packedCol rows a bot) i : ℤ) + bot = grMid (toGrid (f i)) := by
  have digits (i : ℕ) (hi : i < rows) : digitAt a bot 0 i < laneBase := by
    obtain ⟨_,L,H,_⟩ := c.row i hi
    have := c.bot_ge
    have := c.top_le
    have := maxMid_range
    simp only [digitAt,Nat.zero_add]
    omega
  rw [packedCol,pack_eq]
  refine ⟨?_,?_⟩
  · rw [Nat.shiftLeft_eq,one_mul,pow_mul]
    exact encode_lt _ digits
  intro i hi
  rw [pieces_encode _ digits i hi]
  obtain ⟨he,L,H,_⟩ := c.row i hi
  simp only [digitAt,Nat.zero_add]
  omega

def peak (rows p : ℕ) := (List.range rows).foldl (fun v i => max v (pieces p i)) 0

theorem peak_le {rows p b : ℕ} (h : ∀ i < rows, pieces p i ≤ b) : peak rows p ≤ b := by
  have aux (l : List ℕ) (g : ∀ i ∈ l, pieces p i ≤ b) (a : ℕ) (ab : a ≤ b) :
      l.foldl (fun v i => max v (pieces p i)) a ≤ b := by
    induction l generalizing a with
    | nil => exact ab
    | cons i l ih =>
      rw [List.foldl_cons]
      exact ih (fun j hj => g j (List.mem_cons_of_mem _ hj)) _
        (max_le ab (g i (List.mem_cons_self ..)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) 0 (Nat.zero_le _)

structure GoodMap (rows : ℕ) (f : ℕ → ℕ → I) (j : ℕ)
    (e : ℤ) (ps : Array ℕ) (s : ℕ) (bs : Array ℤ) : Prop where
  size_p : ps.size=j
  size_b : bs.size=j
  col : ∀ u < j, ps[u]! < 1 <<< (laneBits*rows) ∧ ∀ i < rows,
    (pieces ps[u]! i : ℤ) + bs[u]! = grMid (toGrid (f u i)) ∧ grRadius (toGrid (f u i)) ≤ e
  ranges : ((List.range j).map (fun u => peak rows ps[u]!)).sum ≤ s

theorem map_good {rows cols : ℕ} {f : ℕ → ℕ → I}
    (h : ∀ j < cols, ∀ i < rows, Within (f j i) maxCoeff) :
    ∃ e ps s bs, buildRows rows cols f = ⟨none,e,ps,s,bs⟩ ∧ GoodMap rows f cols e ps s bs := by
  let P (j : ℕ) (a : MapState) := ∃ e ps s bs, a = ⟨none,e,ps,s,bs⟩ ∧ GoodMap rows f j e ps s bs
  change P cols _
  apply continuing
  · exact ⟨0,Array.mkEmpty cols,0,Array.mkEmpty cols,rfl,rfl,rfl,by simp,by simp⟩
  intro j hj a ha
  obtain ⟨e,ps,s,bs,rfl,M⟩ := ha
  obtain ⟨a,b,e',t,H,C⟩ := col_good (h j hj) e
  let p := packedCol rows a b
  let v := (t-b).toNat
  refine ⟨⟨none,e',ps.push p,s+v,bs.push b⟩,?_,_,_,_,_,rfl,?_⟩
  · simp only [mapStep,H]
    rfl
  have cp := col_packed C
  have q : (ps.push p)[j]! = p := by rw [← M.size_p,get_push_eq]
  refine ⟨by rw [Array.size_push,M.size_p],by rw [Array.size_push,M.size_b],?_,?_⟩
  · intro u hu
    by_cases lt : u < j
    · rw [get_push_lt _ (M.size_p.symm ▸ lt),get_push_lt _ (M.size_b.symm ▸ lt)]
      exact ⟨(M.col u lt).1,fun i hi => ⟨((M.col u lt).2 i hi).1,
        ((M.col u lt).2 i hi).2.trans C.err_mono⟩⟩
    · have eq : u=j := by omega
      subst u
      rw [q,show (bs.push b)[j]! = b by rw [← M.size_b,get_push_eq]]
      exact ⟨cp.1,fun i hi => ⟨(cp.2 i hi).2,(C.row i hi).2.2.2⟩⟩
  · have eq : (List.range j).map (fun u => peak rows (ps.push p)[u]!) =
        (List.range j).map (fun u => peak rows ps[u]!) := by
      apply List.map_congr_left
      intro u hu
      rw [get_push_lt _ (M.size_p.symm ▸ List.mem_range.mp hu)]
    rw [List.range_succ,List.map_append,List.sum_append,eq,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,q]
    exact Nat.add_le_add M.ranges (peak_le (fun i hi => (cp.2 i hi).1))

theorem build_checked {rows cols : ℕ} {f : ℕ → ℕ → I}
    (hr : 0 < rows) (hc : 0 < cols)
    (h : ∀ j < cols, ∀ i < rows, Within (f j i) maxCoeff) :
    ∃ m, buildMap rows cols f = some m ∧ mapTest m rows cols f = true := by
  obtain ⟨e,ps,s,bs,H,M⟩ := map_good h
  refine ⟨⟨rows,ps,bs,s,e⟩,?_,?_⟩
  · rw [build_repr f hr hc,H]
    rfl
  simp only [mapTest,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨trivial,M.size_p⟩,M.size_b⟩,?_⟩,M.ranges⟩
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have col := M.col j hj'
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨col.1,List.all_eq_true.mpr ?_⟩
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [entryFits,Bool.and_eq_true,decide_eq_true_eq]
  have okv := (h j hj' i hi').1
  exact ⟨okv,grid_midfit okv (col.2 i hi').1 (col.2 i hi').2⟩

end TrackGrams
