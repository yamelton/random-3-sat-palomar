module
public import TrackMidpoint.Words
import all TrackMidpoint.Words
@[expose] public section


/-! Literal rows of unsigned integers and their relation to the original
chart assembly algorithm. Every row includes both coefficient lists. -/
namespace TrackMidpoint
open ThreeSat ThreeSat.Radar

structure Row where
  code : Nat
  wt : Nat
  re : List Nat
  im : List Nat

def Row.key (r : Row) : Weights.Key := (r.code / 4096, ((r.code % 4096 : Nat) : Int)-2048)
def signed (xs : List Nat) := (xs.map (fun v : Nat => (v : Int)-S)).toArray
def Row.decode (r : Row) : Beam := ⟨r.key, r.wt, signed r.re, signed r.im⟩
def pair (both : Bool) (x : Beam) : List Beam := if both then [x, mirror x] else [x]
def beams (both : Bool) (rows : List Row) : List Beam :=
  rows.flatMap (fun r => pair both r.decode)
def chart (both : Bool) (rows : List Row) : Chart := (beams both rows).toArray
def Row.contents (r : Row) := r.code :: r.wt :: (r.re ++ r.im)
def Row.valid (n : Nat) (r : Row) := Nat.beq r.re.length n && Nat.beq r.im.length n
def stride (n : Nat) := 2*(n+1)
def Encoded (n : Nat) (s : String) (rows : List Row) : Prop :=
  ascii s.data = true ∧ words s = rows.flatMap Row.contents ∧ rows.all (Row.valid n) = true

variable {n : Nat} {s : String} {rows : List Row} {r : Row}

theorem lengths (hr : Row.valid n r = true) : r.re.length = n ∧ r.im.length = n := by
  simpa only [Row.valid,Bool.and_eq_true,Nat.beq_eq] using hr

theorem contents_length (hr : Row.valid n r = true) : r.contents.length = stride n := by
  obtain ⟨hra,hrb⟩ := lengths hr
  simp only [Row.contents,List.length_cons,List.length_append,hra,hrb,stride]
  omega

theorem list_length (hv : rows.all (Row.valid n) = true) :
    (rows.flatMap Row.contents).length = stride n * rows.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [List.flatMap_cons,List.length_append,contents_length hv.1,ih hv.2,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem number_rows (h : Encoded n s rows) :
    s.toUTF8.size/(8*(2*n+2)) = rows.length := by
  have he : 2*n+2 = stride n := by unfold stride; omega
  rw [← Nat.div_div_eq_div_mul, ← words_length h.1,h.2.1,list_length h.2.2,he,
    Nat.mul_div_cancel_left _ (by unfold stride; omega)]

theorem indexed (hv : rows.all (Row.valid n) = true) (i j : Nat)
    (hi : i < rows.length) (hj : j < stride n) :
    (rows.flatMap Row.contents)[stride n*i+j]? = rows[i].contents[j]? := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    have hr := contents_length hv.1
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (hr ▸ hj)]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by omega),hr,
        show stride n*i+stride n+j-stride n = stride n*i+j by omega,ih hv.2 i
          (Nat.lt_of_succ_lt_succ hi)]
      rfl

theorem indexed_word (h : Encoded n s rows) (i j : Nat)
    (hi : i < rows.length) (hj : j < stride n) :
    some (takeBits s.toUTF8 (8*(stride n*i+j)) 8 0) = rows[i].contents[j]? := by
  rw [← words_get h.1, h.2.1, indexed h.2.2 i j hi hj]
  rw [h.2.1,list_length h.2.2]
  have hu := Nat.mul_le_mul_left (stride n) hi
  rw [Nat.mul_succ] at hu
  omega

theorem signed_eq (f : Nat → Nat) (xs : List Nat) (hl : xs.length = n)
    (h : ∀ i, i < n → some (f i) = xs[i]?) :
    Linear.tab n (fun i => (f i : Int)-S) = signed xs := by
  apply Array.ext (by simp [Linear.tab,signed,hl])
  intro i hi _
  have hin : i < n := by simpa [Linear.tab] using hi
  have he := h i hin
  rw [List.getElem?_eq_getElem (hl ▸ hin),Option.some.injEq] at he
  unfold Linear.tab signed
  erw [Array.getElem_ofFn,List.getElem_toArray,List.getElem_map]
  simp only [he]

theorem read_row (h : Encoded n s rows) (i : Nat) (hi : i < rows.length) :
    readRow n s.toUTF8 i = rows[i].decode := by
  let r := rows[i]
  let v (k : Nat) := takeBits s.toUTF8 (8*(stride n*i+k)) 8 0
  have hv : ∀ j, j < stride n → some (v j) = r.contents[j]? := fun j => indexed_word h i j hi
  have hz : v 0 = r.code := Option.some.inj (hv 0 (by unfold stride; omega))
  have ho : v 1 = r.wt := Option.some.inj (hv 1 (by unfold stride; omega))
  have hr := List.all_eq_true.mp h.2.2 r (List.getElem_mem hi)
  obtain ⟨hre,him⟩ := lengths hr
  have real : Linear.tab n (fun j => (v (2+j) : Int)-S) = signed r.re := by
    apply signed_eq (fun j => v (2+j)) _ hre
    intro j hj
    rw [hv (2+j) (by unfold stride; omega), Row.contents, Nat.add_comm,
      List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_append_left (by omega)]
  have imag : Linear.tab n (fun j => (v (2+n+j) : Int)-S) = signed r.im := by
    apply signed_eq (fun j => v (2+n+j)) _ him
    intro j hj
    rw [hv (2+n+j) (by unfold stride; omega), Row.contents,
      show 2+n+j = n+j+2 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),hre,Nat.add_sub_cancel_left]
  change Beam.mk (v 0/4096,((v 0%4096:Nat):Int)-2048) (v 1)
    (Linear.tab n fun j => (v (2+j):Int)-S)
    (Linear.tab n fun j => (v (2+n+j):Int)-S) = r.decode
  rw [hz,ho,real,imag]
  rfl

theorem read_all (h : Encoded n s rows) :
    (List.range (s.toUTF8.size/(8*(2*n+2)))).map (readRow n s.toUTF8) =
      rows.map Row.decode := by
  rw [number_rows h]
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map,List.getElem_range,List.getElem_map]
  exact read_row h _ _

def addBeam (both : Bool) (A : Chart) (p : Beam) :=
  if both then (A.push p).push (mirror p) else A.push p

theorem addBeams (both : Bool) (A : Chart) (xs : List Beam) :
    (xs.foldl (addBeam both) A).toList = A.toList ++ xs.flatMap (pair both) := by
  induction xs generalizing A with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons]
    cases both <;> simp [addBeam,pair]

def addString (n : Nat) (both : Bool) (A : Chart) (s : String) :=
  (Array.range (s.toUTF8.size/(8*(2*n+2)))).foldl
    (fun z i => addBeam both z (readRow n s.toUTF8 i)) A

theorem addRows (both : Bool) (A : Chart) (h : Encoded n s rows) :
    (addString n both A s).toList = A.toList ++ beams both rows := by
  rw [addString,← Array.foldl_toList,Array.toList_range,
    ← List.foldl_map (g := addBeam both) (f := readRow n s.toUTF8),
    read_all h,addBeams,List.flatMap_map]
  rfl

inductive Blocks (n : Nat) : List String → List (List Row) → Prop where
  | nil : Blocks n [] []
  | cons {s : String} {rows : List Row} {ss : List String} {rest : List (List Row)} :
      Encoded n s rows → Blocks n ss rest → Blocks n (s::ss) (rows::rest)

theorem assemble_fold (both : Bool) (A : Chart)
    {ss : List String} {rest : List (List Row)} (h : Blocks n ss rest) :
    (ss.foldl (addString n both) A).toList = A.toList ++ beams both rest.flatten := by
  induction h generalizing A with
  | nil => simp [beams]
  | cons h _ ih =>
    rw [List.foldl_cons,ih,addRows both A h,List.flatten_cons]
    simp only [beams,List.flatMap_append,List.append_assoc]

theorem assemble_eq (both : Bool) (ss : Array String) (rest : List (List Row))
    (h : Blocks n ss.toList rest) : assemble n both ss = chart both rest.flatten := by
  apply Array.toList_inj.mp
  change (ss.foldl (addString n both) #[]).toList = (beams both rest.flatten).toArray.toList
  rw [← Array.foldl_toList,assemble_fold _ _ h,List.toList_toArray]
  rfl

end TrackMidpoint
