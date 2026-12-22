module
public import TrackGrams.Mode
import all TrackGrams.Mode
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem get_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {a : Array α}
    {i : ℕ} (h : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ _ (by simpa),Array.getElem_map,getElem!_pos a i h]

theorem get_append_left {α : Type} [Inhabited α] {a b : Array α}
    {i : ℕ} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos _ _ (by rw [Array.size_append]; omega),
    Array.getElem_append_left h,getElem!_pos a i h]

theorem get_append_right {α : Type} [Inhabited α] {a b : Array α}
    {i : ℕ} (l : a.size ≤ i) (h : i < a.size+b.size) : (a ++ b)[i]! = b[i-a.size]! := by
  rw [getElem!_pos _ _ (by rw [Array.size_append]; exact h),
    Array.getElem_append_right l,getElem!_pos b (i-a.size) (by omega)]

def flatTables (n : ℕ) :=
  (Array.ofFn (fun k : Fin n => refMode k.val)).flatMap (·.nodes)

theorem flatTables_eq (n : ℕ) : (flatTables n).size=n*65 ∧
    ∀ i < n*65, (flatTables n)[i]! = node (i/65) (i%65) := by
  induction n with
  | zero => simp [flatTables]
  | succ n ih =>
    have E : flatTables (n+1)=flatTables n ++ (refMode n).nodes := by
      unfold flatTables
      rw [Array.ofFn_succ,Array.flatMap_push]
      rfl
    have H : (refMode n).nodes.size=65 := Array.size_ofFn
    rw [E]
    refine ⟨by rw [Array.size_append,ih.1,H]; omega,?_⟩
    intro i hi
    by_cases h : i < n*65
    · rw [get_append_left (by rw [ih.1]; exact h),ih.2 _ h]
    rw [get_append_right (by rw [ih.1]; omega) (by rw [ih.1,H]; omega),ih.1]
    simp only [refMode,get_ofFn _ (by omega : i-n*65<65),Nat.div_eq_of_lt_le (le_of_not_gt h) hi,
      show i%65=i-n*65 by omega]

theorem flatten_eq : refTables.flatMap (·.nodes) = nodes := by
  change flatTables 19 = nodes
  have H := flatTables_eq 19
  refine arr_eq (H.1.trans (by simp [nodes])) ?_
  intro i hi
  have h : i < 1235 := hi.trans_eq H.1
  simp only [nodes,get_ofFn _ h,H.2 _ h]

theorem nodes_size : nodes.size = 1235 := Array.size_ofFn
theorem tables_size : refTables.size = 19 := Array.size_ofFn
theorem table_high (n : ℕ) (hn : n < 19) : refTables[n]!.high = highRow n := by
  simp only [refTables,get_ofFn _ hn,refMode]

theorem all_at {α : Type} [Inhabited α] {a : Array α} {p : α → Bool}
    (h : ∀ i < a.size, p a[i]! = true) : a.all p = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  rw [← getElem!_pos a i hi]
  exact h i hi

theorem tables_guard : (refTables.size=19 && refTables.all fun m => m.nodes.size=65 &&
    m.high.size=64 && m.high.all ok)=true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨tables_size,all_at ?_⟩
  intro n hn
  have H := hn.trans_eq tables_size
  simp only [refTables,get_ofFn _ H,refMode,Array.size_ofFn,Bool.and_eq_true,
    decide_eq_true_eq,eq_self,true_and]
  refine ⟨Array.size_ofFn,all_at ?_⟩
  intro r hr
  exact high_valid _ _ (hr.trans_eq Array.size_ofFn)

theorem nodes_guard : (nodes.size=1235 && nodes.all (fun n => n.weights.size=64 &&
    n.coeff.size=64 && n.curv.size=64 && ok n.tail && n.tail.hi≥0))=true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨nodes_size,all_at ?_⟩
  intro i hi
  have H := hi.trans_eq nodes_size
  rw [nodes,get_ofFn _ H]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have V := tail_valid (i/65) (i%65)
  exact ⟨⟨⟨⟨Array.size_ofFn,Array.size_ofFn⟩,Array.size_ofFn⟩,V.1⟩,V.2⟩

end TrackGrams
