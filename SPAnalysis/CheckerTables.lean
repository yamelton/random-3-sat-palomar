module
public import SPAnalysis.CheckedCellWeights
import all SPAnalysis.CheckedCellWeights
@[expose] public section


noncomputable section
namespace SPA.Global

/-- A successful partial fold has accepted each step along the range. -/
theorem accepted_range {S : Type} (P : ℕ → S → Prop) (step : ℕ → S → Option S)
    (next : ∀ i x y, P i x → step i x=some y → P (i+1) y)
    (b n : ℕ) (s out : S) (start : P b s)
    (ok : forIn (m:=Option) (List.range' b n 1) s (fun i v => (step i v).map ForInStep.yield)=some out) :
    P (b+n) out := by
  induction n generalizing b s with
  | zero => simpa using (by simpa using ok : s=out) ▸ start
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons] at ok
    cases eqn : step b s with
    | none => simp [eqn] at ok
    | some v =>
      simp only [eqn,Option.map_some,Option.bind_some] at ok
      exact (show b+(n+1)=(b+1)+n by omega) ▸ ih (b+1) v (next b s v start eqn) ok

theorem tabulate_success {α : Type} [Inhabited α] (f : ℕ → Option α) (n : ℕ) (out : Array α)
    (ok : tabulateM n f=some out) : out.size=n ∧ ∀ i<n, f i=some out[i]! := by
  let P (j : ℕ) (s : Array α) := s.size=j ∧ ∀ i<j,f i=some s[i]!
  let step (i : ℕ) (s : Array α) := (f i).map s.push
  let body (i : ℕ) (s : Array α) := (step i s).map ForInStep.yield
  have repr : tabulateM n f=forIn (m:=Option) [:n] (Array.mkEmpty n) body := by
    let g (i : ℕ) (s : Array α) := f i >>= fun x => some (ForInStep.yield (s.push x))
    change ((forIn (m:=Option) [:n] (Array.mkEmpty n) g) >>= pure) = _
    have e : g=body := by funext i s; cases eqn : f i <;> simp [g,step,body,eqn]
    rw [e,bind_pure]
  have next (j : ℕ) (s v : Array α) (p : P j s) (h : step j s=some v) : P (j+1) v := by
    obtain ⟨sz,old⟩ := p
    cases e : f j with
    | none => simp [step,e] at h
    | some x =>
      have eqn : s.push x=v := by simpa [step,e] using h
      subst v; refine ⟨by simp [sz],?_⟩; intro i hi
      by_cases lt : i<j
      · have hlt : i<s.size := by omega
        rw [getElem!_pos _ _ (by simp; omega),Array.getElem_push_lt hlt,←getElem!_pos s i hlt]
        exact old i lt
      · have ix : i=s.size := by omega
        rw [ix,getElem!_pos _ _ (by simp),Array.getElem_push_eq,sz]; exact e
  rw [repr,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  have q := accepted_range P step next 0 n (Array.mkEmpty n) out
    ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩ (by simpa [Std.Legacy.Range.size,body] using ok)
  simpa [P] using q

theorem triangle_succ (d : ℕ) : triangle (d+1) 0 = triangle d 0+(d+1) := by
  simp only [triangle,Nat.add_zero]
  rw [show (d+1)*(d+1+1)=d*(d+1)+2*(d+1) by ring]; omega

theorem triangle_index {r c d : ℕ} (rd : r<d) (cr : c≤r) : triangle r c < triangle d 0 := by
  have mono : Monotone (fun j => triangle j 0) := monotone_nat_of_le_succ (fun i => by rw [triangle_succ]; omega)
  have row : triangle r c=triangle r 0+c := by simp [triangle]
  exact lt_of_lt_of_le (by rw [row,triangle_succ]; omega : triangle r c<triangle (r+1) 0) (mono rd)

theorem size_triangle (f : ℕ → ℕ → α) (d : ℕ) : (triangleTable f d).size=triangle d 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [triangleTable,Array.size_append,Array.size_ofFn,ih,triangle_succ]

theorem triangle_lookup [Inhabited α] (f : ℕ → ℕ → α) (d r c : ℕ) (rd : r<d) (cr : c≤r) :
    (triangleTable f d)[triangle r c]! = f r c := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [triangleTable]
    have idx : triangle r c<(triangleTable f d ++ Array.ofFn (fun c : Fin (d+1) => f d c.val)).size := by
      simpa [size_triangle,triangle_succ] using triangle_index rd cr
    rw [getElem!_pos (triangleTable f d ++ Array.ofFn (fun c : Fin (d+1) => f d c.val)) (triangle r c) idx]
    by_cases lt : r<d
    · rw [Array.getElem_append_left (by rw [size_triangle]; exact triangle_index lt cr)]
      rw [←getElem!_pos (triangleTable f d) (triangle r c) (by rw [size_triangle]; exact triangle_index lt cr)]
      exact ih lt
    · have e : r=d := by omega
      subst r
      have jj : triangle d c=triangle d 0+c := by simp [triangle]
      rw [Array.getElem_append_right (by rw [size_triangle,jj]; omega)]
      simp [size_triangle,jj]

end SPA.Global

