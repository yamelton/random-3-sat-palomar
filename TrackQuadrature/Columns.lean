module
public import TrackQuadrature.Phase
import all TrackQuadrature.Phase
public import TrackQuadrature.Damp
import all TrackQuadrature.Damp
@[expose] public section


/-! Replace the nested array updates by one dot product per frequency.
The summands and the iteration order of the audited loops are preserved. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open SiteQuadrature

def foldI (n : ℕ) (f : ℕ → I) (z : I) := (List.range n).foldl (fun s i => add s (f i)) z

theorem foldI_succ (n : ℕ) (f : ℕ → I) (z : I) :
    foldI (n+1) f z = add (foldI n f z) (f n) := by
  simp [foldI,List.range_succ]

theorem sum_eq (n : ℕ) (f : ℕ → I) : sum n f = foldI n f zero := by
  let P (k : ℕ) (z : I) := z = foldI k f zero
  have go (k : ℕ) (_ : k<n) (z : I) (h : P k z) : P (k+1) (add z (f k)) := by
    unfold P
    rw [foldI_succ,show z = foldI k f zero from h]
  exact bounded_range n P _ zero rfl go

def A.total (xs : List A) := xs.foldl A.plus A.z

theorem total_ok {n : ℕ} {f : ℕ → I} {xs : List A} (len : xs.length=n)
    (h : ∀ i<n,A.R xs[i]! (f i)) : A.R (A.total xs) (foldI n f zero) := by
  suffices hh : ∀ a z, A.R a z → A.R (xs.foldl A.plus a) (foldI n f z) from hh _ _ A.R.z
  induction xs generalizing n f with
  | nil =>
    subst n
    exact fun _ _ h => h
  | cons x xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      intro a z ha
      have hh := h 0 (Nat.succ_pos n)
      rw [foldI,List.range_succ_eq_map,List.foldl_cons,List.foldl_cons,List.foldl_map]
      apply ih (n:=n) (f:=fun i => f (i+1)) (by simpa using len) _ _ _ (ha.plus hh)
      intro i hi
      simpa only [List.getElem!_cons_succ] using h (i+1) (by omega)

theorem sum_ok {n : ℕ} {f : ℕ → I} {xs : List A} (len : xs.length=n)
    (h : ∀ i<n,A.R xs[i]! (f i)) : A.R (A.total xs) (sum n f) := by
  rw [sum_eq]
  exact total_ok len h

private def pass (N : ℕ) (a : Array I) (f : ℕ → I) : Array I :=
  forIn (m:=Id) [:N] a fun j s => .yield (s.modify j (add · (f j)))

private theorem pass_at (N : ℕ) (a : Array I) (size : a.size=N) (f : ℕ → I) :
    (pass N a f).size=N ∧ ∀ j<N,(pass N a f)[j]! = add a[j]! (f j) := by
  let P (i : ℕ) (out : Array I) :=
    out.size=N ∧ ∀ j<N, out[j]! = if j < i then add a[j]! (f j) else a[j]!
  have go (i : ℕ) (_ : i<N) (b : Array I) (p : P i b) : P (i+1) (b.modify i (add · (f i))) := by
    refine ⟨by simp [p.1],?_⟩
    intro j hj
    have index : j<b.size := by simpa [p.1] using hj
    have ix : j<(b.modify i (add · (f i))).size := by simpa using index
    rw [getElem!_pos _ j ix,Array.getElem_modify ix,←getElem!_pos b j index,p.2 j hj]
    by_cases eqn : i=j
    · subst i; simp
    · simp [eqn,show (j < i+1) ↔ j < i by omega]
  have h : P N (pass N a f) := bounded_range N P _ a ⟨size,by simp⟩ go
  exact ⟨h.1,fun j hj => by simpa [hj] using h.2 j hj⟩

def contribution (ms : Array Mark) (n i j : ℕ) :=
  mul (masses ms n)[i]! ms[i]!.cosines[j]!

theorem columns_eq (ms : Array Mark) (n : ℕ) :
    (columns ms n).size=1025 ∧ ∀ j<1025,
      (columns ms n)[j]! = foldI ms.size (fun i => contribution ms n i j) zero := by
  let P (i : ℕ) (a : Array I) := a.size=1025 ∧ ∀ j<1025,
    a[j]! = foldI i (fun d => contribution ms n d j) zero
  have init : P 0 (Array.replicate 1025 zero) := by
    refine ⟨by simp,?_⟩
    intro j hj
    simp [getElem!_pos,Array.size_replicate,hj,foldI]
  have go (i : ℕ) (_ : i< ms.size) (a : Array I) (p : P i a) :
      P (i+1) (pass 1025 a (contribution ms n i)) := by
    obtain ⟨size,entry⟩ := pass_at _ _ p.1 (contribution ms n i)
    refine ⟨size,?_⟩
    intro j hj
    rw [entry j hj,p.2 j hj,foldI_succ]
  exact bounded_range ms.size P _ _ init go

def mag (a : M) : ℕ → B
  | 0 => a.mass
  | n+1 => (mag a n).times a.root
def amplitudes (l : List M) (n : ℕ) := l.map fun a => mag a n
def angles (l : List M) (j : ℕ) := l.map (angle j)
def dot (m : List B) (v : List A) := A.total (m.zipWith A.mass v)

theorem mass_size (ms : Array Mark) (n : ℕ) : (masses ms n).size=ms.size := by
  induction n with
  | zero => simp [masses]
  | succ _ ih => simp [masses,ih]

theorem mag_ok {ms : Array Mark} {i : ℕ} (hi : i< ms.size) {a : M}
    (h : M.R a ms[i]!) (n : ℕ) : B.R (mag a n) (masses ms n)[i]! := by
  induction n with
  | zero =>
    have e : (masses ms 0)[i]! = ms[i]!.weight := by
      simp [masses,getElem!_pos,hi]
    rw [e]
    exact h.mass
  | succ n ih =>
    have lt : i < (masses ms n).size := by rwa [mass_size]
    have e : (masses ms (n+1))[i]! = mul (masses ms n)[i]! ms[i]!.root := by
      simp [masses,getElem!_pos,lt]
    rw [e]
    exact ih.times h.root

theorem dot_ok {l : List M} {ms : Array Mark} (h : List.Forall₂ M.R l ms.toList)
    (n j : ℕ) (hj : j<1025) :
    A.R (dot (amplitudes l n) (angles l j)) (columns ms n)[j]! := by
  rw [(columns_eq ms n).2 j hj]
  have sz : l.length=ms.size := by simpa using h.length_eq
  apply total_ok (by simp [amplitudes,angles,sz])
  intro i hi
  have ix : i<l.length := by omega
  have item := rel_get h i ix
  have me : ms.toList[i]! = ms[i]! := by simp [getElem!_pos,hi]
  rw [me] at item
  unfold amplitudes angles
  rw [getElem!_pos _ i (by simp [ix]),List.getElem_zipWith,List.getElem_map,List.getElem_map,
    ←getElem!_pos l i ix]
  exact A.R.mass (mag_ok hi item n) (angle_ok item j hj)

end TrackQuadrature
