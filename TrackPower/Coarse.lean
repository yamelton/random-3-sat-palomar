module
public import TrackPower.Matrix
import all TrackPower.Matrix
@[expose] public section


/-! Transform the sums in the two prior inequalities to list folds over
matching rows and columns. The length and endpoint tests are included
explicitly so there is no reliance on out-of-bounds defaults. -/
namespace TrackPower.Moment
open ThreeSat Packet Enclosure Radar

def Ends.test (e : Ends) := Nat.ble e.l e.h
def Ends.unbox (e : Ends) :=
  B.mk (.pos ((e.l+e.h)/2)) ((e.h-e.l)/2 + 1)

theorem Ends.exact (e : Ends) (h : e.test = true) : e.unbox.val = e.val := by
  rw [Ends.test,Nat.ble_eq] at h
  simp [Ends.unbox, B.val,Ends.val,Box.tie,Int.natCast_sub h]

def weight (m : Mark) := ((lens m).mul (lens m)).mul (bend m)

theorem weight_eq (m : Mark) : (weight m).val = Prior.weight m := by
  simp [weight,Prior.weight,lens,bend,Mark.scale,Mark.factor,prec]

def acc (xs : List B) := xs.foldl B.add B.zero

theorem fold_val (xs : List B) (a : B) :
    (xs.foldl B.add a).val = (xs.map B.val).foldl (· + ·) a.val := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,ih,B.val_add]

theorem acc_eq {n : ℕ} (f : ℕ → Box) (xs : List B) (h : xs.length = n)
    (e : ∀ i, ∀ h : i < xs.length, xs[i].val = f i) :
    (acc xs).val = collect n f := by
  have hh : xs.map B.val = (List.range n).map f := by
    refine List.ext_getElem (by simp [h]) ?_
    intro i hi _
    have hi' : i < xs.length := by simpa using hi
    simp [e i hi']
  rw [acc,fold_val,hh,B.val_zero,collect,← Array.foldl_toList,
    Array.toList_range,List.foldl_map]

def dense (m : ℕ) (p : List Ends) :=
  Nat.beq p.length m && p.all Ends.test

def validTable (n m : ℕ) (p : List Ends) (t : List (List Ends)) :=
  dense m p && Nat.beq t.length n && t.all (dense m)

theorem dense_iff (m : ℕ) (p : List Ends) :
    dense m p = true ↔ p.length = m ∧ ∀ e ∈ p, e.test = true := by
  simp [dense,Nat.beq_eq]

abbrev Axis := List (Mark × Ends)
def axis (M : Nodes) (p : List Ends) : Axis := M.toList.zip p
def massB (u : Axis) := acc (u.map fun v => (weight v.1).mul v.2.unbox)
def innerB (u : Axis) (m : Mark) (s : List Ends) :=
  acc ((u.zip s).map fun v =>
    ((weight m).mul (weight v.1.1)).mul (v.1.2.unbox.sub v.2.unbox))

def allB (N : Nodes) (u : Axis) (t : List (List Ends)) :=
  acc ((N.toList.zip t).map fun v => innerB u v.1 v.2)

theorem materialize_eq (p : List Ends) (i : ℕ) (h : i < p.length) :
    Radar.get (materialize p) i = p[i].val := by
  simp [Radar.get,materialize,Array.getD_eq_getD_getElem?,h]

theorem massB_eq (M : Nodes) (p : List Ends) (t : List (List Ends))
    (h : dense M.size p = true) :
    (massB (axis M p)).val = Prior.mass (restore p t) M := by
  obtain ⟨hl,he⟩ := (dense_iff _ _).mp h
  unfold massB Prior.mass
  apply acc_eq
  · simp [axis,hl]
  intro i hi
  have hi' : i < M.size := by simpa [axis,hl] using hi
  have hp : i < p.length := by omega
  simp only [axis,List.getElem_map,List.getElem_zip,B.val_mul,weight_eq,
    Ends.exact p[i] (he _ (List.getElem_mem hp)),Prior.readAt,restore,↓reduceIte,
    materialize_eq _ i hp]
  simp [Packet.read,Array.getD_eq_getD_getElem?,hi']

theorem innerB_eq (M : Nodes) (p s : List Ends) (hp : dense M.size p = true)
    (hs : dense M.size s = true) (m : Mark) :
    (innerB (axis M p) m s).val =
      collect M.size fun j => Prior.weight m * Prior.weight (read M j) *
        (Radar.get (materialize p) j - Radar.get (materialize s) j) := by
  obtain ⟨hl,he⟩ := (dense_iff _ _).mp hp
  obtain ⟨hl',he'⟩ := (dense_iff _ _).mp hs
  unfold innerB
  apply acc_eq
  · simp [axis,hl,hl']
  intro i hi
  have hi' : i < M.size := by simpa [axis,hl,hl'] using hi
  have h₁ : i < p.length := by omega
  have h₂ : i < s.length := by omega
  simp only [axis,List.getElem_map,List.getElem_zip,B.val_mul,weight_eq,B.val_sub,
    Ends.exact p[i] (he _ (List.getElem_mem h₁)),Ends.exact s[i] (he' _ (List.getElem_mem h₂)),
    materialize_eq _ i h₁,materialize_eq _ i h₂]
  simp [Packet.read,Array.getD_eq_getD_getElem?,hi']

theorem allB_eq (N M : Nodes) (p : List Ends) (t : List (List Ends))
    (h : validTable N.size M.size p t = true) :
    (allB N (axis M p) t).val = Prior.H (restore p t) N M := by
  simp only [validTable,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
  obtain ⟨⟨hp,hl⟩,ht⟩ := h
  unfold allB Prior.H Prior.total
  apply acc_eq
  · simp [hl]
  intro i hi
  have hi' : i < N.size := by simpa [hl] using hi
  have hi'' : i < t.length := by omega
  have ha : Radar.get (restore p t).diag i = materialize t[i] := by
    simp [Radar.get,restore,Array.getD_eq_getD_getElem?,hi'']
  simp only [List.getElem_map,List.getElem_zip,Prior.readAt,ha,↓reduceIte,Bool.false_eq_true]
  have hy := innerB_eq M p t[i] hp (ht _ (List.getElem_mem hi'')) (read N i)
  simpa [Packet.read,Array.getD_eq_getD_getElem?,hi',restore] using hy

end TrackPower.Moment

