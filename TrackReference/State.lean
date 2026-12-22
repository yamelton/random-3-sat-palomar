module
public import TrackReference.Debt
import all TrackReference.Debt
@[expose] public section


namespace TrackReference.Packed
open ThreeSat ThreeSat.Reference ThreeSat.Propagation
set_option maxHeartbeats 95000
set_option maxRecDepth 8192

structure Data where
  current : V
  acc : V
  error : ℤ
  budget : ℤ

def agrees (x : Vec) (v : V) := ∀ j < N, read x j = val v j

structure Ready (R : M) (rows d : V) : Prop where
  shapeOK : shape R = true
  rowsOK : rows = rowPacks R
  debtsOK : d = debtData R

structure Represents (R : M) (n : ℕ) (s : Data) : Prop where
  current : agrees ((planOf R).run n).current s.current
  acc : agrees ((planOf R).run n).acc s.acc
  len : s.acc.length = N
  error : ((planOf R).run n).error = s.error
  budget : ((planOf R).run n).budget = s.budget

def initial : Data :=
  ⟨scale :: List.replicate (N-1) 0, List.replicate N 0,0,0⟩

theorem initial_ok (R : M) : Represents R 0 initial := by
  refine ⟨?_,?_,List.length_replicate,rfl,rfl⟩
  · intro j hj
    change read #[scale] j = val (scale :: List.replicate (N-1) 0) j
    cases j with
    | zero => rfl
    | succ j =>
      have : j < N-1 := by omega
      simp [ThreeSat.Propagation.read,val,this]
  · intro j hj
    change read #[] j = val (List.replicate N 0) j
    simp [ThreeSat.Propagation.read,val,hj]

def ratio (n : ℕ) (x : ℤ) := x * 6400176441036665715915 / (scale * 10^21 * (n+1:ℤ))

def added (a v : V) := List.zipWith (·+·) a v

def charge (n : ℕ) (d v : V) (e : ℤ) :=
  roundUp (7 * (e + roundUp (dot (v.map magnitude) d) scale)) (n+1) + (N:ℤ)

variable {R : M} {rows d : V} {n : ℕ} {s : Data}

theorem product_eq (h : Represents R n s) (j : ℕ) :
    (planOf R).product ((planOf R).run n).current j =
      Polynomial.action W N (entries R) (val s.current) j := by
  rw [Plan.product,total_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [entry_eq,h.current i (Finset.mem_range.mp hi)]

theorem residual_eq (setup : Ready R rows d) (h : Represents R n s)
    (hv : s.current.length = N) :
    (planOf R).residual ((planOf R).run n).current = dot (s.current.map magnitude) d := by
  have hd : d.length = N := by rw [setup.debtsOK,debt_length setup.shapeOK]
  rw [Plan.residual,total_eq,dot_sum _ _ (by rw [List.length_map,hv]) hd]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < N := Finset.mem_range.mp hi
  rw [h.current i hi',setup.debtsOK,debt_eq setup.shapeOK i hi',
      val_map _ _ (by rwa [hv])]

theorem run_next (A : Plan) (n j : ℕ) (hj : j < A.grid.size) :
    read (A.run (n+1)).current j = A.product (A.run n).current j * A.numerator / A.multiple n :=
  read_build _ (fun i => A.product (A.run n).current i * A.numerator / A.multiple n) hj

theorem run_acc (A : Plan) (n j : ℕ) (hj : j < A.grid.size) :
    read (A.run (n+1)).acc j = read (A.run n).acc j + read (A.run n).current j :=
  read_build _ (fun i => read (A.run n).acc i + read (A.run n).current i) hj

theorem advance (R : M) (rows d : V) (n : ℕ) (s t : Data) (p : V)
    (setup : Ready R rows d) (h : Represents R n s)
    (hv : good C s.current = true) (hp : good P p = true)
    (ht : productTest rows s.current p = true)
    (hcur : t.current = p.map (ratio n))
    (hacc : t.acc = added s.acc s.current)
    (herr : t.error = charge n d s.current s.error)
    (hbg : t.budget = s.budget + s.error) :
    Represents R (n+1) t := by
  have hv₁ := (good_sound hv).1
  have hp₁ := (good_sound hp).1
  have hd := product_sound setup.shapeOK setup.rowsOK hv hp ht
  constructor
  · intro j hj
    rw [run_next _ _ _ (show j < (planOf R).grid.size from hj),
        product_eq h,hd j hj,hcur,val_map _ _ (by rwa [hp₁])]
    rfl
  · intro j hj
    rw [run_acc _ _ _ (show j < (planOf R).grid.size from hj),h.acc j hj,
        h.current j hj,hacc,added,val_zip _ _ _ (by rwa [h.len]) (by rwa [hv₁])]
  · rw [hacc,added,List.length_zipWith,h.len,hv₁,min_self]
  · rw [Plan.run]
    change (planOf R).increase n ((planOf R).run n).current ((planOf R).run n).error = _
    rw [Plan.increase,residual_eq setup h hv₁,h.error,herr]
    rfl
  · rw [Plan.run]
    change ((planOf R).run n).budget + ((planOf R).run n).error = _
    rw [h.budget,h.error,hbg]

end TrackReference.Packed
