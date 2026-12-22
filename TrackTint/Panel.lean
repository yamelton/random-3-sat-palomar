module
public import TrackTint.Product
import all TrackTint.Product
public import SatPhase
import all SatPhase
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
@[expose] public section


/-!
Symmetry of the ordered product list gives 2080 distinct positions
with multiplicity one or two. Summing the product bound verifies the
actual rounded Phase.panel output, including its error component.
-/
namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat ThreeSat.Enclosure Finset

abbrev Atom := ℕ × ℕ
abbrev Weighted := ℕ × Phase.Atom

def pair (p q : Atom) : Phase.Atom :=
  (Reference.square - p.1*q.1, (p.2:ℤ)*q.2*2^20)

theorem pair_comm (p q : Atom) : pair p q = pair q p := by
  simp only [pair]
  rw [mul_comm (p.1:ℤ),mul_comm (p.2:ℤ)]

def upper : List Atom → List Weighted
  | [] => []
  | p::xs => (1,pair p p) :: (xs.map (fun q => (2,pair p q)) ++ upper xs)

private theorem add_column (p : Atom) (xs ys : List Atom) (f : Phase.Atom → ℤ) :
    ((xs.flatMap fun q => (p::ys).map (pair q)).map f).sum =
      (xs.map fun q => f (pair p q)).sum +
      ((xs.flatMap fun q => ys.map (pair q)).map f).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    rw [pair_comm q p]
    ring

private theorem doubled (p : Atom) (xs : List Atom) (f : Phase.Atom → ℤ) :
    ((xs.map (fun q => (2,pair p q) : Atom → Weighted)).map
      (fun r => (r.1:ℤ)*f r.2)).sum = 2*(xs.map fun q => f (pair p q)).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_ofNat,mul_add]

theorem upper_sum (xs : List Atom) (f : Phase.Atom → ℤ) :
    ((Reference.marks xs).map f).sum = ((upper xs).map (fun r => (r.1:ℤ)*f r.2)).sum := by
  change ((xs.flatMap fun p => xs.map (pair p)).map f).sum = _
  induction xs with
  | nil => simp [upper]
  | cons p xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,add_column,upper,List.map_cons,
      List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.map_append,List.sum_append,
      doubled,ih,List.map_map]
    simp only [Function.comp_def,Int.natCast_one]
    ring

theorem upper_length (xs : List Atom) : 2*(upper xs).length = xs.length*(xs.length+1) := by
  induction xs with
  | nil => simp [upper]
  | cons p xs ih =>
    simp only [upper,List.length_cons,List.length_append,List.length_map]
    nlinarith only [ih]

def sample (i : ℕ) := ((upper Reference.atoms)[i]?).getD default

theorem size_upper : (upper Reference.atoms).length = M := by
  have hh := upper_length Reference.atoms
  rw [show Reference.atoms.length = 64 by rfl] at hh
  unfold M
  omega

private theorem index_sum (l : List Weighted) (f : Weighted → ℤ) :
    (l.map f).sum = ∑ i ∈ range l.length, f ((l[i]?).getD default) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,sum_range_succ',ih]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [add_comm]

theorem sample_sum (f : Phase.Atom → ℤ) :
    ((Reference.marks Reference.atoms).map f).sum =
      ∑ i ∈ range M, ((sample i).1:ℤ) * f (sample i).2 := by
  rw [upper_sum,index_sum,size_upper]
  rfl

def realBox (j : ℕ) (p : Phase.Atom) := Phase.takePower j (Phase.half p,p.2)
def imagBox (N k : ℕ) (p : Phase.Atom) := Phase.takePhase k (Phase.turn N p)

private theorem blend_sum (x y : Phase.Atom → Box) (l : Phase.Panel) (a : Box) :
    let b := Phase.blend (l.map x) (l.map y) a
    b.mid = a.mid + (l.map fun p => (x p*y p).mid).sum ∧
    b.err = a.err + (l.map fun p => (x p*y p).err).sum := by
  induction l generalizing a with
  | nil => simp [Phase.blend]
  | cons p xs ih =>
    simp only [List.map_cons,Phase.blend,List.sum_cons]
    have h := ih (a+x p*y p)
    dsimp only at h
    rw [h.1,h.2,← add_assoc,← add_assoc]
    exact ⟨rfl,rfl⟩

theorem lookup_arr {α : Type} [Inhabited α] {i n : ℕ} (f : ℕ → α) (hi : i < n) :
    Phase.lookup (Phase.arr n f) i = f i := by
  rw [Phase.lookup,Phase.arr,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using hi),Array.getElem_ofFn]
  rfl

theorem panel_eq (N : ℕ) (L : Phase.Panel) {J K j k : ℕ} (hj : j < J) (hk : k < K) :
    Phase.cell (Phase.panel N L J K) j k =
    (Phase.blend (L.map (realBox j)) (L.map (imagBox N k)) 0).div (2^150) := by
  simp only [Phase.cell,Phase.panel,Phase.real,Phase.imag,lookup_arr _ hj,lookup_arr _ hk,
    Phase.evalRow,List.map_map,Function.comp_def]
  rfl

def panel (N J K j k : ℕ) :=
  Phase.cell (Phase.panel N (Reference.marks Reference.atoms) J K) j k

structure RealRow (j u : ℕ) : Prop where
  fits : TrackTint.fits u = true
  row : ∀ i < M, RealFit (sample i).1 (realBox j (sample i).2) (left u i)

structure ImagRow (N k v : ℕ) : Prop where
  fits : TrackTint.fits v = true
  row : ∀ i < M, ImagFit (imagBox N k (sample i).2) (right v i)

theorem approx_panel {j k N J K u v : ℕ} (hj : j < J) (hk : k < K)
    (hx : RealRow j u) (hy : ImagRow N k v) :
    Approx (panel N J K j k) (dot u v).val := by
  have hu (i : ℕ) (hi : i < M) : digitL u i ≤ 4*A := by
    have hh := (abs_le.mp (hx.row i hi).size).2
    unfold left at hh
    omega
  have hv (i : ℕ) (hi : i < M) : digitR v i ≤ 2*A := by
    have hh := (abs_le.mp (hy.row i hi).size).2
    unfold right at hh
    omega
  let p := fun i => realBox j (sample i).2 * imagBox N k (sample i).2
  have he := blend_sum (realBox j) (imagBox N k) (Reference.marks Reference.atoms) 0
  dsimp only at he
  rw [sample_sum,sample_sum,show (0:Box).mid = 0 by rfl,show (0:Box).err = 0 by rfl,
    zero_add,zero_add] at he
  rw [panel,panel_eq N _ hj hk]
  refine aggregate (u:=fun i => (sample i).1*(p i).mid)
    (v:=fun i => (sample i).1*(p i).err) ?_ (dot_eq hx.fits hy.fits hu hv) ?_ ?_
  · exact fun i hi => product (hx.row i hi) (hy.row i hi)
  · rw [Box.div,he.1]
  · rw [Box.div,he.2]

end TrackTint
