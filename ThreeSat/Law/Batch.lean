module
public import ThreeSat.Law.Array
import all ThreeSat.Law.Array
public import ThreeSat.Law.Reweight
import all ThreeSat.Law.Reweight
@[expose] public section


/-! A product on a finite set of indices, padded outside the set.
In particular its value has the same type when a socket is removed. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {ι Ω Γ Y : Type*} [DecidableEq ι] [Inhabited Ω] [Inhabited Γ] [Inhabited Y]
    {s t : Finset ι} {i j : ι}

def pad (s : Finset ι) (v : s → Ω) : ι → Ω :=
  fun i => if h : i ∈ s then v ⟨i,h⟩ else default
def trim (s : Finset ι) (x : ι → Ω) := pad s (fun i => x i.val)
def Padded (s : Finset ι) (x : ι → Ω) := ∀ i, i ∉ s → x i = default

@[simp] theorem pad_val (v : s → Ω) (i : s) : pad s v i = v i := by simp [pad]
@[simp] theorem trim_val (x : ι → Ω) (h : i ∈ s) : trim s x i = x i := by simp [trim,pad,h]
@[simp] theorem trim_out (x : ι → Ω) (h : i ∉ s) : trim s x i = default := by simp [trim,pad,h]

theorem pad_inj (s : Finset ι) : Function.Injective (pad s : (s → Ω) → ι → Ω) :=
  fun _ _ he => funext fun j => by simpa using congrFun he j

theorem padded_pad (v : s → Ω) : Padded s (pad s v) :=
  fun _ h => by simp [pad,h]

theorem padded_trim (s : Finset ι) (x : ι → Ω) : Padded s (trim s x) := padded_pad _

theorem Padded.ext {x y : ι → Ω} (hx : Padded s x) (hy : Padded s y)
    (h : ∀ i ∈ s, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ s
  · exact h _ hi
  rw [hx i hi,hy i hi]

theorem trim_congr {x y : ι → Ω} (h : ∀ i ∈ s, x i = y i) : trim s x = trim s y :=
  (padded_trim _ _).ext (padded_trim _ _) fun i hi => by rw [trim_val _ hi,trim_val _ hi,h i hi]

theorem Padded.trim_eq {x : ι → Ω} (hx : Padded s x) : trim s x = x :=
  (padded_trim _ _).ext hx fun _ hi => trim_val _ hi

theorem trim_trim (x : ι → Ω) (h : s ⊆ t) : trim s (trim t x) = trim s x :=
  trim_congr fun _ hi => trim_val _ (h hi)

def batch (s : Finset ι) (P : ι → Law Ω) :=
  (tensor (fun i : s => P i)).map (pad s)

theorem padded {P : ι → Law Ω} {x} (hx : 0 < (batch s P).atom x) : Padded s x := by
  obtain ⟨v,_,rfl⟩ := (atom_map_pos _ _ _).mp hx
  exact padded_pad _

theorem batch_atom (P : ι → Law Ω) {x : ι → Ω} (h : Padded s x) :
    (batch s P).atom x = ∏ i ∈ s, (P i).atom (x i) := by
  have he := atom_inj (tensor (fun i : s => P i)) (pad_inj s) (fun i => x i)
  change (batch s P).atom (trim s x) = _ at he
  rw [h.trim_eq,tensor_atom] at he
  exact he.trans (prod_coe_sort s (fun i => (P i).atom (x i)))

theorem batch_pos {P : ι → Law Ω} {x} (hx : 0 < (batch s P).atom x) (hi : i ∈ s) :
    0 < (P i).atom (x i) := by
  rw [batch_atom P (padded hx)] at hx
  exact (atom_nn _ _).lt_of_ne fun he => hx.ne' (prod_eq_zero hi he.symm)

theorem batch_iff {P : ι → Law Ω} {x} :
    0 < (batch s P).atom x ↔ Padded s x ∧ ∀ i ∈ s, 0 < (P i).atom (x i) :=
  ⟨fun h => ⟨padded h, fun _ hi => batch_pos h hi⟩,fun h => by
    rw [batch_atom P h.1]; exact Finset.prod_pos h.2⟩

theorem batch_congr {P Q : ι → Law Ω} (h : ∀ i ∈ s, P i = Q i) :
    batch s P = batch s Q := by
  have he : (fun i : s => P i) = (fun i : s => Q i) := funext fun i => h i i.property
  rw [batch,he]; rfl

theorem batch_map (s : Finset ι) (P : ι → Law Ω) (f : ι → Ω → Γ) :
    (batch s P).map (fun x => trim s (fun i => f i (x i))) =
      batch s (fun i => (P i).map (f i)) := by
  rw [batch,batch,← tensor_map (fun j : s => P j) (fun j => f j)]
  apply Law.ext
  intro g
  simp only [E_map,trim,pad_val]

theorem batch_prod (s : Finset ι) (P : ι → Law Ω) (f : ι → Ω → ℝ) :
    (batch s P).E (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, (P i).E (f i) := by
  rw [batch,E_map,← prod_coe_sort s (fun i => (P i).E (f i)),
    ← tensor_mul (fun i : s => P i) (fun i => f i)]
  apply E_congr
  intro x
  rw [← prod_coe_sort s (fun i => f i (pad s x i))]
  simp only [pad_val]

theorem batch_choose (P : ι → Law Ω) (hi : i ∈ s) (f : Ω → ℝ) :
    (batch s P).E (fun x => f (x i)) = (P i).E f := by
  have H := batch_prod s P (fun k x => if k = i then f x else 1)
  have he (k : ι) : (P k).E (fun x => if k = i then f x else 1) =
      if k = i then (P k).E f else 1 := by by_cases h : k = i <;> simp [h]
  simpa only [he,Finset.prod_ite_eq',hi,if_true] using H

theorem batch_sum (P : ι → Law Ω) (f : ι → Ω → ℝ) :
    (batch s P).E (fun x => ∑ i ∈ s, f i (x i)) = ∑ i ∈ s, (P i).E (f i) := by
  rw [Law.E_sum]
  exact sum_congr rfl fun _ hi => batch_choose _ hi _

theorem batch_tv (P Q : ι → Law Ω) :
    (batch s P).tv (batch s Q) ≤ ∑ i ∈ s, (P i).tv (Q i) := by
  exact (tv_map _ _ _).trans ((tv_tensor _ _).trans_eq (sum_coe_sort s fun i => (P i).tv (Q i)))

end ThreeSat.Discrete.Law
