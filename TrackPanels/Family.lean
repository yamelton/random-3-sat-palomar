module
public import TrackPanels.Input
import all TrackPanels.Input
@[expose] public section


/-! Recover the exact domains and the exact printed faces from the input checks. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open PanelChecks (Panel Panels)
open SurveyPropagation.TrialLaw (Face panelFaces)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {k i j : ℕ}

theorem run {S : Type} (f : ℕ → S → Option (ForInStep S)) (a : ℕ → S)
    (b n : ℕ) (h : ∀ i, b ≤ i → i < b+n → f i (a i) = some (.yield (a (i+1)))) :
    forIn (m:=Option) (List.range' b n 1) (a b) f = some (a (b+n)) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons,h b le_rfl (by omega)]
    rw [show b+(n+1)=b+1+n by omega]
    exact ih (b+1) fun i l r => h i (by omega) (by omega)

theorem runZero {S : Type} (f : ℕ → S → Option (ForInStep S)) (a : ℕ → S)
    (n : ℕ) (h : ∀ i, i < n → f i (a i) = some (.yield (a (i+1)))) :
    forIn (m:=Option) [:n] (a 0) f = some (a n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have r := run f a 0 n (fun i _ hi => h i (by omega))
  simpa [Std.Legacy.Range.size] using r

def tab {α : Type} (f : ℕ → α) (n : ℕ) := Array.ofFn fun i : Fin n => f i

@[simp] theorem tab_zero {α : Type} (f : ℕ → α) : tab f 0 = #[] := Array.ofFn_zero
theorem tab_succ {α : Type} (f : ℕ → α) (n : ℕ) :
    tab f (n+1) = (tab f n).push (f n) := Array.ofFn_succ

theorem tab_get {α : Type} [Inhabited α] (f : ℕ → α) {j n : ℕ} (hj : j<n) :
    (tab f n)[j]! = f j := by
  rw [getElem!_pos _ _ (by simpa [tab] using hj)]
  simp [tab]

theorem domain_get (h : i < count k) : (domains k)[i]! = domain k i :=
  tab_get (domain k) h

theorem outer_get (p : Panel) (h : j < 64) : (outer p)[j]! = outside p j :=
  tab_get (outside p) h

theorem inner_get (p : Panel) (h : j < 64) : (innerBox p)[j]! = inside p j :=
  tab_get (inside p) h

theorem faces_size (k i : ℕ) : (faces k i).size = 64 := by simp [faces]

theorem faces_get (k i : ℕ) (h : j < 64) :
    (faces k i)[j]! = (orders[j]!, (row k i).lower[j]!, (row k i).upper[j]!) := by
  rw [getElem!_pos _ _ (by rwa [faces_size])]
  simp [faces]

theorem num_succ (k i : ℕ) : num k (i+1) = num k i + step k := by
  simp [num,mul_add,add_assoc]

namespace Valid
variable (v : Valid k)
include v

theorem loaded : (PanelChecks.loadPanels k).toOption = some (data k) := by
  rcases v.small with rfl|rfl <;> rfl

theorem familyHead : familyOK (data k) (count k)=true := (Bool.and_eq_true_iff.mp v.test).1

theorem header :
    (data k).denominator=D ∧ (data k).orders=orders ∧
    orders.size=64 ∧ (data k).panels.size=count k := by
  have h := v.familyHead
  simp only [familyOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.2⟩

theorem passes (h : i < count k) :
    rowHead (row k i) k D (num k i) (num k i+step k) (dens k) = true ∧
    rowEnd k (row k i) #[outside (row k i) 0] = true ∧
    (∀ j, j < 64 → rowOK (row k i) D j = true) ∧
    0≤(toGrid (scale (endpoints (endpoint k i) (endpoint k (i+1))) k)).lo := by
  have p := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v.test).2 i (List.mem_range.mpr h)
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨p.1.1.1,p.1.1.2,fun j hj => List.all_eq_true.mp p.1.2 j (List.mem_range.mpr hj),p.2⟩

theorem rowSizes (h : i < count k) :
    (row k i).k = k ∧ (row k i).lower.size = 64 ∧ (row k i).upper.size = 64 ∧
    2*(row k i).upper[0]! ≤ D := by
  have t := (v.passes h).1
  simp only [rowHead,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.1.1.1.1,t.1.1.1.1.2,t.1.1.1.2,t.1.1.2⟩

theorem boxes (h : i < count k) :
    forIn (m:=Option) [:64] (⟨#[],#[]⟩ : PairBox) (boxStep (row k i) D) =
      some ⟨outer (row k i),innerBox (row k i)⟩ := by
  let p := row k i
  let a := fun n => (⟨tab (outside p) n,tab (inside p) n⟩ : PairBox)
  have w := runZero (boxStep p D) a 64 (by
    intro j hj
    have hc : rowOK p D j = true := (v.passes h).2.2.1 j hj
    simp only [boxStep,hc,guard,if_true,pure_bind,a,tab_succ]
    rfl)
  simpa only [a,tab_zero] using! w

theorem stepOK (h : i < count k) (s : Array Domain) :
    familyStep k (data k) (offset k) (step k) (dens k) i s =
      some (.yield (s.push (domain k i))) := by
  have hr := v.passes h
  have e : rowEnd k (row k i) (outer (row k i)) = true := by
    unfold rowEnd
    rw [outer_get _ (by decide : 0<64)]
    exact hr.2.1
  unfold familyStep
  have rz : (data k).panels[i]! = row k i := rfl
  have nz : offset k + step k*i = num k i := rfl
  simp only [rz,nz,v.header.1,hr.1,guard,if_true,pure_bind,v.boxes h,
    Option.bind_eq_bind,Option.bind_some,e,domain,endpoint,num_succ]
  rfl

theorem family : panelFamily k = some (domains k) := by
  have main := runZero (familyStep k (data k) (offset k) (step k) (dens k))
      (tab (domain k)) (count k) (by
    intro i hi
    rw [tab_succ,v.stepOK hi])
  rw [family_eq,v.loaded,Option.bind_eq_bind,Option.bind_some]
  have z : parsed k (data k) = familyLoop k (data k) (offset k) (step k) (dens k) (count k) := by
    rcases v.small with rfl|rfl <;> rfl
  rw [z]
  unfold familyLoop
  rw [tab_zero] at main
  simp only [guard,v.familyHead,if_true,pure_bind,main,bind_pure]
  rfl

omit v in
private theorem face_eq (k i : ℕ) : panelFaces k i = (do
    let d ← (PanelChecks.loadPanels k).toOption
    let p ← d.panels[i]?
    guard (d.denominator = 10^9 && d.orders.size = 64 &&
      p.k = k && p.lower.size = 64 && p.upper.size = 64)
    return (d.denominator, (Array.range 64).map fun j => (d.orders[j]!,p.lower[j]!,p.upper[j]!))) := rfl

theorem prints (h : i < count k) : panelFaces k i = some (D,faces k i) := by
  have hl : i < (data k).panels.size := by rwa [v.header.2.2.2]
  have get : (data k).panels[i]? = some (row k i) := by
    rw [row,getElem?_pos (data k).panels i hl,getElem!_pos (data k).panels i hl]
  obtain ⟨hk,lo,hi,_⟩ := v.rowSizes h
  simp only [face_eq,v.loaded,Option.bind_eq_bind,Option.bind_some,get]
  simp only [v.header.1,v.header.2.1,v.header.2.2.1,hk,lo,hi,faces,guard]
  rfl

end Valid
end TrackPanels

