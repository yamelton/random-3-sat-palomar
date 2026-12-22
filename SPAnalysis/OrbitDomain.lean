module
public import CertifiedDecision
public import SPAnalysis.OrbitSecant
import all SPAnalysis.OrbitSecant
public meta import SPAnalysis.OrbitSecant
public import SPAnalysis.SmallRegions
import all SPAnalysis.SmallRegions
public meta import SPAnalysis.SmallRegions
public import SPAnalysis.OrbitGrid
import all SPAnalysis.OrbitGrid
public meta import SPAnalysis.OrbitGrid
@[expose] public section


namespace SPA.Global
open ThreeBox SurveyPropagation SurveyPropagation.TrialLaw

def faceFits (d : Domain) (den : ℕ) (fs : Array Face) (r : ℕ) : Prop :=
  let f := fs[r]!
  let view := d.box[r]!
  let inner := d.inner[r]!
  f.1=orders[r]! ∧ qLo view≤faceLow f den ∧ faceHigh f den≤qHi view ∧
    faceLow f den≤qLo inner ∧ qHi inner≤faceHigh f den ∧ (inner.lo≤0 → faceLow f den=0)

instance (d : Domain) (den : ℕ) (fs : Array Face) (r : ℕ) : Decidable (faceFits d den fs r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def domainTest (k i : ℕ) : Bool :=
  match panelFamily k,panelFaces k i with
  | some ds,some (den,fs) =>
    let d := ds[i]!
    decide (i<ds.size ∧ d.k=k ∧ fs.size=64 ∧ d.box.size=64 ∧
      qEncloses d.left (cellStart k i) ∧ qEncloses d.right (cellStart k (i+1)) ∧
      qEncloses (inverseCap k) (groupCap k) ∧ 0≤(toGrid (scale (endpoints d.left d.right) d.k)).lo ∧ ∀ r : Fin 64,faceFits d den fs r)
  | _,_ => false

theorem domain_tests : (List.range 40).all (domainTest 3)=true ∧
    (List.range 16).all (domainTest 4)=true := by record_decision

noncomputable section
open Set
structure DomainFacts (k i : ℕ) (d : Domain) where
  den : ℕ
  faces : Array Face
  loaded : panelFaces k i=some (den,faces)
  same_k : d.k=k
  num_faces : faces.size=64
  width : d.box.size=64
  left : d.left.Contains (cellStart k i:ℝ)
  right : d.right.Contains (cellStart k (i+1):ℝ)
  cap : (inverseCap k).Contains (groupCap k:ℝ)
  rate_nonneg : 0≤(toGrid (scale (endpoints d.left d.right) d.k)).lo
  fit : ∀ r < 64,faceFits d den faces r

theorem domain_facts {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {ds : Array Domain}
    (dsok : panelFamily k=some ds) : Nonempty (DomainFacts k i ds[i.val]!) := by
  have test : domainTest k i=true := by
    rcases hk with rfl|rfl
    · exact List.all_eq_true.mp domain_tests.1 _ (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp domain_tests.2 _ (List.mem_range.mpr i.isLt)
  cases e : panelFaces k i with
  | none => simp [domainTest,dsok,e] at test
  | some a =>
    rcases a with ⟨den,fs⟩
    simp only [domainTest,dsok,e,decide_eq_true_eq] at test
    obtain ⟨_,dk,fsn,sz,l,r,c,positive,fit⟩ := test
    exact ⟨⟨den,fs,e,dk,fsn,sz,contains_of_q l,contains_of_q r,contains_of_q c,positive,fun j hj => fit ⟨j,hj⟩⟩⟩

theorem full_box_input {k i : ℕ} {d : Domain} (w : DomainFacts k i d) {x : SurveyPropagation.Law}
    (hx : x∈smallClass k i) : MomentBox d.box x := by
  intro r hr
  have ft := w.fit r hr
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at ft
  have id : r<w.faces.size := w.num_faces ▸ hr
  have mem : w.faces[r]! ∈ w.faces := by rw [getElem!_pos _ r id]; exact Array.getElem_mem id
  have faith := carrier_faces w.loaded hx mem
  rw [ft.1] at faith
  rw [I.Contains,←cast_qLo,←cast_qHi]
  exact ⟨(Rat.cast_le.mpr ft.2.1).trans faith.1,faith.2.trans (Rat.cast_le.mpr ft.2.2.1)⟩

theorem exact_cell_density {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ}
    (ht : t∈panelRegion k i) : (cellStart k i:ℝ)≤t ∧ t≤(cellStart k (i.val+1):ℝ) := by
  rcases hk with rfl|rfl
  · change _ ∧ 21/5+(i.val:ℝ)*(1/500)≤t ∧ t≤21/5+((i.val:ℝ)+1)*(1/500) at ht
    push_cast [cellStart]; norm_num
    constructor <;> linarith only [ht.2.1,ht.2.2]
  · change _ ∧ 909/100+(i.val:ℝ)*(2001/16000)≤t ∧ t≤909/100+((i.val:ℝ)+1)*(2001/16000) at ht
    push_cast [cellStart]; norm_num
    constructor <;> linarith only [ht.2.1,ht.2.2]

theorem domain_rate {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {d : Domain} (w : DomainFacts k i d)
    {t : ℝ} (ht : t∈panelRegion k i) : (scale (endpoints d.left d.right) d.k).Contains (t*(k:ℝ)) := by
  have e := exact_cell_density hk i ht
  have h : (endpoints d.left d.right).Contains t := by
    simp only [endpoints,I.valid_of_contains w.left,I.valid_of_contains w.right,Bool.and_self,if_true]
    exact ⟨w.left.1.trans e.1,e.2.trans w.right.2⟩
  rw [w.same_k]
  exact I.contains_scale h k

end
end SPA.Global
