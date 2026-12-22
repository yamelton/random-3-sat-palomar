module
public import TrackOrbitPanel.Step
import all TrackOrbitPanel.Step
@[expose] public section


/-! An orbit is checked one image at a time. The inverse cap is a loop
invariant, so the exact intermediate inverse sequence is unnecessary. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (domain)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

inductive Chain (a : Model) (k i : ℕ) : ℕ → Vec → Prop where
  | start : Chain a k i 0 (initial a.tables)
  | step {n : ℕ} {x y : Vec} (prior : Chain a k i n x) (next : a.check k i x y=true) :
      Chain a k i (n+1) y

def Finished (a : Model) (k i : ℕ) (c : Cell) : Prop :=
  ∃ x y, a.check k i c.outer x=true ∧ (imageCut k).below (slack x c.inner)=true ∧
    Chain a k i c.steps y ∧ entryCut.below (slack y c.inner)=true

theorem finish (a : Model) (k i : ℕ) (c : Cell) (x y : Vec)
    (hx : a.check k i c.outer x=true) (sx : (imageCut k).below (slack x c.inner)=true)
    (hy : Chain a k i c.steps y) (sy : entryCut.below (slack y c.inner)=true) :
    Finished a k i c := ⟨x,y,hx,sx,hy,sy⟩

private theorem max_cap {x y z : I} (hx : below x z=true) (hy : below y z=true) :
    below (maxI x y) z=true := by
  simp only [below,ok,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  simp only [maxI,below,ok,Bool.and_eq_true,decide_eq_true_eq,if_pos (And.intro hx.1.1 hy.1.1)]
  omega

abbrev OrbitState := MProd I ThreeBox.Box
def update (m : OrbitMatrices) (d : Domain) (_ : ℕ) (s : OrbitState) :
    Option (ForInStep OrbitState) := do
  let (next,iv) ← orbitImage m d s.2
  pure ()
  return .yield ⟨maxI s.1 iv,next⟩

private theorem append_last (m : OrbitMatrices) (d : Domain) (l : List ℕ)
    (s t u : OrbitState) (i : ℕ)
    (h : forIn (m:=Option) l s (update m d) = some t)
    (hi : update m d i t=some (.yield u)) :
    forIn (m:=Option) (l ++ [i]) s (update m d) = some u := by
  induction l generalizing s with
  | nil =>
    change some s = some t at h
    obtain rfl := Option.some.inj h
    rw [List.nil_append,List.forIn_cons,hi]
    rfl
  | cons j l ih =>
    rw [List.cons_append,List.forIn_cons]
    rw [List.forIn_cons] at h
    cases he : orbitImage m d s.2 with
    | none =>
      have q : update m d j s=none := by simp [update,he]
      rw [q] at h
      contradiction
    | some y =>
      obtain ⟨b,v⟩ := y
      let r : OrbitState := ⟨maxI s.1 v,b⟩
      have q : update m d j s=some (.yield r) := by simp [update,he,r]
      rw [q] at h ⊢
      exact ih r h

private theorem range_last (n k : ℕ) :
    List.range' k (n+1) 1 = List.range' k n 1 ++ [k+n] := by
  rw [List.range'_concat,Nat.one_mul]

theorem Chain.run {a : Model} (ha : a.Exact) {k : ℕ} (hk : k=3 ∨ k=4)
    {i n : ℕ} {x : Vec} (ch : Chain a k i n x) {inv : I}
    (hi : SPA.below inv (inverseCap k)=true) :
    ∃ z, forIn (m:=Option) (List.range' 0 n 1) (⟨inv,box (initial a.tables)⟩ : OrbitState)
      (update a.matrices.read (domain k i)) = some ⟨z,box x⟩ ∧ SPA.below z (inverseCap k)=true := by
  induction ch with
  | start => exact ⟨inv,rfl,hi⟩
  | @step n x y prev h ih =>
    obtain ⟨z,hz,bz⟩ := ih
    obtain ⟨v,hv,bv⟩ := Model.image ha hk h
    refine ⟨maxI z v,?_,max_cap bz bv⟩
    rw [range_last]
    apply append_last _ _ _ _ _ _ _ hz
    simp [update,hv]

def initialBox := orders.map fun h => rat 1 (2^h)

theorem Chain.loop {a : Model} (ha : a.Exact) {k : ℕ} (hk : k=3 ∨ k=4)
    {i n : ℕ} {x : Vec} (ch : Chain a k i n x) {inv : I}
    (hi : SPA.below inv (inverseCap k)=true) :
    ∃ z, forIn (m:=Option) [:n] (⟨inv,initialBox⟩ : OrbitState)
      (update a.matrices.read (domain k i)) = some ⟨z,box x⟩ ∧ SPA.below z (inverseCap k)=true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',initialBox,initial_eq ha.tables]
  simpa only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_zero,Nat.div_one,Nat.add_sub_cancel] using
    ch.run ha hk hi

end OrbitPanel


