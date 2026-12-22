module
public import ThreeSat.Encode.Allocate
import all ThreeSat.Encode.Allocate
public import ThreeSat.Model.Volume
import all ThreeSat.Model.Volume
@[expose] public section


/-! A concrete finite template supplies the classes and the partial wiring.
A format specifies the signs and which variable classes are terminals. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {T : Template}

open OAI.DilutedSpinGlass

theorem factorial_le_size {A B : Type} (s : Finset A) (t : Finset B)
    {k : ℕ} (h : k ≤ s.card) (g : k ≤ t.card) :
    k.factorial ≤ size s t k := by
  apply le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [size_count]
  exact Nat.mul_le_mul ((Nat.descFactorial_self _).symm.le.trans (Nat.descFactorial_le _ h))
    ((Nat.descFactorial_self _).symm.le.trans (Nat.descFactorial_le _ g))

theorem code_lower {α β K : Type} [Fintype K] {s : Finset α} {t : Finset β} {m : K → ℕ}
    {a : α → K} {b : β → K} {g : Edges α β} (h : Fills a b s t m g) :
    log (fact m) ≤ code a b s t m := by
  rw [code,batch_card]
  exact log_le_log (by exact_mod_cast fact_pos _) (Nat.cast_le.mpr
    (prod_le_prod' fun i _ => factorial_le_size _ _ (h.feasible.1 i) (h.feasible.2 i)))

structure Format (T : Template) where
  three : ∀ a, T.R.S.width a = 3
  sign : T.L.A → ℕ → Bool
  terminal : T.L.A → Prop

namespace Format
variable (F : Format T)
def D : Plan T.L.A T.R.A T.P.K :=
  ⟨T.L.S.width,F.sign,F.terminal,T.L.publicTag,fun a j => T.R.publicTag a j.val⟩

end Format

variable (T)
def numVars (x : T.Profile) := ∑ a, (T.summary x).1 a
def clauses (x : T.Profile) := ∑ b, (T.summary x).2.1 b
def pairs (x : T.Profile) := ∑ i, (T.summary x).2.2 i

def graphs (x : T.Profile) : Law (Draft T.L.A T.R.A) := (T.law x).map Prod.snd
variable {T} {x : T.Profile}

theorem pairs_eq {z : T.Config} (h : T.Valid x z) : z.2.card = pairs T x :=
  (total_hist (T.L.name ∘ Prod.fst) z.2).symm.trans (by rw [h.publicFills.count]; rfl)

theorem code_le_H (hx : T.room x) :
    log (fact (T.summary x).2.2) - T.loss x ≤ (graphs T x).H := by
  have ha : 0 < (T.law x).mass (fun _ => True) := by simp [Law.mass]
  obtain ⟨z,hz,_⟩ := (Law.mass_pos_iff _ _).mp ha
  have he : log (fact (T.summary x).2.2) ≤ T.code x :=
    code_lower (((T.support hx _).mp hz).publicFills)
  rw [Template.loss,graphs,← Law.entropy]
  linarith only [he]

namespace Format
variable (F : Format T) {n m : ℕ} [NeZero n] [NeZero m]

theorem sound {z : T.Config} (h : T.Valid x z) :
    Sound F.D (T.summary x).1 (T.summary x).2.1 z.2 := by
  have hu := h.publicFills
  have hv (p q) (e : (p,q) ∈ z.2) :=
    (T.R.S.mem_slots Prod.fst).mp (mem_product.mp (hu.inside e)).2
  refine ⟨hu.first,hu.second,fun p q e =>
    (T.L.S.mem_slots Prod.fst).mp (mem_product.mp (hu.inside e)).1,?_,?_⟩
  · intro p q e
    simpa only [F.three] using! hv p q e
  · intro p q e
    have hh : q.2 < 3 := by simpa only [F.three] using (hv p q e).2
    change T.L.name p = T.R.publicTag q.1.1 (index q.2).val
    rw [val_index hh]
    exact hu.agree _ e

theorem proper (hx : T.room x) :
    Proper F.D (T.summary x).1 (T.summary x).2.1 (graphs T x) (pairs T x) where
  valid g hg := by
    obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos _ _ _).mp hg
    exact F.sound ((T.support hx z).mp hz)
  size g hg := by
    obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos _ _ _).mp hg
    exact pairs_eq ((T.support hx z).mp hz)

def pages (T : Template) (x : T.Profile) (n m : ℕ) [NeZero n] [NeZero m] :=
  output n m (T.summary x).1 (T.summary x).2.1 (graphs T x)

def iidLaw (x : T.Profile) (n m : ℕ) [NeZero n] [NeZero m] :=
  ((paper (pages T x n m) F.D).map toFormula).asFinite

def allocated {ι : Type} [Fintype ι] (u : ι → ℕ) :=
  log ((∑ a, u a).factorial:ℝ) - log (fact u)

def price (x : T.Profile) (a b : ℝ) :=
  pairs T x * log (numVars T x * 2:ℝ) -
    (allocated (T.summary x).1 + (allocated (T.summary x).2.1 + log (fact (T.summary x).2.2))) +
    F.D.orderCost (T.summary x).1 + bill T.L.A T.R.A (numVars T x) (clauses T x)
      (pairs T x) (F.D.capacity (T.summary x).1 - pairs T x) (F.D.terminals (T.summary x).1) a b

theorem entropy (hx : T.room x) (hn : numVars T x = n) (hm : clauses T x = m)
    (hd : F.D.Readable) {a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    KL (F.iidLaw x n m) FiniteLaw.uniform ≤ F.price x a b + T.loss x := by
  have h := ((F.proper hx).bound hn hm).comparison hd ha hb
  rw [(F.proper hx).H hn hm] at h
  unfold price allocated
  change _ ≤ ((pairs T x * log (numVars T x * 2:ℝ) -
    ((log ((numVars T x).factorial:ℝ) - log (fact (T.summary x).1)) +
      ((log ((clauses T x).factorial:ℝ) - log (fact (T.summary x).2.1)) +
        log (fact (T.summary x).2.2))) + _) + _) + _
  rw [hn,hm]
  refine h.trans ?_
  linarith only [code_le_H hx]

end Format

end ThreeSat.Encode
