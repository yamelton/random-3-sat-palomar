module
public import ThreeSat.Model.Displacement
import all ThreeSat.Model.Displacement
@[expose] public section


/-! Mask conditional on a prescribed socket being open. At zero
opening fraction precisely that socket is omitted. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


namespace Face
variable {P : Palette} (L : Face P) {a : L.A}

def skip (a : L.A) (i : ℕ) : L.Pattern a :=
  ⟨(L.all a).erase i, mem_powerset.mpr (erase_subset _ _)⟩

def conditional (i : ℕ) (j : L.Pattern a) (ε : ℝ) :=
  ind (i ∉ j.val) * ((1-ε)^j.val.card * ε^((L.all a).card - j.val.card - 1))

theorem conditional_cont (i : ℕ) (j : L.Pattern a) : Continuous (L.conditional i j) :=
  continuous_const.mul (((continuous_const.sub continuous_id).pow _).mul (continuous_id.pow _))

theorem skip_sub {i : ℕ} (j : L.Pattern a) (hn : i ∉ j.val) :
    j.val ⊆ (L.skip a i).val :=
  fun _ hk => mem_erase.mpr ⟨fun h => hn (h ▸ hk),L.allowed j hk⟩

theorem conditional_mul {i : ℕ} (hi : i ∈ L.all a) (j : L.Pattern a) (ε : ℝ) :
    L.mask ε j * ind (i ∉ j.val) = ε * L.conditional i j ε := by
  by_cases hn : i ∈ j.val
  · simp [hn,conditional]
  have hl := card_lt_card (show j.val ⊂ L.all a from
    ⟨L.allowed j,fun h => hn (h hi)⟩)
  have he : ε ^ ((L.all a).card - j.val.card) =
      ε ^ ((L.all a).card - j.val.card - 1) * ε := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.sub_pos_of_lt hl)]
  rw [mask,conditional,he]
  ring

theorem conditional_zero {i : ℕ} (hi : i ∈ L.all a) (j : L.Pattern a) :
    L.conditional i j 0 = ind (j = L.skip a i) := by
  have hc : (L.skip a i).val.card = (L.all a).card - 1 := card_erase_of_mem hi
  by_cases he : j = L.skip a i
  · subst j
    have hn : i ∉ (L.skip a i).val := notMem_erase i _
    have hh : (L.all a).card - (L.skip a i).val.card - 1 = 0 := by omega
    simp [conditional,hn,hh]
  rw [ind_false he,conditional]
  by_cases hn : i ∈ j.val
  · simp [hn]
  have hlt : j.val ⊂ (L.skip a i).val :=
    ⟨L.skip_sub j hn,fun h => he (Subtype.ext (Subset.antisymm (L.skip_sub j hn) h))⟩
  have hl := card_lt_card hlt
  rw [zero_pow (show (L.all a).card - j.val.card - 1 ≠ 0 by omega),mul_zero,mul_zero]

end Face

namespace Template
variable (T : Template)

def mixAt (ε : ℝ) (a : T.L.A) (i : ℕ) (ψ : T.Test) (Q : T.Array) :=
  ∑ j : T.L.Pattern a, T.L.conditional i j ε *
    (T.starRequest j).update Q (T.tag a i) ψ.eval

def socketFee (a : T.L.A) (i : ℕ) (k : T.P.K) :=
  ind (T.L.publicTag a i = k) * T.L.mass a

def need (ε : ℝ) (k : T.P.K) (ψ : T.Test) (Q : T.Array) :=
  ∑ a, ∑ i ∈ T.L.all a, T.socketFee a i k * T.mixAt ε a i ψ Q

def gap (ε : ℝ) (k : T.P.K) (ψ : T.Test) (Q : T.Array) :=
  T.P.mass k * (Q (true,k)).E ψ.eval - T.need ε k ψ Q

theorem mix_zero {a : T.L.A} {i : ℕ} (hi : i ∈ T.L.all a) (ψ : T.Test) (Q : T.Array) :
    T.mixAt 0 a i ψ Q = (T.starRequest (T.L.skip a i)).update Q (T.tag a i) ψ.eval := by
  simp [mixAt,T.L.conditional_zero hi,ind]

theorem mix_smooth (ε : ℝ) (a : T.L.A) (i : ℕ) (ψ : T.Test) :
    T.Smooth (T.mixAt ε a i ψ) := by
  unfold mixAt
  exact Smooth.total _ fun j => ((T.starRequest j).toRequest.smooth _ _).scale _

theorem gap_smooth (ε : ℝ) (k : T.P.K) (ψ : T.Test) : T.Smooth (T.gap ε k ψ) := by
  unfold gap need
  exact ((ψ.smooth _).scale _).sub (Smooth.total _ fun a =>
    Smooth.total _ fun i => (T.mix_smooth ε a i ψ).scale _)


end Template
end ThreeSat.Model
