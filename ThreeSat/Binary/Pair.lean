module
public import ThreeSat.Binary.Cost
import all ThreeSat.Binary.Cost
@[expose] public section


/-! The two socket readings on an edge. Their density with respect
to the independent reference is the ratio of two normalizers. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

theorem prod_KL {P Q : Law Ω} {U V : Law Γ}
    (h : (P.prod U).AC (Q.prod V)) :
    (P.prod U).KL (Q.prod V) = P.KL Q + U.KL V := by
  let f (z : Ω × Γ) := log (P.atom z.1 / Q.atom z.1) + log (U.atom z.2 / V.atom z.2)
  refine Eq.trans (b := (P.prod U).E f) ?_ ?_
  · apply Law.E_congr_pos
    rintro ⟨x,y⟩ hx
    have hu := (Law.prod_pos _ _ _).mp hx
    have hv := (Law.prod_pos _ _ _).mp (h _ hx)
    dsimp only [f]
    rw [Law.prod_atom,Law.prod_atom,mul_div_mul_comm,
      log_mul (div_pos hu.1 hv.1).ne' (div_pos hu.2 hv.2).ne']
  simp [f,Law.KL]

variable (A : Box Ω) (B : Box Γ)
def pair (s : State) :=
  (A.K (incoming false s)).prod (B.K (incoming true s))

def edgeGain := (A.law.prod B.law).E fun z =>
  value (1-Info.x z.1*Info.x z.2) (1-Info.X z.1*Info.X z.2)

def edgeInfo := info (edge true A.x B.x) (pair A B)

theorem pair_density (z : Ω × Γ) :
    ((edge true A.x B.x).bind (pair A B)).atom z =
    (A.ref.prod B.ref).atom z * ((1-A.post z.1*B.post z.2)/gap A.x B.x) := by
  rcases z with ⟨x,y⟩
  rw [Law.bind_atom,edge_E,Law.prod_atom]
  simp only [pair,incoming,into,out,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,
    if_false,decide_true,reduceCtorEq,decide_false,Law.prod_atom]
  rw [mul_div_assoc',mul_one_sub (A.ref.atom x * B.ref.atom y),mul_mul_mul_comm (A.ref.atom x) (B.ref.atom y),
    A.bayes,B.bayes,A.ref_atom,B.ref_atom]
  congr 1
  ring

theorem pair_info : edgeInfo A B = A.price B.x + B.price A.x - edgeGain A B := by
  let P := edge true A.x B.x
  have hh := pair_density A B
  rw [edgeInfo,info_cost (gap_pos _ _) _ hh]
  refine congrArg (· - edgeGain A B) ?_
  rw [← B.charge true A.x,edge_flip true,Box.price,← Law.E_add]
  exact Law.E_congr_pos _ fun s hs => prod_KL (AC_children (Law.ac_of_density hh) s hs)

end ThreeSat.Binary
