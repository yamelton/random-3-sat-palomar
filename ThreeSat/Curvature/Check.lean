module
public import CertifiedDecision
public import ThreeSat.Curvature.Data
import all ThreeSat.Curvature.Data
public meta import ThreeSat.Curvature.Data
@[expose] public section


/-! Integer certificate for the 336 exceptional coordinates.
The choice of witnesses only affects speed. Each inequality used from
the table is tested separately by exact natural number arithmetic. -/
namespace ThreeSat.Curvature

def B (k : ℕ) := rawB[k]?.getD 0
def R (i : ℕ) := rawR[i]?.getD 0
def L (l : ℕ) := rawL[l]?.getD 0

def field (i l : ℕ) :=
  let v := (Nat.rec (motive := fun _ => List Nat) rows (fun _ z => z.tail) i).headD 0
  v / 2^(75*l)

def V (i l : ℕ) := field i l % 2^32
def U (i l : ℕ) := field i l / 2^32 % 2^36
def J (i l : ℕ) := field i l / 2^68 % 128

def support := ((List.range 71).flatMap fun i =>
  (List.range 25).map (fun l => (i,l))).filter fun m => 0 < U m.1 m.2

theorem length_ok : support.length = 336 := by record_decision
theorem nodup : support.Nodup := by record_decision

theorem ratio_ok (i : Fin 71) :
    (3*(i.val+2)*(i.val+1))^3 * (i.val*3)^(i.val*3)*4^4*10^27 ≤
      8*(i.val*3+4)^(i.val*3+4)*R i.val^3 := by
  revert i; record_decision

theorem tail_ok (l : Fin 25) :
    (l.val*2)^(l.val*2)*10^18 ≤ L l.val^2*(l.val*2+1)^(l.val*2+1) := by
  revert l; record_decision

theorem witnessed (i : Fin 71) (l : Fin 25) :
    let j := J i.val l.val
    B (l.val+1) ≤ V i.val l.val ∨
    j < i.val+1 ∧ B (j+2+l.val)^2*2500 + R j*L l.val ≤
      V i.val l.val^2*2500 := by
  revert i l; record_decision

theorem sq_ok (i : Fin 71) (l : Fin 25) :
    B (l.val+1) ≤ V i.val l.val ∨
    ∃ j : Fin (i.val+1), B (j.val+2+l.val)^2*2500 + R j.val*L l.val ≤
      V i.val l.val^2*2500 := by
  rcases witnessed i l with h|⟨hj,h⟩
  · exact Or.inl h
  exact Or.inr ⟨⟨_,hj⟩,h⟩

theorem cost_ok (i : Fin 71) (l : Fin 25) :
    let v := V i.val l.val
    let x := B (i.val+2+l.val)
    12800353*3*(v+x)^2*10^9*(i.val+1)*(i.val+2) ≤
      4*(282000*10^18*(i.val+1)*(i.val+2)+10^6*U i.val l.val^2)*(x+2*v) := by
  revert i l; record_decision

theorem edge_ok (i : Fin 71) (l : Fin 25) :
    i.val=70 ∨ l.val=24 → U i.val l.val = 0 := by
  revert i l; record_decision

end ThreeSat.Curvature
