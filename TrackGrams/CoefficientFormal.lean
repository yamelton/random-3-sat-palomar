module
public import TrackGrams.GramNode
import all TrackGrams.GramNode
public import TrackGrams.OptionSweep
import all TrackGrams.OptionSweep
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

abbrev NodeState := MProd PairI (Array ℤ)

def nodeStep (n j h : ℕ) (s : NodeState) : Option (ForInStep NodeState) := do
  let b := (mesh*h:ℤ)-(mesh/2)*n
  let den := mesh*(h+1)
  let a := s.fst
  let z : PairI :=
    ⟨overNat (add (signedScale a.re b) (scale a.im j)) den,
      overNat (sub (signedScale a.im b) (scale a.re j)) den⟩
  guard (ok z.re && ok z.im)
  return .yield ⟨z,s.snd.push z.re.hi⟩

def nodeInit : NodeState := ⟨⟨one,zero⟩,Array.mkEmpty headSize⟩

def nodeEnd (s : NodeState) : Option CoeffNode := do
  let norm := tailNorm s.fst
  guard (ok norm)
  return ⟨s.snd,norm.hi⟩

theorem node_repr (n j : ℕ) :
    coefficientNode n j =
      (forIn (m:=Option) [:256] nodeInit (nodeStep n j) >>= nodeEnd) := by
  rfl

def reUpper (n j : ℕ) (i : ℕ) := (meshValue 8 n j (i+1)).re.hi

def nodeAt (n j h : ℕ) : NodeState :=
  ⟨meshValue 8 n j h,row (reUpper n j) h⟩

theorem node_step (n j h : ℕ) (D : MeshDomain 8 n j) :
    nodeStep n j h (nodeAt n j h) = some (.yield (nodeAt n j (h+1))) := by
  have B : (mesh*h:ℤ)-(mesh/2)*n = meshFactor 8 h n := by
    simp only [mesh,meshFactor,Nat.cast_ofNat,Nat.cast_mul]
    norm_num
  have E : mesh*(h+1)=meshDen 8 h := by unfold mesh meshDen; omega
  have P := D.value_cap (h+1)
  have Y : meshNext 8 n j h (meshValue 8 n j h) = meshValue 8 n j (h+1) := by rw [meshValue]
  unfold meshNext at Y
  have YR := congrArg PairI.re Y
  have YI := congrArg PairI.im Y
  dsimp only at YR YI
  simp only [nodeStep,nodeAt,B,E,Y,YR,YI,P.1.1,P.2.1,Bool.true_and,guard,if_true,pure_bind,
    row_succ,reUpper]
  rfl

theorem node_run (n j : ℕ) (D : MeshDomain 8 n j) :
    forIn (m:=Option) [:256] nodeInit (nodeStep n j) = some (nodeAt n j 256) := by
  let P (h : ℕ) (s : NodeState) := s=nodeAt n j h
  have B : P 0 nodeInit := by
    simp only [P,nodeInit,nodeAt,meshValue,row_zero]
    rfl
  have S (h : ℕ) (_ : h < 256) (s : NodeState) (p : P h s) :
      ∃ y, nodeStep n j h s = some (.yield y) ∧ P (h+1) y := by
    change s=_ at p
    exact ⟨_,p.symm ▸ node_step n j h D,rfl⟩
  obtain ⟨a,A,T⟩ := accumulating P 256 nodeInit (nodeStep n j) B S
  exact A.trans (congrArg some T)

theorem node_term {i : ℕ} {v : RawNode} (hi : i < 6153) (h : acceptsRaw i v=true) :
    coefficientNode (i/769) (i%769) = some (rawNode v) := by
  have D : MeshDomain 8 (i/769) (i%769) := ⟨by decide,by omega,by omega⟩
  have V := D.value_cap 256
  have H := (norm_eq (D.last (le_refl 256)) V.1.1 V.2.1).1
  obtain ⟨R,T⟩ := raw_correct hi h
  have X : row (reUpper (i/769) (i%769)) 256 = (rawNode v).reUpper := by
    refine arr_eq ?_ ?_
    · simp only [row_size,rawNode,Array.size_ofFn]
    intro k hk
    have H := hk.trans_eq (row_size _ _)
    rw [row_get _ H]
    exact (R k H).symm
  rw [node_repr,node_run _ _ D]
  simp only [Option.bind_eq_bind,Option.bind_some,nodeEnd,nodeAt,H,guard,if_true,pure_bind,X,← T]
  rfl

theorem nodes_literal {t : ℕ → RawNode} (H : Table.Valid RawNode acceptsRaw 0 6153 t)
    {n j : ℕ} (hj : j < 769) (hi : 769*n+j < 6153) :
    coefficientNode n j = some (rawNode (t (769*n+j))) := by
  have E := node_term hi (H _ (Nat.zero_le _) hi)
  rw [show (769*n+j)/769=n by omega,show (769*n+j)%769=j by omega] at E
  exact E

#print axioms nodes_literal
end TrackGrams
