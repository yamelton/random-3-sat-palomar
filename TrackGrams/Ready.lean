module
public import TrackGrams.Schur
import all TrackGrams.Schur
public import TrackGrams.FamilyProof
import all TrackGrams.FamilyProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem finish_run {k code T count : ℕ} {c : Catalog}
    {f : ℕ → Frame} {s : ℕ → Slice} {u : ℕ → ℕ} {a : ℕ → RawEntry} {g : ℕ → Steps}
    {task : ℕ → Task}
    (h : c.OK) (t : T=8 ∨ T=12) (d : code<3)
    (K : ∀ i, (task i).k=k)
    (F : ∀ i<count, frameAccept (task i) (f i)=true)
    (S : Table.Valid Slice (sliceTest T c.nodes f) 0 (count*span T) s)
    (U : Table.Valid ℕ (packTest code T f s c.weights) 0 (count*8*T) u)
    (M : Table.Valid RawEntry (matrixTest ((Run.mk code T f s u).trial c)) 0 (153*count) a)
    (P : Table.Valid Steps (trialPivot k f a) 0 count g) :
    (Run.mk code T f s u).Finished c count a task := by
  refine ⟨⟨⟨h,d,t⟩,S,U⟩,F,M,?_⟩
  intro i hi
  rw [K]
  exact pivot_exact (P _ (Nat.zero_le _) hi)

theorem proof_five {c : Catalog} {f : ℕ → Frame} {s : ℕ → Slice}
    {u : ℕ → ℕ} {a : ℕ → RawEntry} {g : ℕ → Steps}
    (h : c.OK)
    (F : Table.Valid Frame fiveAccept 0 2 f)
    (S : Table.Valid Slice (sliceTest 8 c.nodes f) 0 130 s)
    (U : Table.Valid ℕ (packTest 2 8 f s c.weights) 0 128 u)
    (M : Table.Valid RawEntry (matrixTest ((Run.mk 2 8 f s u).trial c)) 0 306 a)
    (P : Table.Valid Steps (trialPivot 5 f a) 0 2 g) :
    decide (certifiedBlocks 5 2=true)=true := by
  have E := finish_run (count:=2) (task:=fiveTask) h (Or.inl rfl) (by decide : 2<3)
    (fun _ => rfl) (fun i hi => F i (Nat.zero_le _) hi) S U M P
  exact finish_five E rfl rfl

end TrackGrams
