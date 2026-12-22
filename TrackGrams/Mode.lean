module
public import TrackGrams.High
import all TrackGrams.High
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

theorem g_advance (n j : ℕ) :
    (if j=0 && n=0 then recipPos pi else mul (g n j) (gRatio n j)) = g (n+2) j := by
  rw [gNext,Bool.and_comm]

def NodesAt (n k : ℕ) (a : Array Node) := a.size=k ∧ ∀ j < k, a[j]! = node n j

theorem node_push {n j : ℕ} {a : Array Node} (h : NodesAt n j a) :
    NodesAt n (j+1) (a.push (node n j)) := by
  refine ⟨by rw [Array.size_push,h.1],?_⟩
  intro i hi
  by_cases lt : i < j
  · rw [get_push_lt _ (by rw [h.1]; exact lt),h.2 i lt]
  have e : i=j := by omega
  subst i
  rw [← h.1,get_push_eq]

structure ModeAt (n j : ℕ) (s : ModeState) : Prop where
  band : BandRow n (j-65) s.fst
  weights : GAt (n+2) j s.snd.fst
  nodes : NodesAt n (min j 65) s.snd.snd

theorem eta_node (x : Node) : (⟨x.coeff,x.curv,x.tail,x.weights⟩:Node) = x := rfl

theorem Data.mode_progress {n : ℕ} {special gs : Box} (D : Data)
    (hs : HarmAt 256 special) (hn : n ≤ 18) (hg : GAt n 513 gs) :
    ModeAt n 513 (buildMode 64 segments special gs n 64) := by
  apply continuing
  · refine ⟨⟨Array.size_replicate,?_⟩,⟨rfl,by simp⟩,⟨rfl,by simp⟩⟩
    intro r hr
    change (Array.replicate 64 zero)[r]! = SiteQuadrature.sum 0 _
    rw [get_rep _ hr,sum_zero]
  intro j hj s P
  simp only [modeStep,hg.2 j hj,←gw.eq_def,g_advance]
  by_cases low : j ≤ 64
  · simp only [D.low_end hs hn low,if_pos low,← ref_tail]
    have A := P.nodes
    rw [min_eq_left (by omega : j ≤ 65)] at A
    refine ⟨_,rfl,?_,g_push P.weights,?_⟩
    · simpa only [show j+1-65=j-65 by omega] using P.band
    · have X := node_push A
      generalize node n j = z at X ⊢
      rw [min_eq_left (by omega : j+1 ≤ 65)]
      exact X
  · have H := D.high_progress (n:=n) hs (show 64<j by omega) (by omega) P.band.1
    generalize cell 64 segments special (gw n j) n j 64 s.fst = a at H ⊢
    rcases a with ⟨z,x,y,t,u⟩
    rw [if_neg low]
    refine ⟨_,rfl,band_row_next (by omega) P.band H.2,g_push P.weights,?_⟩
    simpa only [min_eq_right (by omega : 65 ≤ j),min_eq_right (by omega : 65 ≤ j+1)] using P.nodes

def refMode (n : ℕ) : Mode :=
  ⟨Array.ofFn (fun j : Fin 65 => node n j.val),highRow n⟩

theorem node_array_end {n : ℕ} {a : Array Node} (P : NodesAt n 65 a) :
    a = (refMode n).nodes := by
  refine arr_eq (P.1.trans (by simp [refMode])) ?_
  intro r hr
  have H := hr.trans_eq P.1
  simp only [refMode,get_ofFn _ H,P.2 r H]

theorem Data.mode_end {n : ℕ} {special gs : Box} (D : Data)
    (hs : HarmAt 256 special) (hn : n ≤ 18) (hg : GAt n 513 gs) :
    ∃ next, buildMode 64 segments special gs n 64 =
      ⟨highRow n,next,(refMode n).nodes⟩ ∧ GAt (n+2) 513 next := by
  have P := D.mode_progress hs hn hg
  generalize buildMode 64 segments special gs n 64 = s at P ⊢
  rcases s with ⟨a,b,c⟩
  have A : a=highRow n := band_row_end P.band
  have C : c=(refMode n).nodes := node_array_end P.nodes
  exact ⟨b,by rw [A,C],P.weights⟩

def TablesAt (n : ℕ) (a : Array Mode) := a.size=n ∧ ∀ k < n, a[k]! = refMode k

theorem table_push {n : ℕ} {a : Array Mode} (h : TablesAt n a) :
    TablesAt (n+1) (a.push (refMode n)) := by
  refine ⟨by rw [Array.size_push,h.1],?_⟩
  intro i hi
  by_cases lt : i < n
  · rw [get_push_lt _ (by rw [h.1]; exact lt),h.2 i lt]
  have e : i=n := by omega
  subst i
  rw [← h.1,get_push_eq]

structure FullAt (n : ℕ) (s : FullState) : Prop where
  even : GAt (if n%2=0 then n else n+1) 513 s.fst
  odd : GAt (if n%2=0 then n+1 else n) 513 s.snd.fst
  tables : TablesAt n s.snd.snd

theorem Data.full_end {special gs0 gs1 : Box} (D : Data)
    (hs : HarmAt 256 special) (ha : GAt 0 513 gs0) (hb : GAt 1 513 gs1) :
    FullAt 19 (buildAll 64 segments special gs0 gs1 18 64) := by
  apply continuing
  · exact ⟨ha,hb,rfl,by simp⟩
  intro n hn s P
  have A := P.even
  have B := P.odd
  by_cases even : n%2=0
  · rw [if_pos even] at A B
    obtain ⟨next,E,G⟩ := D.mode_end hs (by omega : n ≤ 18) A
    simp only [fullStep,if_pos even,E]
    refine ⟨_,rfl,?_,?_,table_push P.tables⟩
    · simpa only [if_neg (by omega : ¬ (n+1)%2=0)] using G
    · simpa only [if_neg (by omega : ¬ (n+1)%2=0)] using B
  · rw [if_neg even] at A B
    obtain ⟨next,E,G⟩ := D.mode_end hs (by omega : n ≤ 18) B
    simp only [fullStep,if_neg even,E]
    refine ⟨_,rfl,?_,?_,table_push P.tables⟩
    · simpa only [if_pos (by omega : (n+1)%2=0)] using A
    · simpa only [if_pos (by omega : (n+1)%2=0)] using G

def refTables := Array.ofFn (fun n : Fin 19 => refMode n.val)

theorem Data.tables_eq (D : Data) : kernelsFor orders segments 18 64 = refTables := by
  rw [kernels_repr,D.orders_size]
  have S := seed_good
  have H := D.harm_good
  unfold tablesRaw
  generalize seedPair = a at S ⊢
  generalize harmSeed segments = b at H ⊢
  rcases a with ⟨u,v⟩
  rcases b with ⟨z,w⟩
  dsimp only
  have T := D.full_end H S.1 S.2
  generalize buildAll 64 segments w u v 18 64 = s at T ⊢
  rcases s with ⟨x,y,t⟩
  change t=refTables
  refine arr_eq (T.tables.1.trans (by simp [refTables])) ?_
  intro i hi
  have h := hi.trans_eq T.tables.1
  simp only [refTables,get_ofFn _ h]
  exact T.tables.2 i h

end TrackGrams
