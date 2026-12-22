module
public import TrackGrams.Panel
import all TrackGrams.Panel
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem point_test {x : I} {m : ℕ} (h : pointTest x m=true) : x=point m := by
  obtain ⟨l,u⟩ := of_decide_eq_true h
  exact ibox_eq l u

theorem panel_index {k i : ℕ} (v : TrackPanels.Valid k) (h : i < TrackPanels.count k) :
    Panel.index k i<20 ∧ Panel.k (Panel.index k i)=k ∧
    TrackPanels.hull k (Panel.start (Panel.index k i)) = TrackPanels.hull k i := by
  rcases v.small with rfl|rfl <;>
    norm_num [TrackPanels.count,TrackPanels.hull,TrackPanels.base,smallStride,
      Panel.index,Panel.k,Panel.start] at *
  · rw [if_pos (show i/10<4 by omega),show i/10*10/10=i/10 by omega]
    simp
    omega
  · omega

structure PanelMatches (p : Panel) (k i : ℕ) : Prop where
  lower : ∀ j < headSize, TrackPanels.bottom (TrackPanels.hull k i) j=p.lower j
  upper : ∀ j < headSize, TrackPanels.top k (TrackPanels.hull k i) j=p.upper j

theorem panel_match {k i : ℕ} {u : ℕ → Panel}
    (H : Table.Valid Panel panelCheck 0 20 u)
    (v : TrackPanels.Valid k) (h : i < TrackPanels.count k) :
    PanelMatches (u (Panel.index k i)) k i := by
  obtain ⟨lt,kk,hh⟩ := panel_index v h
  have E := H _ (Nat.zero_le _) lt
  simp only [panelCheck,kk,hh] at E
  constructor
  · intro j hj
    have X := (Bool.and_eq_true_iff.mp (test_all E j hj)).1
    rw [(OrbitPanel.tables_exact.segs j hj).2] at X
    exact point_test X
  · intro j hj
    have X := (Bool.and_eq_true_iff.mp (test_all E j hj)).2
    rw [(OrbitPanel.tables_exact.segs j hj).2] at X
    exact point_test X

def Panel.total (p : Panel) : ℕ → I
  | 0 => zero
  | j+1 => add (p.total j) (p.lower j)

def Panel.tail (p : Panel) (k : ℕ) :=
  overNat (mul (powI (p.upper (headSize-1)) (k-2))
    (sub (sub (inverseCap k) one) (p.total headSize))) 2

def Panel.block (p : Panel) (k i : ℕ) : MomentBounds :=
  let s := TrackPanels.base k i
  let n := smallStride k
  ⟨s+1,s+n,TrackPanels.endpoint k s,TrackPanels.endpoint k (s+n),
    row p.lower headSize,row p.upper headSize,upperPt (p.tail k),inverseCap k⟩

theorem PanelMatches.total {p : Panel} {k i : ℕ} (h : PanelMatches p k i)
    {n : ℕ} (hn : n≤headSize) :
    TrackPanels.total (TrackPanels.hull k i) n = p.total n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TrackPanels.total,Panel.total,ih (by omega),h.lower _ hn]

theorem PanelMatches.tail {p : Panel} {k i : ℕ} (h : PanelMatches p k i) :
    TrackPanels.tail k (TrackPanels.hull k i)=p.tail k := by
  rw [TrackPanels.tail,TrackPanels.last,h.total le_rfl,h.upper _ (by decide),Panel.tail]

theorem PanelMatches.block {p : Panel} {k i : ℕ} (h : PanelMatches p k i) :
    TrackPanels.block k i = p.block k i := by
  have L : TrackPanels.tab (TrackPanels.bottom (TrackPanels.hull k i)) headSize =
      row p.lower headSize := by
    refine arr_eq (Array.size_ofFn.trans (row_size _ _).symm) ?_
    intro j hj
    have H := hj.trans_eq Array.size_ofFn
    rw [TrackPanels.tab_get _ H,row_get _ H,h.lower j H]
  have U : TrackPanels.tab (TrackPanels.top k (TrackPanels.hull k i)) headSize =
      row p.upper headSize := by
    refine arr_eq (Array.size_ofFn.trans (row_size _ _).symm) ?_
    intro j hj
    have H := hj.trans_eq Array.size_ofFn
    rw [TrackPanels.tab_get _ H,row_get _ H,h.upper j H]
  simp only [TrackPanels.block,TrackPanels.output,Panel.block,L,U,h.tail]

end TrackGrams
