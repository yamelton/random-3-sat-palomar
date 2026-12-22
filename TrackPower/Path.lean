module
public import TrackPower.Feed
import all TrackPower.Feed
@[expose] public section


/-! Composition with the exact two matrix contractions in each direction.
The band constants and source grid are parameters of these statements. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def source (c : Columns) (p : Radix.Data) (j : ℕ) :=
  divide (prod 166 47 54 p (c j))

def MatchTape (x : Tape) (a : Radix.Data) : Prop := x = ⟨a.word,a.total,0⟩

def FeedOK (c : Columns) (p : PackedBeam) (a : Duet) : Prop :=
  MatchTape (Tape.make (source c p.re) 7 0 91) a.1 ∧
  MatchTape (Tape.make (source c p.im) 7 0 91) a.2

theorem feed {F : Phase.Table} {c : Columns} {p : PackedBeam} {k : ℕ} {a : Duet}
    (hc : BundleOK F c) (hk : k < frontData.size)
    (hp : Agreement 166 (beam frontData k) p)
    (ha : FeedOK c p a) :
    PairOK true 50 a (Roll.pass 91 (Radar.get (prepare 166 frontData) k)
      (Roll.bundle 166 91 (Roll.first F))) := by
  have hw : Safe 166 47 54 := by constructor <;> decide
  have hb := beam_at hk hp
  exact ⟨Tape.wire _ _ _ _ (by decide)
    (fun _ hj => in_eq hw hb.1 (bundle_at hc hj)) _ ha.1,
    Tape.wire _ _ _ _ (by decide)
    (fun _ hj => in_eq hw hb.2 (bundle_at hc hj)) _ ha.2⟩

def rolled (s k : ℕ) (F : Phase.Table) :=
  Roll.roll s (Radar.get (prepare 166 frontData) k)
    (Roll.bundle 166 91 (Roll.first F)) (prepare 91 rearData)

def proj (a : Duet) (q : PackedBeam) := divide (deltaProd 91 (bars q) a)

theorem projection {F : Phase.Table} {c : Columns} {p q : PackedBeam} {k l s : ℕ} {a : Duet}
    (hc : BundleOK F c) (hk : k < frontData.size)
    (hp : Agreement 166 (beam frontData k) p) (ha : FeedOK c p a)
    (hq : Agreement 91 (beam rearData l) q) (hl : l < s) (hs : s ≤ rearData.size) :
    val (rolled s k F) l = (proj a q).val := by
  have hw : Safe 91 47 50 := by constructor <;> decide
  rw [rolled,Roll.roll,val_tab _ hl]
  exact (outer_swap hw (beam_at (lt_of_lt_of_le hl hs) hq) (feed hc hk hp ha)).symm

def secondary (M : ℕ → Cols.Pair) (s : ℕ) (v : Radix.Data) (b : Bool) (j : ℕ) :=
  divide (prod s 47 50 (((M j).get b).take s |>.data false) v)

def AlphaOK (s : ℕ) (v : Radix.Data) (alpha : Big) : Prop :=
  Radix.Represents true 128 s (2^50) (2^51) v (val alpha)

theorem secondary_eq {M : ℕ → Cols.Pair} {s j : ℕ} {v : Radix.Data} {alpha : Big}
    (hc : Cols.Correct 91 rearData M) (hs : 0 < s) (hu : s ≤ 11200)
    (ha : s ≤ rearData.size) (hv : AlphaOK s v alpha) (hj : j < 91) :
    let y := Roll.transposeRow 91 alpha (Roll.transpose rearData s 91)
    (secondary M s v false j).val = val y.1 j ∧
    (secondary M s v true j).val = val y.2 j := by
  have hw := safe _ hs hu
  have hp := cols_at hc ha hu hj
  have he : Wire true 50 v (split s radix alpha) := ⟨_,rfl,hv⟩
  simp only [Roll.transposeRow,val_tab _ hj]
  exact ⟨in_swap hw hp.1 he,in_swap hw hp.2 he⟩

def Both (g : ℕ → Big × Big) (i j : ℕ) (b : Bool) :=
  val (bif b then (g i).2 else (g i).1) j

def DualLines (y : ℕ → Big × Big) (r : ℕ) (d : ℕ → ℕ → Bool → Z) : Prop :=
  ∀ i < r, ∀ j < 91, ∀ b, (d i j b).val = Both y i j b

def MixOK (r : ℕ) (d : ℕ → ℕ → Bool → Z) (t : ℕ → Duet) : Prop :=
  ∀ j < 91, MatchTape (Tape.make (fun i => d i j false) 12 0 r) (t j).1 ∧
    MatchTape (Tape.make (fun i => d i j true) 12 0 r) (t j).2

theorem mix {r j : ℕ} {y : ℕ → Big × Big} {d : ℕ → ℕ → Bool → Z} {t : ℕ → Duet}
    (hd : DualLines y r d) (ht : MixOK r d t) (hj : j < 91) (hu : r ≤ 2600) :
    PairOK true 50 (t j) (Radar.get (Roll.columns r 91 y) j) := by
  rw [Roll.columns,peek _ hj]
  exact ⟨Tape.wire _ _ _ _ (by omega)
    (fun i hi => hd i hi j hj false) _ (ht j hj).1,
    Tape.wire _ _ _ _ (by omega)
    (fun i hi => hd i hi j hj true) _ (ht j hj).2⟩

def finalStep (M : ℕ → Cols.Pair) (r : ℕ) (t : ℕ → Duet) (i j : ℕ) :=
  divide (deltaProd r (takeCol M r i) (t j))

def FinalOK (M : ℕ → Cols.Pair) (r : ℕ) (t : ℕ → Duet) (z : Mat) : Prop :=
  ∀ i < 166, ∀ j < 91, loss 62 (finalStep M r t i j) = 0 ∧
    z i j = offset 62 (finalStep M r t i j)

theorem dual_ok {M : ℕ → Cols.Pair} {r : ℕ} {y : ℕ → Big × Big} {d : ℕ → ℕ → Bool → Z}
    {t : ℕ → Duet} {z : Mat}
    (hc : Cols.Correct 166 frontData M) (hr : 0 < r) (hu : r ≤ 2600)
    (ha : r ≤ frontData.size) (hd : DualLines y r d) (ht : MixOK r d t)
    (hz : FinalOK M r t z) : DualOK (Roll.back r 166 91 frontData y) z := by
  intro i hi j hj
  have he := (offset_eq (hz i hi j hj).1).2
  rw [Limit.atX,Roll.back,peek _ hi,val_tab _ hj,(hz i hi j hj).2,he,
    add_sub_cancel_right]
  exact (outer_eq (safe _ hr (by omega)) (cols_at hc ha (by omega) hi)
    (mix hd ht hj hu)).symm

end TrackPower.Window

