module
public import TrackMidpoint.LowWord
import all TrackMidpoint.LowWord
public import TrackMidpoint.LowAggregate
import all TrackMidpoint.LowAggregate
public import TrackPower.Window
import all TrackPower.Window
@[expose] public section


/-! Relate the packed 166×8 tiles to the exact retained matrix used by
the published low-dimensional test. The packed matrix need not be
symmetric because every weighted term uses signed floor division. -/
namespace TrackMidpoint.Low
open ThreeSat Packet Radar Cascade TrackBatch TrackPower.Dense Finset
open TrackPower.Window (FormsOK)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

abbrev FormData := Nat → Nat → Nat → Nat
abbrev Rows := Nat → LowRows.Row

def coordinates (A : Chart) (b : Bool) : Mat := fun k => LowRows.field A k b

def coded (A : Chart) (t : FormData) (i j d : Nat) : Mat :=
  fun k l =>
    LowWord.cell (t k i (2*j)) (t k i (2*j+1))
      (LowRows.field A k false (8*d+l)) (LowRows.field A k true (8*d+l))

def row (M : Rows) (t : FormData) (i j d k : Nat) :=
  let v := M k
  digit 1024 (LowWord.apply (t k i (2*j)) (t k i (2*j+1)) v.re v.im) d

def tile (r : Nat) (M : Rows) (t : FormData) (sx j l d : Nat) :=
  finish r sx (accum r M (row M t (2*j) l d) (row M t (2*j+1) l d))

def SliceOK (r : Nat) (M : Rows) (t : FormData) (sx p z : Nat) :=
  z = tile r M t sx (p/105) (p/21%5) (p%21)

def get (W : Nat → Nat) (x y : Nat) :=
  read (W ((x%5*5+y%5)*21+y/5/8)) (x/5) (y/5%8)

def reduced (A : Chart) (F : Forms) (r : Nat) :=
  Cascade.reduced (Roll.transpose A r 166) (entries A F r 166)

def ReducedOK (A : Chart) (F : Forms) (r : Nat) (J : Mat) :=
  ∀ x < 830, ∀ y < 830, (J x y:Int)-2^127 = reduced A F r x y

theorem row_eq {A : Chart} {F : Forms} {r : Nat} {t : FormData} {M : Rows}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t)
    {i j d : Nat} (hi : i < 10) (hj : j < 5) (hd : d < 21) :
    ∀ k < r, row M t i j d k = Radix.forward 128 8 (coded A t i j d k) := by
  intro k hk
  have h := hm k (lt_of_lt_of_le hk hr)
  rw [row,h.re,h.im]
  exact LowWord.tile_eq (ht k hk i hi (2*j) (by omega)).2
    (ht k hk i hi (2*j+1) (by omega)).2 (h.bound false) (h.bound true) hd

theorem coded_bound {A : Chart} {F : Forms} {r : Nat} {t : FormData} {M : Rows}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t)
    {i j d : Nat} (hi : i < 10) (hj : j < 5) (hd : d < 21) :
    ∀ k < r, ∀ l < 8, coded A t i j d k l ≤ 2^66 := by
  intro k hk l hl
  have h := hm k (lt_of_lt_of_le hk hr)
  exact (LowWord.cell_ok (ht k hk i hi (2*j) (by omega)).2
    (ht k hk i hi (2*j+1) (by omega)).2
    (h.bound false (8*d+l) (by omega)) (h.bound true (8*d+l) (by omega))).1

theorem coded_value {A : Chart} {F : Forms} {r : Nat} {t : FormData} {M : Rows}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t)
    {j w y k : Nat} (hj : j < 5) (hw : w < 2) (hy : y < 830) (hk : k < r) :
    (coded A t (2*j+w) (y%5) (y/5/8) k (y/5%8) : Int)-2^65 =
      weighted (beam A k) (Radar.get F k) j w y := by
  have h := hm k (lt_of_lt_of_le hk hr)
  have hc := ht k hk (2*j+w) (by omega) (2*(y%5)) (by omega)
  have hd := ht k hk (2*j+w) (by omega) (2*(y%5)+1) (by omega)
  have hi : y/5 < 166 := by omega
  have he := (LowWord.cell_ok hc.2 hd.2 (h.bound false (y/5) (by omega))
    (h.bound true (y/5) (by omega))).2
  rw [coded,Nat.div_add_mod,he,add_sub_cancel_right,
    h.value false _ hi,h.value true _ hi,add_sub_cancel_right,add_sub_cancel_right,
    ← hc.1,← hd.1]
  rfl

theorem at_arr {α : Type} [Inhabited α] {i n : Nat} (hi : i < n) (f : Nat → α) :
    Radar.get (Radar.arr n f) i = f i := by
  simp [Radar.get,Radar.arr,Array.getD,hi]

theorem reduced_eq (A : Chart) (F : Forms) (r : Nat)
    {x y : Nat} (hx : x < 830) (hy : y < 830) :
    reduced A F r x y =
      ∑ k ∈ range r, (Linear.val (beam A k).re (x/5) *
          weighted (beam A k) (Radar.get F k) (x%5) 0 y +
        Linear.val (beam A k).im (x/5) *
          weighted (beam A k) (Radar.get F k) (x%5) 1 y) := by
  have hi : x/5 < 166 := by omega
  have hj : x%5 < 5 := by omega
  simp only [reduced,Cascade.reduced,Roll.transpose,entries,Cascade.first,
    show 166*5 = 830 by decide,at_arr hi,at_arr hj,at_arr hy,Roll.col,Linear.exact_tab]
  rw [← sum_add_distrib]
  rfl

theorem limits {A : Chart} {F : Forms} {r : Nat} {t : FormData} {M : Rows}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t)
    {j l d : Nat} (hj : j < 5) (hl : l < 5) (hd : d < 21) :
    Limits r (coordinates A false) (coordinates A true)
      (coded A t (2*j) l d) (coded A t (2*j+1) l d) :=
  ⟨hr,fun k hk i hi => (hm k (lt_of_lt_of_le hk hr)).bound false i (by omega),
    fun k hk i hi => (hm k (lt_of_lt_of_le hk hr)).bound true i (by omega),
    coded_bound hm hr ht (by omega) hl hd,coded_bound hm hr ht (by omega) hl hd⟩

theorem side_ok {A : Chart} {r : Nat} {M : Rows} (hm : LowRows.Correct A M)
    (hr : r ≤ 2600) :
    side r M = Radix.forward 1024 166 (totals r (coordinates A false) (coordinates A true)) :=
  side_eq (fun k hk => (hm k (lt_of_lt_of_le hk hr)).wideRe)
    (fun k hk => (hm k (lt_of_lt_of_le hk hr)).wideIm)

theorem tile_ok {A : Chart} {F : Forms} {r sx : Nat} {t : FormData} {M : Rows}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t) (hs : sx = side r M)
    {j l d : Nat} (hj : j < 5) (hl : l < 5) (hd : d < 21) :
    tile r M t sx j l d = Lanes.rect 166 8 (cells r (coordinates A false) (coordinates A true)
      (coded A t (2*j) l d) (coded A t (2*j+1) l d)) := by
  have h := limits hm hr ht hj hl hd
  refine h.finish_eq (hs.trans (side_ok hm hr)) ?_
  exact accum_eq (fun k hk => (hm k (lt_of_lt_of_le hk hr)).wideRe)
    (fun k hk => (hm k (lt_of_lt_of_le hk hr)).wideIm)
    (row_eq hm hr ht (by omega) hl hd) (row_eq hm hr ht (by omega) hl hd)

theorem reduced_ok {A : Chart} {F : Forms} {r sx : Nat} {t : FormData} {M : Rows} {W : Nat → Nat}
    (hm : LowRows.Correct A M) (hr : r ≤ 2600) (ht : FormsOK F r t) (hs : sx = side r M)
    (hw : Index.Segment (SliceOK r M t sx) 0 525 W) : ReducedOK A F r (get W) := by
  intro x hx y hy
  have hi : x/5 < 166 := by omega
  have hj : x%5 < 5 := by omega
  have hl : y%5 < 5 := by omega
  have hd : y/5/8 < 21 := by omega
  let p := (x%5*5+y%5)*21+y/5/8
  have hs' := Index.atIndex hw p (by unfold p; omega)
  have hdiv : p/21 = x%5*5+y%5 := by unfold p; omega
  have hmid : p/21%5 = y%5 := by
    rw [hdiv,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_mod]
  rw [SliceOK,show p/105 = x%5 by unfold p; omega,
    hmid,show p%21 = y/5/8 by unfold p; omega] at hs'
  have he := (limits hm hr ht hj hl hd).read_eq
    (hs'.trans (tile_ok hm hr ht hs hj hl hd)) hi (show y/5%8 < 8 by omega)
  rw [get,he,reduced_eq A F r hx hy]
  refine sum_congr rfl fun k hk => ?_
  have h := hm k (lt_of_lt_of_le (mem_range.mp hk) hr)
  have h₀ := coded_value hm hr ht hj (show 0 < 2 by decide) hy (mem_range.mp hk)
  have h₁ := coded_value hm hr ht hj (show 1 < 2 by decide) hy (mem_range.mp hk)
  rw [Nat.add_zero] at h₀
  simp only [coordinates,h.value false _ hi,h.value true _ hi,add_sub_cancel_right,
    h₀,h₁]
  rfl

#print axioms reduced_ok
end TrackMidpoint.Low
