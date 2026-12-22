module
public import TrackQuadrature.LogNat
import all TrackQuadrature.LogNat
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


theorem rel_append {α β} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h : List.Forall₂ R a b) (i : List.Forall₂ R c d) : List.Forall₂ R (a++c) (b++d) := by
  induction h with
  | nil => exact i
  | cons h _ ih => exact .cons h ih

theorem rel_flat {α β γ} {R : α → β → Prop} {f : γ → List α} {g : γ → List β}
    (xs : List γ) (h : ∀ i, List.Forall₂ R (f i) (g i)) :
    List.Forall₂ R (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons i _ ih => exact rel_append (h i) ih

theorem rel_map {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {a : List α} {b : List β}
    {f : α → γ} {g : β → δ} (h : List.Forall₂ R a b) (go : ∀ x y, R x y → S (f x) (g y)) :
    List.Forall₂ S (a.map f) (b.map g) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact h.imp go

theorem rel_get {α β} [Inhabited α] [Inhabited β] {R : α → β → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) (hi : i<a.length) :
    R a[i]! b[i]! := by
  have hb : i < b.length := h.length_eq ▸ hi
  rw [getElem!_pos a i hi,getElem!_pos b i hb]
  exact (List.forall₂_iff_get.mp h).2 i hi hb

structure Point where
  x : B
  w : B
  deriving Inhabited, Repr, DecidableEq

def Point.R (a : Point) (p : I × I) := B.R a.x p.1 ∧ B.R a.w p.2
abbrev Points := List Point
abbrev LawR (l : Points) (zs : Law) := List.Forall₂ Point.R l zs

def sample (r : Trial) : Points :=
  r.atoms.map fun p => ⟨B.r p.1 r.xden,B.r p.2 r.wden⟩

theorem sample_ok {r : Trial} (h : 0 < r.xden ∧ 0 < r.wden) : LawR (sample r) (atoms r) := by
  unfold LawR sample atoms
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact fun _ _ => ⟨B.R.r _ _ h.1,B.R.r _ _ h.2⟩

def expand : Points → ℕ → Points
  | [],d => if d=0 then [⟨B.o,B.o⟩] else []
  | a::xs,d => (List.range (d+1)).flatMap fun i =>
      let p := a.x.power i
      let w := (a.w.power i).stretch (choose d i)
      (expand xs (d-i)).map fun b => ⟨p.times b.x,w.times b.w⟩

theorem expand_ok {l : Points} {zs : Law} (h : LawR l zs) (d : ℕ) :
    LawR (expand l d) (products zs d) := by
  induction h generalizing d with
  | nil =>
    rw [expand,products]
    split
    · exact .cons ⟨B.R.o,B.R.o⟩ .nil
    · exact .nil
  | @cons a p _ _ h _ ih =>
    obtain ⟨x,w⟩ := p
    rw [expand,products]
    apply rel_flat
    intro i
    exact rel_map (ih (d-i)) fun _ _ hu =>
      ⟨(h.1.power i).times hu.1,((h.2.power i).stretch _).times hu.2⟩

def ev (l : Points) (f : B → B) :=
  l.foldl (fun s a => s.plus (a.w.times (f a.x))) B.z
def mom (l : Points) (n : ℕ) := ev l (fun x => x.power n)

theorem ev_ok {l : Points} {zs : Law} (h : LawR l zs) {f : B → B} {g : I → I}
    (go : ∀ a ∈ l, ∀ x, B.R a.x x → B.R (f a.x) (g x)) : B.R (ev l f) (expectation zs g) := by
  suffices hh : ∀ q z, B.R q z → B.R
      (l.foldl (fun s a => s.plus (a.w.times (f a.x))) q)
      (zs.foldl (fun s a => add s (mul a.2 (g a.1))) z) from hh B.z zero B.R.z
  induction h with
  | nil => exact fun _ _ hs => hs
  | cons h _ ih =>
    intro q z hq
    exact ih (fun a ha => go a (List.mem_cons_of_mem _ ha)) _ _
      (hq.plus (h.2.times (go _ List.mem_cons_self _ h.1)))

theorem mom_ok {l : Points} {zs : Law} (h : LawR l zs) (n : ℕ) :
    B.R (mom l n) (moment zs n) := ev_ok h fun _ _ _ hx => hx.power n

def cost (two : A) (x : B) := (B.logNegWith two (B.o.minus x)).asB
def costOK (two : A) (x : B) :=
  let v := B.o.minus x
  Nat.ble (x.h+1) U && v.logNegOK && (B.logNegWith two v).isPos

theorem cost_ok {two : A} (ht : A.R two ln2) {a : B} {x : I} (hx : B.R a x)
    (h : costOK two a = true) : B.R (cost two a) (logCost x) := by
  simp only [costOK,Bool.and_eq_true,Nat.ble_eq] at h
  have hv := B.R.o.minus hx (show a.h ≤ U by omega)
  exact (hv.logNeg ht h.1.2).asB h.2

def field (l : Points) :=
  ev l fun x => (x.times x).quo (B.o.minus x)

theorem field_ok {l : Points} {zs : Law} (h : LawR l zs) {a : B} {x : I} (hx : B.R a x)
    {two : A} (checks : l.all (fun p => costOK two p.x) = true) :
    B.R (a.times (field l)) (fieldCap zs x) := by
  apply hx.times
  apply ev_ok h
  intro p hp z hz
  have c := List.all_eq_true.mp checks p hp
  simp only [costOK,Bool.and_eq_true,Nat.ble_eq] at c
  apply (hz.times hz).quo (B.R.o.minus hz (show p.x.h ≤ U by omega))
  change 0 < U - p.x.h
  omega

end TrackQuadrature
