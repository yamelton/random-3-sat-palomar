module
public import TrackGrams.AverageMode
import all TrackGrams.AverageMode
public import TrackGrams.WeightProof
import all TrackGrams.WeightProof
public import TrackGrams.CoefficientFormal
import all TrackGrams.CoefficientFormal
public import TrackGrams.GramEntries
import all TrackGrams.GramEntries
public import TrackGrams.SliceProof
import all TrackGrams.SliceProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Catalog where
  nodes : ℕ → RawNode
  gram : ℕ → RawGram
  averages : ℕ → Averages
  weights : ℕ → ℕ

structure Catalog.OK (d : Catalog) : Prop where
  nodes : Table.Valid RawNode acceptsRaw 0 6153 d.nodes
  gram : GramOK d.gram
  averages : AveragesOK (getAvg d.averages)
  weights : WeightOK d.weights

structure Work where
  book : Catalog
  code : ℕ
  T : ℕ

def Work.dim (w : Work) := gramDim w.code
def Work.cells (w : Work) := mesh*w.T
def Work.len (w : Work) (n : ℕ) := if n=8 then 0 else w.cells
def Work.node (w : Work) (n j : ℕ) := rawNode (w.book.nodes (769*n+j))
def Work.gram (w : Work) (n : ℕ) := (w.book.gram (8*w.code+n)).matrix w.dim
def Work.avg (w : Work) (n j r : ℕ) := getAvg w.book.averages n j r
def Work.vector (w : Work) (n j : ℕ) := row (fun r => (w.avg n j r).value) w.dim
def Work.weight (w : Work) (n j : ℕ) := getWeight w.book.weights n j

def Work.mode (w : Work) (n : ℕ) : ModeTables :=
  let v := row (w.node n) (w.len n+1)
  if n=8 then ⟨v,#[],#[],#[]⟩ else
    ⟨v,w.gram n,row (w.vector n) w.cells,row (fun j => point (w.weight n j)) w.cells⟩

def Work.tables (w : Work) := row w.mode 9

structure Work.OK (w : Work) : Prop where
  book : w.book.OK
  code : w.code<3
  duration : w.T=8 ∨ w.T=12

theorem Work.OK.dim {w : Work} (h : w.OK) : 0<w.dim ∧ w.dim≤17 := by
  unfold Work.dim gramDim
  split_ifs <;> decide

theorem Work.OK.cells {w : Work} (h : w.OK) : w.cells ≤ 768 := by
  unfold Work.cells
  rcases h.duration with e|e <;> rw [e] <;> decide

theorem Work.OK.nodeData {w : Work} (h : w.OK) {n : ℕ} (hn : n<9) :
    tabulateM (w.len n+1) (coefficientNode n) = some (row (w.node n) (w.len n+1)) := by
  apply tabulate_ok
  intro i hi
  have K := h.cells
  have R : i<769 ∧ 769*n+i<6153 := by
    unfold Work.len at hi
    split at hi <;> omega
  exact nodes_literal h.book.nodes R.1 R.2

theorem Work.OK.modeData {w : Work} (h : w.OK) {n : ℕ} (hn : n<9) :
    modeTables n w.T w.dim = some (w.mode n) := by
  have C : 4*w.T^2+n^2 ≤ 4*(headSize*(n+2)+1) := by
    have H : n^2 ≤ 64 := Nat.pow_le_pow_left (show n≤8 by omega) 2
    have U : w.T^2 ≤ 144 := Nat.pow_le_pow_left (show w.T≤12 by have := h.duration; omega) 2
    unfold headSize
    omega
  have H := h.nodeData hn
  unfold Work.len Work.cells at H
  simp only [modeTables,guard,if_pos C,pure_bind,H,Option.bind_eq_bind,Option.bind_some]
  by_cases z : n=8
  · simp only [z,if_true,Work.mode,Work.len]
    rfl
  have X : n<8 := by omega
  have G := h.book.gram.good _ h.code n X
  have A := h.book.averages.mode X h.dim.2 h.cells
  have W := h.book.weights.good _ X _ h.cells
  change modeGram n w.dim=w.gram n ∧ (modeGram n w.dim).all ok=true at G
  change modeAverages n w.dim (mesh*w.T)=row (w.vector n) w.cells ∧
    (modeAverages n w.dim (mesh*w.T)).all (·.all ok)=true at A
  change (modeWeights n (mesh*w.T)).all pos=true ∧
    (modeWeights n (mesh*w.T)).map lowerPt=row (fun j => point (w.weight n j)) w.cells at W
  simp only [if_neg z,G.2,A.2,W.1,Bool.true_and,guard,if_true,pure_bind,
    Option.bind_eq_bind,Option.bind_some]
  rw [G.1,A.1,W.2]
  simp only [Work.mode,Work.len,if_neg z,Work.cells]
  rfl

theorem Work.OK.tables {w : Work} (h : w.OK) :
    fourierTables w.T w.dim=some w.tables := by
  have T := h.duration
  have U : (0<w.T && w.T≤12 && 0<w.dim && w.dim≤ maxDim)=true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,maxDim]
    exact ⟨⟨⟨by omega,by omega⟩,h.dim.1⟩,decide_eq_true h.dim.2⟩
  simp only [fourierTables,U,guard,if_true,pure_bind,Option.bind_eq_bind,Option.bind_some]
  exact tabulate_ok (fun _ i => h.modeData i)

end TrackGrams
