module
public import ThreeSat.Network.Finite
import all ThreeSat.Network.Finite
@[expose] public section


/-! No history labels have to be transmitted. Synchronous inspection
of the ordered sockets recovers another generation in each round. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

def clause : Board := ⟨3,default⟩

structure Canonical (F : Frame) : Prop where
  fixed : F.vertex false = Law.pure clause
  tidy : ∀ a, 0 < (F.vertex true).atom a → Law.Padded a.ports a.sign

def Agree (n : ℕ) (a c : Star) :=
  a.1 = c.1 ∧ ∀ i ∈ a.1.ports, (a.2 i).cut n = (c.2 i).cut n

theorem Agree.out {n d : ℕ} {a c : Star} (h : Agree n a c) (hd : n+1 ≤ d) (i : ℕ) :
    (branch d ⟨a.1,i⟩ a.2).cut (n+1) = (branch d ⟨c.1,i⟩ c.2).cut (n+1) := by
  rw [restrict_branch hd,restrict_branch hd,branch_succ,branch_succ,← h.1]
  exact congrArg (Hist.node _) (Law.trim_congr fun j hj => h.2 j (mem_of_mem_erase hj))

namespace Plant
variable {G : Plant} {b : Bool}

theorem Agree.done {a c : G.A b} (h : Agree G.depth a.val c.val) : a = c := by
  have ha := G.class_pos a.2
  have hc := G.class_pos c.2
  apply Subtype.ext
  apply Prod.ext h.1
  have he := hc.2.1
  rw [← h.1] at he
  refine ha.2.1.ext he fun i hi => ?_
  have hi' : i ∈ c.val.1.ports := h.1 ▸ hi
  exact (G.valid_hist (ha.2.2 i hi)).symm.trans ((h.2 i hi).trans (G.valid_hist (hc.2.2 i hi')))

theorem shares {a : G.A true} {c : G.A false} {i : ℕ} (hi : i < a.val.1.n)
    {j : Fin 3} (h : G.exposed a i = G.exposed c j.val) :
    a.val.2 i = branch G.depth ⟨c.val.1,j.val⟩ c.val.2 ∧
    c.val.2 j.val = branch G.depth ⟨a.val.1,i⟩ a.val.2 := by
  have hj : j.val ∈ c.val.1.ports := mem_range.mpr (by rw [G.three_at]; exact j.2)
  have he := congrArg Subtype.val h
  rw [G.val_exposed a (mem_range.mpr hi),G.val_exposed c hj] at he
  exact ⟨congrArg Prod.snd he,(congrArg Prod.fst he).symm⟩

theorem fixed_board (h : Canonical G.toFrame) (a : G.A false) : a.val.1 = clause := by
  have he := (G.class_pos a.2).1
  by_contra hn
  simp [h.fixed,Law.atom,Law.mass,Ne.symm hn] at he

theorem readable (h : Canonical G.toFrame) : G.format.D.Readable := by
  intro R S hR hS
  have ha (a a' : G.A true) (hr : R a a') : a.val.1 = a'.val.1 := by
    rcases hR a a' hr with e|⟨he,_,hi⟩
    · rw [e]
    change a.val.1.n = a'.val.1.n at he
    have hg := h.tidy _ (G.class_pos a.2).1
    have hf := h.tidy _ (G.class_pos a'.2).1
    rw [Board.ports,← he] at hf
    have hh := hg.ext hf (fun i hi' => (hi i (mem_range.mp hi')).1)
    exact Board.mk.injEq _ _ _ _ |>.mpr ⟨he,hh⟩
  have hb (c c' : G.A false) : c.val.1 = c'.val.1 :=
    (fixed_board h c).trans (fixed_board h c').symm
  have H (n : ℕ) (hn : n ≤ G.depth) :
      (∀ a a' : G.A true, R a a' → Agree n a a') ∧
      (∀ c c' : G.A false, S c c' → Agree n c c') := by
    induction n with
    | zero =>
      exact ⟨fun a a' hr => ⟨ha a a' hr,by simp⟩,fun c c' _ => ⟨hb c c',by simp⟩⟩
    | succ n ih =>
      obtain ⟨hr,hs⟩ := ih (Nat.le_of_succ_le hn)
      constructor
      · intro a a' h₀
        refine ⟨ha a a' h₀,?_⟩
        intro i hi
        rcases hR a a' h₀ with he|⟨he,_,hj⟩
        · rw [he]
        have hi' : i < a.val.1.n := mem_range.mp hi
        obtain ⟨c,c',j,h₁,h₂,h₃⟩ := (hj i hi').2
        rw [(shares (G := G) (a := a) (c := c) (j := j) hi' h₂).1,
          (shares (G := G) (a := a') (c := c') (j := j)
            (show i < a'.val.1.n from hi'.trans_eq he) h₃).1]
        exact (hs c c' h₁).out hn j.val
      · intro c c' h₀
        refine ⟨hb c c',?_⟩
        intro j hj
        rcases hS c c' h₀ with he|hi
        · rw [he]
        let z : Fin 3 := ⟨j,(mem_range.mp hj).trans_eq (G.three_at c)⟩
        obtain ⟨a,a',i,h₁,h₂,h₃,h₄,h₅⟩ := hi z
        exact congrArg (Hist.cut (n+1))
          (shares (G := G) (a := a) (c := c) (i := i) (j := z) h₂ h₄).2 |>.trans
          (((hr a a' h₁).out hn i).trans (congrArg (Hist.cut (n+1))
            (shares (G := G) (a := a') (c := c') (i := i) (j := z) h₃ h₅).2).symm)
  obtain ⟨hr,hs⟩ := H G.depth le_rfl
  exact ⟨fun a a' ht => Agree.done (hr a a' ht),fun c c' ht => Agree.done (hs c c' ht)⟩

end Plant

end ThreeSat.Network

