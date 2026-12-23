module
public import TrackOrbitPanel.PrepareInput
import all TrackOrbitPanel.PrepareInput
@[expose] public section


namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (tab tab_get)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

private def record (ps : ThreeBox.Box) (tail rate inv : I) : InputBox :=
  let sq := ps.map toGrid
  let q := toGrid rate
  ⟨sq.map grMid,sq.map grRadius,sq.map (·.hi),(toGrid tail).hi,grMid q,grRadius q,inv⟩

private theorem ready_input (b : ThreeBox.Box) (d : Domain) (m : ℕ)
    (lo ps tail a f iv : I) (pow : ThreeBox.Box)
    (hm : d.k-1=m)
    (h₁ : (decide (b.size=64) && b.all (fun z => ok z && 0≤z.lo && z.hi≤unit))=true)
    (h₂ : orbitPrefix b m 256 = some (lo,ps))
    (ht : overNat (mul (powI (upperPt b.back!) (m-1))
      (sub (sub (inverseCap d.k) one) lo)) 2 = tail)
    (h₃ : (ok tail && decide (0≤tail.hi))=true)
    (ha : scale (endpoints d.left d.right) d.k = a)
    (hf : recipPos (expNeg (neg (mul (overNat (upperPt a) 2)
      (add ps (upperPt tail))))) = f)
    (hi : sub (add one f)
      (expNeg (neg (mul (overNat (upperPt a) 2) (powI (upperPt b[0]!) m)))) = iv)
    (h₄ : (below f (whole 5) && below iv (inverseCap d.k))=true)
    (hp : b.map (powI · m)=pow)
    (h₅ : pow.all ok=true) :
    inputBox b d = some (record pow tail a iv) := by
  simp only [inputBox,hm,h₁,h₂,ht,h₃,ha,hf,hi,h₄,hp,h₅,Option.bind_eq_bind,Option.bind_some]
  rfl

private def gather (pow : Vec) (tail a inv : R) : Input :=
  let sq := fun i => (pow i).grid
  let q := a.grid
  ⟨fun i => (sq i).center,fun i => (sq i).rad,fun i => (sq i).h,tail.grid.h,q.center,q.rad,inv⟩

private theorem gather_eq (pow : Vec) (tail a inv : R) :
    record (box pow) tail.asI a.asI inv.asI = (gather pow tail a inv).read := by
  let sq := fun i => (pow i).grid
  have hc : (tab (fun i => (sq i).asG) 64).map grMid=tab (fun i => (sq i).center.val) 64 :=
    tab_map (fun _ _ => (R.center_eq _).symm)
  have hr : (tab (fun i => (sq i).asG) 64).map grRadius=tab (fun i => (sq i).rad.val) 64 :=
    tab_map (fun _ _ => (R.rad_eq _).symm)
  have hh : (tab (fun i => (sq i).asG) 64).map Grid.hi=tab (fun i => (sq i).h.val) 64 :=
    tab_map (fun _ _ => rfl)
  have he : (box pow).map toGrid = tab (fun i => (sq i).asG) 64 := grids_eq _
  have th : (toGrid tail.asI).hi=tail.grid.h.val := congrArg Grid.hi (R.grid_eq tail).symm
  simp only [record,he,hc,hr,hh,th]
  unfold gather Input.read
  simp only [R.center_eq a.grid,R.rad_eq a.grid,R.grid_eq a]
  rfl

theorem prepare_eq {t : Tables} (ht : t.Exact) (x : Vec) {k : ℕ} (hk : k=3 ∨ k=4) (i : ℕ)
    (h : (prepare t x k i).1=true) :
    inputBox (box x) (TrackPanels.domain k i) = some (prepare t x k i).2.read := by
  let m := k-1
  let mom := moments t x m 256
  let cap := caps k
  let tail := leftOver x cap mom m
  let a := rate k i
  let f := factor a mom tail
  let iv := inverse x m a f
  let pow := powers x m
  have hm : 1< m := by unfold m; omega
  have hs : m≤3 := by unfold m; omega
  have hm' : 0< m := by omega
  change (edges x && mom.pass && tail.good && tail.h.ge0 &&
      f.below (R.one.scale 5) && iv.below cap && allGood pow)=true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  have tailOk : (ok tail.asI && decide (0≤tail.asI.hi))=true :=
    Bool.and_eq_true_iff.mpr ⟨(R.good_eq tail).symm.trans h₃,decide_eq_true ((Z.ge0_true _).mp h₄)⟩
  have cond : (below f.asI (whole 5) && below iv.asI (inverseCap k))=true := by
    rw [R.below_eq,five_eq] at h₅
    rw [R.below_eq] at h₆
    exact Bool.and_eq_true_iff.mpr ⟨h₅,(congrArg (below iv.asI) (caps_eq k)).symm.trans h₆⟩
  have e := ready_input (box x) (TrackPanels.domain k i) m mom.lo.asI mom.pow.asI
    tail.asI a.asI f.asI iv.asI (box pow) rfl (edges_eq h₁)
    (moments_eq ht x hm' hs le_rfl h₂) (leftOver_eq x k mom hm hs).symm tailOk
    (rate_eq k i).symm (factor_eq a mom tail).symm (inverse_eq x hm' hs a f).symm cond
    (powers_eq x hm' hs) (allGood_eq h₇)
  rw [e,gather_eq]
  rfl

end OrbitPanel
