module
public import TrackPower.Window
import all TrackPower.Window
@[expose] public section


namespace TrackPower.Window
open ThreeSat Packet Radar Cascade TrackBatch
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem lengths : left.size = 166 ∧ right.size = 91 := by decide +kernel

theorem GridOK.diag_le {G : Limit.Grid} {x v d : Mat}
    (h : GridOK G x v d) (hf : Limit.fine left right G = true) :
    ∀ i < 166, ∀ j < 91, d i j ≤ 2^46 := by
  intro i hi j hj
  simp only [Limit.fine,rangeAll,lengths.1,lengths.2,List.all_eq_true,List.mem_range] at hf
  have hp := hf i hi j hj
  rw [h i hi j hj,Limit.proper,decide_eq_true_eq] at hp
  have hd := hp.2.2.1
  change 100 * (d i j : ℤ) ≤ 68 * (2^46) at hd
  norm_num at hd ⊢
  omega

theorem GridOK.diag_of_early {G : Limit.Grid} {x v d : Mat} {b : Band} {F : Phase.Table}
    (h : GridOK G x v d)
    (he : ThreeSat.Window.early left right frontData rearData b G F = true) :
    ∀ i < 166, ∀ j < 91, d i j ≤ 2^46 := by
  simp only [ThreeSat.Window.early,Bool.and_eq_true] at he
  exact h.diag_le he.1.1.2

end TrackPower.Window

