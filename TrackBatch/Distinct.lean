module
public import ThreeSat.Discount.Group
import all ThreeSat.Discount.Group
@[expose] public section


/-! No duplicates either within one sample block, or across any two blocks.
The inverse index changes at mode 8, where each block becomes a full row. -/
namespace TrackBatch
open ThreeSat.Discount

theorem block_nodup (i : Nat) : (block i).Nodup := by
  rw [block]
  split
  · exact List.nodup_singleton _
  apply List.Nodup.map _ List.nodup_range
  intro x y he
  have ht := congrArg Prod.snd he
  dsimp only at ht
  omega

def owner (p : Nat × Int) : Nat :=
  if p.1 < 8 then 360*p.1 + (p.2+180).toNat else p.1 - 8 + 2880

theorem owner_eq {i : Nat} {p : Nat × Int} (hp : p ∈ block i) : owner p = i := by
  rw [block] at hp
  split at hp
  · rw [List.mem_singleton.mp hp]
    simp only [owner, coord, mode, index, if_pos (show i < 2880 by assumption)]
    split <;> omega
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    simp only [owner, mode, if_neg (show ¬i < 2880 by assumption)]
    split <;> omega

theorem points_nodup : points.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => block_nodup i, List.nodup_range.imp ?_⟩
  intro i j hne p hi hj
  exact hne ((owner_eq hi).symm.trans (owner_eq hj))

theorem passed122 :
    decide ((List.range G).all (fun i => decide (block i).Nodup) = true) = true :=
  decide_eq_true <| List.all_eq_true.mpr (fun i _ => decide_eq_true <| block_nodup i)

theorem passed125 : decide points.Nodup = true := decide_eq_true points_nodup

#print axioms TrackBatch.passed122
#print axioms TrackBatch.passed125
end TrackBatch
