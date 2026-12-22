module
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
@[expose] public section


/-! Any vector placed on the specified grid has the required scaling
law. The 2052 rows repeat groups of 38 positions. -/
namespace K3Shift
open ThreeSat.Propagation ThreeSat.Reference
open ThreeSat.Tree ThreeSat.Quadrature

theorem arbitrary (s : Vec) (R : Array Vec) : (scheme s R).translates = true := by
  refine List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr (fun j hj => ?_))
  unfold Scheme.sameSite
  apply decide_eq_true
  have hm := List.mem_range.mp hj
  change j < 2052 - (i - i % 38) at hm
  change (read s ((i-i%38+j)%38)*2^(130-(i-i%38+j)/38)) * 2^(i/38) =
    read s (j%38)*2^(130-j/38)
  rw [mul_assoc, ← pow_add, show (i-i%38+j)%38 = j%38 by omega,
    show 130-(i-i%38+j)/38+i/38 = 130-j/38 by omega]

theorem passed : decide (method.translates = true) = true :=
  decide_eq_true (arbitrary _ _)

end K3Shift
