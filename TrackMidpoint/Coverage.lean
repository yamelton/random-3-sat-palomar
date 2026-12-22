module
public import TrackMidpoint.FrontFees
import all TrackMidpoint.FrontFees
public import TrackMidpoint.RearFees
import all TrackMidpoint.RearFees
@[expose] public section


namespace TrackMidpoint
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint ThreeSat.Enclosure

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coverage (n m : Nat) (k : Int)
    (h : n ≤ 3400 ∧ m ≤ 11200 ∧ m%2 = 0)
    (hcost : (base*1000 + 1000 - k) * D^2 ≤
      (10^12) * prefixSum frontMass n * prefixSum rearMass m) :
    covers frontData rearData n m k = true := by
  have hn : n ≤ frontData.size := by rw [front_size]; exact h.1
  have hm : m ≤ rearData.size := by rw [rear_size]; exact h.2.1
  rw [covers,decide_eq_true_eq]
  refine ⟨hn,hm,h.2.2,?_⟩
  rw [subtotal_of_fees front_items front_fees n hn,subtotal_of_fees rear_items rear_fees m hm]
  exact hcost

theorem covers00 : covers frontData rearData 1780 6700 1568000 = true :=
  coverage 1780 6700 1568000 (by decide) (by decide +kernel)

#print axioms covers00

theorem covers01 : covers frontData rearData 1610 6180 3520000 = true :=
  coverage 1610 6180 3520000 (by decide) (by decide +kernel)

#print axioms covers01

theorem covers02 : covers frontData rearData 1420 5540 9600000 = true :=
  coverage 1420 5540 9600000 (by decide) (by decide +kernel)

#print axioms covers02

theorem covers03 : covers frontData rearData 1320 5240 16000000 = true :=
  coverage 1320 5240 16000000 (by decide) (by decide +kernel)

#print axioms covers03

theorem covers04 : covers frontData rearData 1130 4600 48000000 = true :=
  coverage 1130 4600 48000000 (by decide) (by decide +kernel)

#print axioms covers04

theorem covers05 : covers frontData rearData 980 4080 124800000 = true :=
  coverage 980 4080 124800000 (by decide) (by decide +kernel)

#print axioms covers05

theorem covers06 : covers frontData rearData 910 3860 192000000 = true :=
  coverage 910 3860 192000000 (by decide) (by decide +kernel)

#print axioms covers06

theorem covers07 : covers frontData rearData 840 3600 320000000 = true :=
  coverage 840 3600 320000000 (by decide) (by decide +kernel)

#print axioms covers07

theorem covers08 : covers frontData rearData 860 3680 278400000 = true :=
  coverage 860 3680 278400000 (by decide) (by decide +kernel)

#print axioms covers08

theorem covers09 : covers frontData rearData 830 3560 352000000 = true :=
  coverage 830 3560 352000000 (by decide) (by decide +kernel)

#print axioms covers09

theorem covers10 : covers frontData rearData 850 3640 297600000 = true :=
  coverage 850 3640 297600000 (by decide) (by decide +kernel)

#print axioms covers10

theorem covers11 : covers frontData rearData 880 3760 236800000 = true :=
  coverage 880 3760 236800000 (by decide) (by decide +kernel)

#print axioms covers11

theorem covers12 : covers frontData rearData 980 4080 124800000 = true :=
  coverage 980 4080 124800000 (by decide) (by decide +kernel)

#print axioms covers12

theorem covers13 : covers frontData rearData 1030 4260 89600000 = true :=
  coverage 1030 4260 89600000 (by decide) (by decide +kernel)

#print axioms covers13

theorem covers14 : covers frontData rearData 1140 4640 44800000 = true :=
  coverage 1140 4640 44800000 (by decide) (by decide +kernel)

#print axioms covers14

theorem covers15 : covers frontData rearData 1200 4820 32000000 = true :=
  coverage 1200 4820 32000000 (by decide) (by decide +kernel)

#print axioms covers15

theorem covers16 : covers frontData rearData 1400 5480 10560000 = true :=
  coverage 1400 5480 10560000 (by decide) (by decide +kernel)

#print axioms covers16

theorem covers17 : covers frontData rearData 1500 5820 6080000 = true :=
  coverage 1500 5820 6080000 (by decide) (by decide +kernel)

#print axioms covers17

theorem covers18 : covers frontData rearData 1730 6540 2016000 = true :=
  coverage 1730 6540 2016000 (by decide) (by decide +kernel)

#print axioms covers18

theorem covers19 : covers frontData rearData 2000 7400 576000 = true :=
  coverage 2000 7400 576000 (by decide) (by decide +kernel)

#print axioms covers19

theorem covers20 : covers frontData rearData 2280 8260 176000 = true :=
  coverage 2280 8260 176000 (by decide) (by decide +kernel)

#print axioms covers20

theorem covers21 : covers frontData rearData 2530 8980 67200 = true :=
  coverage 2530 8980 67200 (by decide) (by decide +kernel)

#print axioms covers21

theorem covers22 : covers frontData rearData 2580 9140 54400 = true :=
  coverage 2580 9140 54400 (by decide) (by decide +kernel)

#print axioms covers22

theorem coversWidest : covers frontData rearData 3400 11200 5000 = true :=
  coverage 3400 11200 5000 (by decide) (by decide +kernel)

#print axioms coversWidest

end TrackMidpoint
