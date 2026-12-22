module
public import ThreeSat.Binary.Price
import all ThreeSat.Binary.Price
public import ThreeSat.Binary.Group
import all ThreeSat.Binary.Group
@[expose] public section


/-! Averages of the three exact mutual information identities. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}

open Function
variable [Inhabited Ω] [Inhabited Γ] (F : Frame)
def transfer (b : Bool) (R : Law (Box Ω)) :=
  (F.tip b).bind fun v => (Network.iid v.rest R).map fun B => send b v (rate B)

def conjunction (R : Law (Box Ω)) :=
  (F.tip false).bind fun v => (Network.iid v.rest R).map (group v.rest)

def fromStar (b : Bool) (R : Law (Box Ω)) :=
  (F.vertex b).E fun a => (Network.iid a.ports R).E (adjusted b a)
def jointGain (b : Bool) (R : Law (Box Ω)) :=
  (F.vertex b).E fun a => (Network.iid a.ports R).E (gain b a)
def totalPrice (R : Law (Box Ω)) (P : Law Rate) :=
  R.E fun A => P.E A.price

def evaluate (R : Law (Box Ω)) :=
  F.beta * (R.prod (conjunction F R)).E (fun z => edgeInfo z.1 z.2)
    - fromStar F true (conjunction F R)
    - F.ratio * fromStar F false R

def chargeAt (b : Bool) (v : Focus) (B : Row (Box Ω)) :=
  (B v.root).price (send b v (rate B))

theorem pointed_price {v : Focus} (hv : v.fits) (b : Bool) (R : Law (Box Ω)) :
    (Network.iid v.board.ports R).E (chargeAt b v) =
    (Network.iid v.rest R).E fun B => R.E fun A => A.price (send b v (rate B)) := by
  rw [Network.iid,Law.E_isolate _ hv]
  apply Law.E_congr
  intro B
  apply Law.E_congr
  intro A
  rw [chargeAt,update_self,send_congr (v := v) (p := rate (update B v.root A))
    (q := rate B) (fun j hj => by simp only [rate,update_of_ne (Focus.other hj)]) b]

theorem total_price (b : Bool) (R : Law (Box Ω)) :
    (F.vertex b).E (fun a => (Network.iid a.ports R).E fun B =>
        ∑ i ∈ a.ports, chargeAt b ⟨a,i⟩ B) =
    intensity F.beta b * totalPrice R (transfer F b R) := by
  simp only [Law.E_sum]
  rw [F.palm b (fun v => (Network.iid v.board.ports R).E (chargeAt b v)),
    totalPrice,Law.E_comm]
  apply congrArg (intensity F.beta b * ·)
  exact Law.E_congr_pos _ fun _ hv => pointed_price (F.tip_pos hv).2 _ _

theorem average_info (b : Bool) (R : Law (Box Ω)) :
    fromStar F b R = intensity F.beta b * totalPrice R (transfer F b R) - jointGain F b R := by
  rw [← total_price,fromStar,jointGain,← Law.E_sub]
  apply Law.E_congr_pos
  intro a ha
  have hh : Good b a := fun e => F.three _ (e ▸ ha)
  rw [← Law.E_sub]
  exact Law.E_congr _ fun _ => star_info hh _

theorem factor_gain {v : Focus} (hv : Ready false v) (B : Row (Box Ω)) :
    gain false v.board B = edgeGain (B v.root) (group v.rest B) := by
  have he (f : Row ℝ) :
      Survey.charge false v.board f = 1 - f v.root * ∏ i ∈ v.rest, f i := by
    change 1-∏ i ∈ v.board.ports, f i = _
    rw [← mul_prod_erase _ f hv.fits]; rfl
  rw [gain,reference,Law.E_isolate _ hv.fits,edgeGain,Law.E_prod,Law.E_comm (B v.root).law]
  simp only [Box.law,group_ref hv.rest,Law.E_map]
  apply Law.E_congr_pos
  intro y hy
  apply Law.E_congr
  intro z
  have hh : (∏ i ∈ v.rest, updated B (update y v.root z) i) =
      ∏ i ∈ v.rest, updated B y i :=
    prod_congr rfl fun i hi => by simp only [updated,update_of_ne (Focus.other hi)]
  rw [he,he,hh]
  dsimp only [Info.X,Info.x,Box.reading]
  rw [group_val hv.rest,group_post hv.rest B hy]
  simp only [updated,update_self]; rfl

theorem average_gain (R : Law (Box Ω)) :
    (R.prod (conjunction F R)).E (fun z => edgeGain z.1 z.2) = jointGain F false R := by
  let f (a : Board) := (Network.iid a.ports R).E (gain false a)
  have he := F.palm false (fun v => f v.board)
  have ht (a : Board) (ha : 0 < (F.vertex false).atom a) :
      ∑ _ ∈ a.ports, f a = 3*f a := by
    rw [sum_const,nsmul_eq_mul,Board.ports,card_range,F.three a ha,Nat.cast_ofNat]
  have hu : jointGain F false R = (F.tip false).E (fun v => f v.board) := by
    rw [Law.E_congr_pos _ ht,Law.E_scale] at he
    exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) he
  rw [hu,Law.E_prod,Law.E_comm,conjunction,Law.E_bind]
  apply Law.E_congr_pos
  intro v hv
  have hh := Ready.of_tip hv
  unfold f
  unfold Network.iid
  rw [Law.E_isolate _ hh.fits,Law.E_map]
  apply Law.E_congr
  intro B
  apply Law.E_congr
  intro A
  rw [factor_gain hh,update_self]
  have hq : group v.rest (update B v.root A) = group v.rest B := by
    have hu : ∀ i ∈ v.rest, update B v.root A i = B i :=
      fun _ hi => update_of_ne (Focus.other hi) _ _
    have hr : product v.rest (rate (update B v.root A)) = product v.rest (rate B) :=
      send_congr (v := v) (p := rate (update B v.root A)) (q := rate B)
        (fun i hi => by rw [rate,hu i hi]; rfl) false
    have hb : base v.rest (update B v.root A) = base v.rest B :=
      by
        unfold base bits
        apply Law.batch_congr
        intro i hi
        simp only [Survey.val,rate,hu i hi]
    have hk : output v.rest (update B v.root A) = output v.rest B :=
      by
        funext x
        unfold output
        apply Law.batch_congr
        intro i hi
        rw [hu i hi]
    unfold group selected
    rw [hb,hk,hr]
  rw [hq]

theorem edge_average (R : Law (Box Ω)) :
    (R.prod (conjunction F R)).E (fun z => edgeInfo z.1 z.2) =
      totalPrice R (transfer F false R) + totalPrice (conjunction F R) (R.map Box.x)
        - jointGain F false R := by
  simp only [pair_info,Law.E_sub,Law.E_add,average_gain]
  rw [totalPrice,totalPrice,Law.E_prod,Law.E_prod]
  refine congrArg (· - jointGain F false R) (congrArg₂ (·+·) rfl ?_)
  exact Law.E_comm R (conjunction F R) (fun x y => y.price x.x)

theorem cancellation (R : Law (Box Ω)) :
    evaluate F R = jointGain F true (conjunction F R) - 2*F.ratio*jointGain F false R +
    F.beta * (totalPrice (conjunction F R) (R.map Box.x) -
      totalPrice (conjunction F R) (transfer F true (conjunction F R))) := by
  rw [evaluate,edge_average,average_info,average_info]
  simp only [intensity,if_true,Bool.false_eq_true,if_false,Frame.ratio]
  ring

end ThreeSat.Binary
