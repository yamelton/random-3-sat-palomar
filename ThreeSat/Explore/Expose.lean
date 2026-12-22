module
public import ThreeSat.Explore.Heads
import all ThreeSat.Explore.Heads
@[expose] public section


/-! The sum of the probabilities for fresh partners gives a lower
bound. We use it for an event and for its complement. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

namespace Desk
variable (d : Desk L R) (q : R.Port) (i : P.I) (E : Scene L R → Prop)

def following (x : Head L) (v : L.V) := (d.commit (v,x.2) q i).sees E

def subtotal (x : Head L) :=
  d.price i * (d.l.actors x.1:ℝ) * (Law.draw (roll d.l x.1)).E (d.following q i E x)

def lower := ∑ x ∈ heads L i, d.subtotal q i E x

theorem subtotal_eq (x : Head L) : d.subtotal q i E x =
    ∑ v ∈ roll d.l x.1, d.price i * d.following q i E x v := by
  rw [subtotal,← card_roll,← mul_sum,mul_assoc]
  rcases (roll d.l x.1).eq_empty_or_nonempty with h|h
  · simp [h]
  rw [Law.E_draw h,mul_div_cancel₀ _ (by exact_mod_cast h.card_pos.ne')]

theorem lower_eq : d.lower q i E =
    ∑ x ∈ catalog d.l i, d.price i * (d.commit (point x) q i).sees E := by
  rw [lower,catalog,sum_sigma]
  exact sum_congr rfl fun x _ => d.subtotal_eq q i E x

variable {d q i}
theorem at_most_one {g : Wiring L R} (hg : g ∈ d.space) (q : R.Port) (i : P.I) :
    (∑ x ∈ catalog d.l i, ind ((point x,q) ∈ g)) ≤ 1 := by
  have he (x : Pick L) : ind ((point x,q) ∈ g) = if (point x,q) ∈ g then 1 else 0 := by
    split <;> simp_all
  simp only [he,sum_boole]
  have hh : ((catalog d.l i).filter (fun x => (point x,q) ∈ g)).card ≤ 1 :=
    card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨hy,hf⟩ := mem_filter.mp hy
      exact point_inj hx hy (congrArg Prod.fst ((mem_batch.mp hg).second he hf rfl)))
  exact_mod_cast hh

theorem OK.lower_le (h : d.OK) (hq : q ∈ d.r.pool) (hb : d.r.color q = i)
    (hi : 0 < d.m i) : d.lower q i E ≤ d.sees E := by
  have he (x : Pick L) (hx : x ∈ catalog d.l i) :=
    h.pay (live h.left hx).1 hq (live h.left hx).2 hb hi E
  rw [lower_eq,sum_congr rfl (fun x hx => (he x hx).symm),← Law.E_sum]
  apply Law.E_mono_pos
  intro g hg
  rw [← sum_mul]
  exact mul_le_of_le_one_left (ind_nonneg _) (at_most_one ((Law.draw_pos h.room _).mp hg) q i)

theorem sees_not (d : Desk L R) (f : Scene L R → Prop) :
    d.sees (fun z => ¬f z) = 1 - d.sees f := by
  rw [sees,sees,Law.mass,Law.mass,← d.law.E_const 1,← Law.E_sub]
  exact Law.E_congr _ fun z => by by_cases h : f z <;> simp [h]

theorem lower_not (d : Desk L R) (q : R.Port) (i : P.I) (E : Scene L R → Prop) :
    d.lower q i (fun z => ¬E z) =
    (∑ x ∈ heads L i, d.price i * (d.l.actors x.1:ℝ)) - d.lower q i E := by
  unfold lower subtotal following
  simp only [sees_not,Law.E_sub,Law.E_const,mul_sub,mul_one,sum_sub_distrib]

end Desk
end ThreeSat.Explore
