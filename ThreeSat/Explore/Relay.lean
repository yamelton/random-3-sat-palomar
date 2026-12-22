module
public import ThreeSat.Explore.Job
import all ThreeSat.Explore.Job
public import ThreeSat.Explore.Pass
import all ThreeSat.Explore.Pass
@[expose] public section


/-! Following a port to the opposite face takes the incidence-weighted
mixture of the conditional branch laws there. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


def cross (F : Test L R) : Test R L :=
  fun q z => ∃ p, (q,p) ∈ z.2 ∧ F p (turn z)

variable {F : Test L R} {d : Desk L R} {q : R.Port} {i : P.I}

theorem cross_turn (F : Test L R) (q : R.Port) (z : Scene L R) :
    cross F q (turn z) ↔ ∃ p, (p,q) ∈ z.2 ∧ F p z := by
  unfold cross
  rw [turn_turn]
  simp only [turn,mem_exchange,Prod.swap_prod_mk]

theorem fixed_partner (ho : d.OK) (hq : q ∈ d.r.pool) {p : L.Port}
    (hc : (d.commit p q i).OK) {z : Scene L R} (hz : 0 < (d.commit p q i).law.atom z)
    (F : Test L R) : cross F q (turn z) ↔ F p z := by
  rw [cross_turn]
  obtain ⟨g,hg,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
  have hh := mem_batch.mp ((Law.draw_pos hc.room _).mp hg)
  constructor
  · rintro ⟨p',hp',he⟩
    refine (show p' = p from ?_) ▸ he
    rcases mem_union.mp hp' with h|h
    · rcases mem_insert.mp h with h'|h'
      · exact congrArg Prod.fst h'
      · exact (ho.skipR _ _ h' hq).elim
    · exact (notMem_erase q d.r.pool (hh.right_subset (in_right h))).elim
  · exact fun h => ⟨p,mem_union.mpr (.inl (mem_insert_self _ _)),h⟩

theorem job_ready {J : Job R L} {a : J.A} {v : L.V} {x : Head L}
    (ho : d.OK) (ha : (J.add (cross F) i).Ready d.flip (a,q))
    (hv : v ∈ d.l.fresh) (he : d.l.mark v = x.1) :
    (J.flip.attach (fun w => F (w,x.2)) x.1 ((slots L x.1).erase x.2)).Ready
      (d.commit (v,x.2) q i) (a,v) := by
  have hp := ha.previous
  have hl : d.l.Available (J.right a) := hp.right
  refine ⟨⟨hp.ok,he,hl.disjoint hv _⟩,Deck.available_union.mpr ⟨?_,?_⟩,?_⟩
  · rw [← he]
    exact ho.left.children hv _
  · exact hl.usePort (hl.fresh hv _)
  · exact hp.left.usePort ha.ok.2.1

theorem Branch.relay {p : L.X → ℕ → ℝ} (hf : Branch F p) :
    Local (cross F) (mix L p) := by
  intro J b hj i α l N D h a ha
  let d := fun z => (D z).flip
  let q := fun z => (a z).2
  let E := fun z (w : Scene L R) => (J.add (cross F) i).test (a z) (turn w)
  have he : Regular l N d := h.flip
  have hq : ∀ᶠ z in l, q z ∈ (d z).r.pool ∧ (d z).r.color (q z) = i :=
    ha.mono fun z hz => hz.port
  have ht (x : Head L) (hx : x ∈ heads L i) :
      Tendsto (fun z : α × L.V => (advance d q i x z).sees (E z.1))
        (across l (partner d x.1)) (𝓝 (b * p x.1 x.2)) := by
    have hu := he.progress hq hx
    have hg := across_left l (partner d x.1)
    have hl := hf J.flip b hj.flip x.1 x.2 (mem_heads.mp hx).1 hu
      (fun z => ((a z.1).1,z.2)) (by
        filter_upwards [hg.eventually he.ok,hg.eventually ha,he.partner_mem x.1]
          with z ho hz hp
        exact job_ready ho (by rwa [show (d z.1).flip = D z.1 from (D z.1).flip_flip])
          hp.1 hp.2)
    apply hl.congr'
    filter_upwards [hg.eventually he.ok,hg.eventually hq,hu.ok] with z ho hp hu'
    apply Law.E_congr_pos
    intro w hw
    exact congrArg ind (propext (and_congr_right (fun _ =>
      (fixed_partner ho hp.1 hu' hw F).symm)))
  have hh := he.pass hq (E := E) (g := fun x => b*p x.1 x.2) ht
  rw [mix,mul_sum]
  simp_rw [mul_left_comm b (weight L i _)]
  refine hh.congr' ?_
  filter_upwards [h.ok] with z hz
  change (D z).flip.sees _ = _
  rw [Desk.sees,hz.flip_law]
  simp only [Desk.sees,Law.mass,Law.E_map,E,turn_turn]

end ThreeSat.Explore
