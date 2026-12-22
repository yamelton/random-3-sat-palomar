module
public import ThreeSat.Explore.Regular
import all ThreeSat.Explore.Regular
@[expose] public section


/-! A uniformly chosen edge sees the size-biased star of its colour. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


abbrev Head (L : Face P) := Σ _ : L.X, ℕ
def allowed (L : Face P) (y : L.X) (i : P.I) := cell (L.S.tag y) (slots L y) i
def heads (L : Face P) (i : P.I) : Finset (Head L) := univ.sigma fun y => allowed L y i
def weight (L : Face P) (i : P.I) (x : Head L) := L.d x.1 / P.e i
def mix (L : Face P) (f : L.X → ℕ → ℝ) (i : P.I) :=
  ∑ x ∈ heads L i, weight L i x * f x.1 x.2

theorem mem_heads {i : P.I} {x : Head L} :
    x ∈ heads L i ↔ x.2 ∈ slots L x.1 ∧ L.S.tag x.1 x.2 = i := by
  simp [heads,allowed]

theorem mass_one (L : Face P) (i : P.I) : ∑ x ∈ heads L i, weight L i x = 1 := by
  rw [heads,sum_sigma]
  have he (y : L.X) : ∑ j ∈ allowed L y i, weight L i ⟨y,j⟩ =
      L.d y * L.S.row y i / P.e i := by
    rw [weight_const, sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (L.d y)]
    rfl
  simp_rw [he]
  rw [← sum_div,L.balance,div_self (P.active i).1.ne']
where
  weight_const (y : L.X) : (fun j => weight L i ⟨y,j⟩) = fun _ : ℕ => L.d y/P.e i := rfl

def drawHead (L : Face P) (i : P.I) :=
  Law.weighted (heads L i) (weight L i)
    (fun x => (div_pos (L.active x.1).1 (P.active i).1).le) (mass_one L i)

theorem mix_E (L : Face P) (f : L.X → ℕ → ℝ) (i : P.I) :
    mix L f i = (drawHead L i).E (fun x => f x.1 x.2) := rfl

abbrev Pick (L : Face P) := Σ _ : Head L, L.V
def point (x : Pick L) : L.Port := (x.2,x.1.2)
def roll (d : Deck L) (y : L.X) := cell d.mark d.fresh y
def catalog (d : Deck L) (i : P.I) : Finset (Pick L) :=
  (heads L i).sigma fun x => roll d x.1

theorem card_roll (d : Deck L) (y : L.X) : (roll d y).card = d.actors y := rfl

variable {d : Deck L} {i : P.I}

theorem mem_catalog {x : Pick L} : x ∈ catalog d i ↔
    x.1 ∈ heads L i ∧ x.2 ∈ d.fresh ∧ d.mark x.2 = x.1.1 := by
  rw [catalog,mem_sigma,roll,mem_cell]

theorem live (h : d.Meets) {x : Pick L} (hx : x ∈ catalog d i) :
    point x ∈ d.pool ∧ d.color (point x) = i := by
  obtain ⟨hx,hv,he⟩ := mem_catalog.mp hx
  obtain ⟨hj,hi⟩ := mem_heads.mp hx
  exact ⟨h _ hv _ (by rw [he]; exact hj),by
    change L.S.tag (d.mark x.2) x.1.2 = _
    rwa [he]⟩

theorem point_inj {x y : Pick L} (hx : x ∈ catalog d i) (hy : y ∈ catalog d i)
    (he : point x = point y) : x = y := by
  rcases x with ⟨⟨a,j⟩,v⟩
  rcases y with ⟨⟨b,k⟩,w⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have eh : a = b := (mem_catalog.mp hx).2.2.symm.trans (mem_catalog.mp hy).2.2
  rw [eh]

end ThreeSat.Explore
