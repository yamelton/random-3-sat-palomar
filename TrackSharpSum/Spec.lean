module
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
@[expose] public section


/-! Integer factors for the omitted mesh entries. Each front row uses
one of two rear bounds, selected by its frequency mode. -/
namespace TrackSharpSum
open ThreeSat ThreeSat.Radar

def frontScale : ℤ := 2^86*10^12
def rearScale : ℤ := 2^86*10^4
def scale : ℤ := frontScale * rearScale

structure FrontTable (A : Chart) (L : ℕ → ℝ) (F0 F1 : ℕ → ℤ) : Prop where
  nonneg : ∀ i < 3400, 0 ≤ F0 i ∧ 0 ≤ F1 i
  bound : ∀ i < 3400, Radar.eta (beam A i)^2 * L i ≤
    ((if (beam A i).key.1 = 0 then F0 i else F1 i : ℤ) : ℝ) / (frontScale:ℝ)

structure RearTable (B : Chart) (V : ℕ → ℝ) (R0 R1 : ℕ → ℤ) : Prop where
  nonneg : ∀ j < 11200, 0 ≤ R0 j ∧ 0 ≤ R1 j
  bound0 : ∀ j < 11200, Radar.eta (beam B j)^2 * V (beam B j).key.1 ≤
    (R0 j : ℝ) / (rearScale:ℝ)
  bound1 : ∀ j < 11200, Radar.eta (beam B j)^2 * V ((beam B j).key.1 + 1) ≤
    (R1 j : ℝ) / (rearScale:ℝ)

end TrackSharpSum

