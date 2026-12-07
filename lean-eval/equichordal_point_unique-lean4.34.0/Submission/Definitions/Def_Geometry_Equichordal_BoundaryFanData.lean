import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal Metric Set

noncomputable def boundaryFanSeed {C : Set Plane} {b : ℝ} (B : BoundaryKoenigsPair C b)
    (z : ℂ) : ℂ × ℂ := ((B.Φs z).1, (B.Φs z).2 / ((B.Φs z).1 - (b : ℂ)))

structure BoundaryFanData (cfg : GeneralizedConfig) where
  B : BoundaryKoenigsPair (frontier cfg.K) cfg.b
  P : ℝ
  Q : ℝ
  A : ℝ
  r : ℝ
  P_pos : 0 < P
  Q_pos : 0 < Q
  A_pos : 0 < A
  r_pos : 0 < r
  r_lt_pair : r < B.ε
  small : A * r ^ 2 ≤ 1 / 2
  seed_analytic : AnalyticAt ℂ (boundaryFanSeed B) 0
  seed_center : boundaryFanSeed B 0 = (fanHalfCenter 0, 0)
  seed_deriv : deriv (boundaryFanSeed B) 0 = (0, 1)
  seed_phase : ∀ z ∈ ball (0 : ℂ) r,
    semiProjectivePoint (cfg.b : ℂ) (boundaryFanSeed B z).1 (boundaryFanSeed B z).2 = B.Φs z
  seed_injective : InjOn (boundaryFanSeed B) (ball (0 : ℂ) r)
  seed_real : ∀ t : ℝ, ‖(t : ℂ)‖ < r → ∃ p ∈ frontier cfg.K,
    semiProjectivePoint (cfg.b : ℂ) (boundaryFanSeed B (t : ℂ)).1
      (boundaryFanSeed B (t : ℂ)).2 = complexifyPoint p
  all_words : ∀ w : List Bool,
    AnalyticOnNhd ℂ (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w) (ball 0 r) ∧
    FanMajorantBound P Q A r (fanWordIndex 0 w)
      (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w) ∧
    fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w 0 =
      (fanHalfCenter (fanWordIndex 0 w), 0) ∧
    ∀ s : Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w ((B.μ : ℂ) * z) ∈
        fanPredecessorDomain (cfg.b : ℂ) ∧
      CartesianAffineRelation (cfg.b : ℂ)
        (semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) (s::w) z).1
          (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) (s::w) z).2)
        (semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w ((B.μ : ℂ) * z)).1
          (fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) w ((B.μ : ℂ) * z)).2) ∧
      (1 / 2 - cfg.b) / 2 ≤
        ‖(fanWordCurve (cfg.b : ℂ) B.μ (boundaryFanSeed B) (s::w) z).1 - (cfg.b : ℂ)‖

end Geometry.Equichordal
