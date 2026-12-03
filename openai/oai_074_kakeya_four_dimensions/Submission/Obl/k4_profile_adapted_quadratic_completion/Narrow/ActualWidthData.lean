import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankWidth

/-!
# The actual width data at one index

`ActualWidthData hd hp ha M Dfmt ε` collects every actual input of
`width_of_actual_plank_family` at one index `k`, for the chart format `(M, Dfmt)` and the list
exponent `ε`: the class plank family and its retained events, the class query depth, the list
scalars, the per-chart and total mass floors. `ActualWidthData.toWidth` gives the frozen width with
the output format `(M', D')` fixed before the tolerance.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence ProblemData)
open scoped ENNReal

noncomputable section
set_option autoImplicit false

/-- All actual input data of the frozen width at one index. -/
structure ActualWidthData {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η) {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (M Dfmt : ℕ) (ε : ℝ) where
  width : ℝ
  D : ℕ
  Sl : Finset (Fin a.n × ℤ)
  family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2
  E : ClassPlankLabel Sl family → Set Incidence
  rc : ℝ
  U : ℝ
  Kl : ℝ
  floor : ℝ≥0∞
  ceiling : ℝ≥0∞
  ρ : ℝ≥0∞
  εm : ℝ≥0∞
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8
  room : p.r a.level + 2 * Ξ * d.L ≤ d.L
  count : (Fintype.card (ClassPlankLabel Sl family) : ℝ) ≤ d.N k ^ M
  chart : ∀ i : ClassPlankLabel Sl family, gchart (d.N k) M Dfmt (d.N k ^ ε) (p.T a.level)
    (p.bin (a.original i.1.val.1) : ℝ) (p.r a.level) (d.B k (p.world (a.original i.1.val.1)))
    (d.E k (p.world (a.original i.1.val.1))) (classPlankCenter family i)
    (classPlankSpeed family i) (classPlankMatrix family i) (p.test (a.original i.1.val.1))
    (classPlankAssignment family i) (classPlankIncidences family i) True
  det : ∀ i : ClassPlankLabel Sl family,
    |(classPlankMatrix family i).det| * (4 : ℝ) ^ p.T a.level ≤
      d.N k ^ (-(p.nw a.level + Ξ * d.L))
  width_pos : 0 < width
  rc_nonneg : 0 ≤ rc
  rc_le : rc ≤ d.L
  U_ge : d.N k ^ α ≤ U
  fit : d.N k ^ α * OriginalSource.delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
    U * OriginalSource.delta (d.N k) rc
  E_meas : ∀ i, MeasurableSet (E i)
  E_sub : ∀ i, E i ⊆ classPlankIncidences family i
  floor_ne_zero : floor ≠ 0
  floor_ne_top : floor ≠ ⊤
  Kl_nonneg : 0 ≤ Kl
  ratio : ceiling / floor ≤ ENNReal.ofReal Kl
  Kl_le : 2 * Kl ≤ d.N k ^ ε
  εm_le : εm ≤ 1 / 2
  mass : ∀ i, ρ * ENNReal.ofReal (|(classPlankMatrix family i).det| *
      ((2 : ℝ) ^ p.T a.level)⁻¹) ≤ d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i)
  scale : floor * (ENNReal.ofReal (16 * (1 + U ^ 2)) * ENNReal.ofReal (Real.pi * 2 ^ 2)) ≤ εm * ρ
  cap : ∀ i, ∀ z ∈ E i, d.g k (p.world (a.original i.1.val.1)) rc
    (gobs (d.B k (p.world (a.original i.1.val.1))) (gδ (d.N k) rc) z) ≤ ceiling
  total : ENNReal.ofReal (2 * d.N k ^ (-ε)) ≤
    ∑ i, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
      d.incidenceMeasure k (p.world (a.original i.1.val.1)) (E i)

open Submission.Obl.k4_original_observation_atlas_encoding (temperedLaw) in
/-- **The frozen width from actual width data.** The output format `(M', D')` is fixed by the chart
format and the prior format, before the tolerance `τ`. -/
theorem ActualWidthData.toWidth (L : ℝ) (hL : 0 < L) (Mν Dν M Dfmt : ℕ) :
    ∃ M' D' : ℕ, M ≤ M' ∧ Dfmt ≤ D' ∧ ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℝ, 2 ≤ N₀ ∧
    ∀ {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η), d.L = L → ∀ {k : ℕ},
    N₀ ≤ d.N k → temperedLaw (d.N k) Mν Dν (d.W k) (d.ω k) (d.ν k) (d.B k) →
    ∀ {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
      {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H) {ε : ℝ},
    ε ≤ τ / 4 → ActualWidthData hd hp ha M Dfmt ε →
    ∀ Mi Di : ℕ, M' ≤ Mi → D' ≤ Di →
      OriginalSource.Width (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m p.r p.T p.nw Ξ
        Mi Di τ := by
  obtain ⟨M', D', hM, hD, hW⟩ := width_of_actual_plank_family L hL Mν Dν M Dfmt
  refine ⟨M', D', hM, hD, fun τ hτ => ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hW τ hτ
  refine ⟨N₀, hN₀, ?_⟩
  intro d S₀ η hd hdL k hNk htemp m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df α e H ha ε hετ W Mi Di hMi hDi
  exact hN hd hdL hNk htemp hp ha W.family ε W.ε_pos hετ W.ε_le W.room W.count W.chart W.det
    W.width_pos W.rc_nonneg W.rc_le W.U_ge W.fit W.E W.E_meas W.E_sub W.floor W.ceiling W.ρ W.εm
    W.floor_ne_zero W.floor_ne_top W.Kl_nonneg W.ratio W.Kl_le W.εm_le W.mass W.scale W.cap
    W.total Mi Di hMi hDi

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
