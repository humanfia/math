-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/ChartBound.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeCfg

/-!
# The chart term from per-tube weighted configurations and an `R` bound

Own code of session x0827. If the conditional chart configuration of every tube is a
weighted configuration (x0782's `WWCfg`) at a common mesh `σ`, with a nonconcentration
exponent `D z` that may depend on the tube, and an `R`-type cardinality bound `X z` holds
for all admissible configurations at `(s, D z)`, then x0782's weighted bad-mass bound
(`bad_mass_leW`) holds in every tube, and the variable-threshold chart information bound
(`chart_information_ge_var`) gives

  `∑ z, mZ z * log (1 / θ z) * (1 - β) - 1 ≤ I(chart point ; chart line | tube)`

with `β = J δ + 36 σ⁻² 2^(-J)`.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (Adm lab)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
  (WWCfg bad_mass_leW)
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
variable {p : Ω → ℝ} {Z : Ω → Ω} {Pt Ln : Ω → Plane}

/-- The chart term from per-tube weighted configurations. The data `A`, `D`, `X`, `θ` may
depend on the tube; the dyadic parameters `δ`, `Kc`, `J` and the mesh are common. -/
theorem chart_information_of_wwcfg (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    {σ s η' δ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ) {Kc J : ℕ} (hKc : 1 ≤ Kc)
    (A D X θ : Ω → ℝ) (hθ : ∀ z, 0 < θ z) (hθ1 : ∀ z, θ z ≤ 1)
    (hW : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z →
      WWCfg σ (A z) 8 s (D z) (sY p Z Pt z) (sw p Z Pt z) (sSp p Z Pt Ln z) (sν p Z Pt Ln z))
    (hX : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Adm σ η' 8 s (D z) P m T → X z * m ≤ ((P.biUnion T).card : ℝ))
    (hcard : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z →
      ((sY p Z Pt z).card : ℝ) * (1 / 2 : ℝ) ^ Kc ≤ δ / 4)
    (hδη : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z → 8 * Kc / δ * A z ≤ σ ^ (-η'))
    (hδX : ∀ z ∈ Finset.univ.image Z, 0 < sZ p Z z → 4 < δ * X z * θ z) :
    (∑ z ∈ Finset.univ.image Z, sZ p Z z * Real.log (1 / θ z) *
        (1 - (J * δ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ J))) - 1 ≤
      information (tableMeasure p) (lab (fun ω => (Z ω, Pt ω)))
        (lab (fun ω => (Z ω, Ln ω))) Z := by
  apply chart_information_ge_var hp hsum (fun z => Real.log (1 / θ z))
    (fun _ => J * δ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ J)
  · intro z
    exact Real.log_nonneg (by rw [one_div, one_le_inv₀ (hθ z)]; exact hθ1 z)
  · intro z hz hmass
    have hexp : Real.exp (-Real.log (1 / θ z)) = θ z := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log (hθ z)]
    simp only [hexp]
    exact bad_mass_leW hσ hσ1 (hθ z) hδ (fun _ => True) (fun _ _ _ _ => trivial)
      (fun P m T hadm _ => hX z hz hmass P m T hadm) (hW z hz hmass) trivial hKc
      (hcard z hz hmass) (hδη z hz hmass) (hδX z hz hmass) J

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
