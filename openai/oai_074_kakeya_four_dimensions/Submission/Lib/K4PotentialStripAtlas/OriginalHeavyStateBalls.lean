/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalHeavyStateBalls.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.ObservedCellBalls

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Submission.Lib.K4AngularCharge
open scoped ENNReal

noncomputable section

/-- A genuinely heavy original narrow state supplies the small-ball
witness hypothesis. The share and density cuts are imposed on the original
law, and the base-cell mass is never replaced by a posterior denominator. -/
theorem original_heavy_state_velocity_balls
    {X O : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace O] [MeasurableEq O]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O) (hobs : Measurable obs)
    (vel : X → EuclideanSpace ℝ (Fin 2)) (hvel : Measurable vel)
    (lam : Measure O) [SigmaFinite lam]
    (g : O → ENNReal) (hg : Measurable g) (hmap : μ.map obs = lam.withDensity g)
    (G : O × (Fin 2 → ℤ) → ENNReal) (hG : Measurable G)
    {δ q κ r : ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hmapG : μ.map (fun p => (obs p, fun i => ⌊vel p i / δ⌋)) =
      (lam.prod Measure.count).withDensity G)
    (hδ : 0 < δ) (hq : 0 < q) (hQ : Q.det ≠ 0) (hκ : 0 ≤ κ)
    (hsize : Submission.Lib.K4PotentialStripAtlas.FrameAlgebra.frameSize Q ≤ κ * q)
    (hscale : κ * r ≤ δ)
    (F U A : Set X) (hF : MeasurableSet F) (C : Set O) (hC : MeasurableSet C)
    (θ α β γ : ENNReal) (hθ : θ ≠ 0) (hβ : β ≠ 0)
    (hU : U ⊆ F ∩ {p | θ ≤ labelShare μ obs F p} ∩
      {p | G (obs p, fun i => ⌊vel p i / δ⌋) ≤ α ∧ β ≤ g (obs p)})
    (hA : A ⊆ U ∩ obs ⁻¹' C) (n : ℕ)
    (hsmall : (n : ENNReal) * 9 * ((α / β) / θ) ≤ γ)
    (hheavy : γ * μ (F ∩ obs ⁻¹' C) < μ A) :
    ∃ cap : ENNReal,
      (∀ center : EuclideanSpace ℝ (Fin 2),
        μ (A ∩ {p | dist (q • Matrix.toEuclideanLin Q⁻¹ (vel p - u)) center ≤ r}) ≤ cap) ∧
      (n : ENNReal) * cap < μ A := by
  let cap := 9 * ((α / β) / θ * μ (F ∩ obs ⁻¹' C))
  refine ⟨cap, ?_, ?_⟩
  · intro center
    have hh := observed_cell_normalized_velocity_ball_cap (u := u) μ obs hobs vel hvel lam g hg hmap G hG
      hmapG hδ hq hQ hκ hsize hscale F U hF C hC θ α β hθ hβ hU center
    apply le_trans ?_ hh
    have hball : MeasurableSet {p | dist (q • Matrix.toEuclideanLin Q⁻¹ (vel p - u)) center ≤ r} := by
      have hlin : Continuous (Matrix.toEuclideanLin Q⁻¹) :=
        (Matrix.toEuclideanLin Q⁻¹).continuous_of_finiteDimensional
      apply measurableSet_le _ measurable_const
      exact (hlin.measurable.comp (hvel.sub_const u)).const_smul q |>.dist measurable_const
    rw [Measure.restrict_apply hball]
    apply measure_mono
    intro p hp
    exact ⟨hp.2, hA hp.1⟩
  · have he : (n : ENNReal) * cap =
        ((n : ENNReal) * 9 * ((α / β) / θ)) * μ (F ∩ obs ⁻¹' C) := by
      dsimp [cap]
      ring
    rw [he]
    exact (mul_le_mul' hsmall le_rfl).trans_lt hheavy

end

end Submission.Lib.K4PotentialStripAtlas
