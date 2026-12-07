/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/ObservedCellBalls.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.ObservedAngularStates
import Submission.Lib.K4PotentialStripAtlas.PhysicalBallCaps

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open MeasureTheory Set
open Submission.Lib.K4AngularCharge
open scoped ENNReal

noncomputable section

/-- Original terminal angular ceilings give small normalized velocity balls
in every native base cell. The cell may be as fine as needed: only the
single earlier entry share and the original cell mass enter the bound. -/
theorem observed_cell_normalized_velocity_ball_cap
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
    (F U : Set X) (hF : MeasurableSet F) (C : Set O) (hC : MeasurableSet C)
    (θ α β : ENNReal) (hθ : θ ≠ 0) (hβ : β ≠ 0)
    (hU : U ⊆ F ∩ {p | θ ≤ labelShare μ obs F p} ∩
      {p | G (obs p, fun i => ⌊vel p i / δ⌋) ≤ α ∧ β ≤ g (obs p)})
    (center : EuclideanSpace ℝ (Fin 2)) :
    (μ.restrict (U ∩ obs ⁻¹' C))
      {p | dist (q • Matrix.toEuclideanLin Q⁻¹ (vel p - u)) center ≤ r} ≤
      9 * ((α / β) / θ * μ (F ∩ obs ⁻¹' C)) := by
  let code : X → (Fin 2 → ℤ) := fun p i => ⌊vel p i / δ⌋
  have hcode : Measurable code := by
    refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
    have hi : Measurable (fun p => vel p i) := by fun_prop
    exact hi.div_const δ
  apply Submission.Lib.K4PotentialStripAtlas.PhysicalBallCaps.normalized_velocity_ball_grid_cap
    (μ.restrict (U ∩ obs ⁻¹' C)) vel hδ hq hQ hκ hsize hscale
    ((α / β) / θ * μ (F ∩ obs ⁻¹' C)) ?_ center
  intro z
  change (μ.restrict (U ∩ obs ⁻¹' C)) (code ⁻¹' {z}) ≤ _
  rw [Measure.restrict_apply (hcode (measurableSet_singleton z))]
  apply (measure_mono ?_).trans
    (observation_cell_angular_cap μ obs hobs code hcode lam g hg hmap G hG hmapG
      F hF C hC θ α β hθ hβ z)
  rintro p ⟨hz, hpU, hpC⟩
  have hp := hU hpU
  exact ⟨⟨⟨⟨hp.1.1, hpC⟩, hp.1.2⟩, hp.2⟩, hz⟩

end

end Submission.Lib.K4PotentialStripAtlas
