import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingGeometry
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.OrthonormalPair

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (scal)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The full pointwise region controls every unit sectional curvature, including planes
not belonging to an initially chosen frame. -/
theorem pointPowerPinching_sectional_estimates (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 4)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hpinch : PointPowerPinching g R ε)
    (x : M) (u v : TangentSpace I x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (huv : g.inner x u v = 0) :
    |g.inner x (R x u v v) u - scalarTrace g R x /
      ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))| ≤
        ε * scalarTrace g R x ^ (pinchingExponent (Module.finrank ℝ E) / 2) ∧
    scalarTrace g R x / (2 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) ≤
      g.inner x (R x u v v) u ∧ |g.inner x (R x u v v) u| ≤ scalarTrace g R x := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  obtain ⟨b, hbi, hbj⟩ := extend_orthonormal_pair (V := TangentSpace I x)
    (by rw [Fintype.card_fin]; rfl : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x))
    i j hij u v hu hv huv
  have hb : ∀ a c, g.inner x (b a) (b c) = if a = c then 1 else 0 := b.inner_eq_ite
  let Q := pointCurvatureArray g R x b
  have hQ : Q ∈ powerPinchingSet (Module.finrank ℝ E) ε := hpinch x b hb
  have hSc : scalarTrace g R x = scal Q := point_scalar_eq_array g R x b hb hQ.1
  have hcS : roundCoefficient Q = scalarTrace g R x /
      ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)) := by
    rw [roundCoefficient, ← hSc]
  have hround : Submission.Obl.SphereFlow__PIC2__shifted_cone_step.round (Module.finrank ℝ E) i j i j = 1 := by
    simp [Submission.Obl.SphereFlow__PIC2__shifted_cone_step.round, hij, hij.symm]
  have hval : Q i j i j = g.inner x (R x u v v) u := by
    simp only [Q, pointCurvatureArray, hbi, hbj]
  have hfree : scalarFree Q i j i j = g.inner x (R x u v v) u - roundCoefficient Q := by
    simp only [scalarFree, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hround, mul_one, hval]
  have hcomp : |scalarFree Q i j i j| ≤ ‖scalarFreeEuclidean (Module.finrank ℝ E) Q‖ := by
    have hc := tensor_component_sq_le (scalarFree Q) i j i j
    have hnorm := scalarFreeEuclidean_norm_sq Q
    have hn := norm_nonneg (scalarFreeEuclidean (Module.finrank ℝ E) Q)
    have ha := abs_nonneg (scalarFree Q i j i j)
    dsimp only [defectEnergy] at hnorm
    nlinarith only [hc, hnorm, hn, ha, sq_abs (scalarFree Q i j i j)]
  have hpow := (defectEnergy_bound_iff hε (le_trans zero_le_one hQ.2.1)).mp hQ.2.2
  have hS := powerPinching_scalar_lower hn hQ
  have hp := pinchingExponent_bounds hn
  have hpower := Real.rpow_le_rpow (le_trans zero_le_one hQ.2.1) hS.2
    (show 0 ≤ pinchingExponent (Module.finrank ℝ E) / 2 by linarith)
  have herr := hcomp.trans (hpow.trans (mul_le_mul_of_nonneg_left hpower hε))
  rw [hfree, hcS, ← hSc] at herr
  refine ⟨herr, ?_, ?_⟩
  · have hrel := powerPinching_scalarFree_component hn hε hQ i j i j
    rw [hfree] at hrel
    have hc : 0 < roundCoefficient Q := by have := hQ.2.1; linarith
    have hlow : roundCoefficient Q / 2 ≤ g.inner x (R x u v v) u := by
      have hh := (abs_le.mp hrel).1
      nlinarith [mul_le_mul_of_nonneg_right hsmall hc.le]
    rw [hcS] at hlow
    simpa only [div_div, mul_comm] using hlow
  · have hbnd := powerPinching_component hn hε (by linarith : ε ≤ 1 / 2) hQ i j i j
    rwa [hval, ← hSc] at hbnd

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
