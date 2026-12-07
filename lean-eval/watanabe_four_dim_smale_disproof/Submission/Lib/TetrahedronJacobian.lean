import Submission.Lib.TetrahedronLocalization
import Submission.Lib.TetrahedronDegree
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The scalar density in the oriented sphere frames

In each angular factor the three tangent coordinates are the inner products
with the displayed quaternionic frame. The product of the six angular forms
therefore gives the signed Jacobian divided by the sixth power of the
three-sphere area.

Adapted from: here:o012
-/

namespace Submission.Lib.TetrahedronJacobian

open Matrix NormedSpace MeasureTheory
open Submission.Lib.DiskAngular Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open Submission.Lib.TetrahedronLocalization Submission.Lib.DiskGraphForms
open scoped ContDiff

noncomputable section

private def coordinateVolume : EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩

private def frameCoordinates (x : E) : E →L[ℝ] EdgeCoordinates :=
  ContinuousLinearMap.pi (fun j ↦ innerSL ℝ (sphereFrame x j))

/-- The matrix of the three tangential coordinates gives the solid angle determinant,
including the sign of the quaternionic frame. -/
private theorem frame_det (x : E) (v : Fin 3 → E) :
    coordinateVolume (fun i ↦ frameCoordinates x (v i)) = ‖x‖ ^ 2 * fourVolume.curryLeft x v := by
  change (Matrix.of (fun i j : Fin 3 ↦ inner ℝ (sphereFrame x j) (v i))).det =
    ‖x‖ ^ 2 * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Matrix.vecCons x v)
  rw [Matrix.det_fin_three, Module.Basis.det_apply, Matrix.det_succ_column_zero, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, Module.Basis.toMatrix_apply, Matrix.det_fin_three,
    Fin.succAbove, Matrix.submatrix_apply, PiLp.inner_apply, sphereFrame,
    Real.norm_eq_abs, WithLp.ofLp_toLp]
  ring

private def normalizedVolume : EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ := (2 * Real.pi ^ 2)⁻¹ • coordinateVolume

private theorem normalizedAngular_frameCoordinates {x : E} (hx : ‖x‖ = 1) :
    normalizedAngular x = normalizedVolume.compContinuousLinearMap (frameCoordinates x) := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  ext v
  rw [normalizedAngular, angular_eq hn, hx]
  change (2 * Real.pi ^ 2)⁻¹ • ((1 : ℝ)⁻¹ ^ 4 • fourVolume.curryLeft x v) =
    (2 * Real.pi ^ 2)⁻¹ • coordinateVolume (fun i ↦ frameCoordinates x (v i))
  simp [frame_det, hx]

private theorem normalizedVolume_basis : normalizedVolume (Pi.basisFun ℝ (Fin 3)) = (2 * Real.pi ^ 2)⁻¹ := by
  have h : Matrix.of (fun i j : Fin 3 ↦ Pi.basisFun ℝ (Fin 3) i j) = 1 := by
    ext i j
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  change (2 * Real.pi ^ 2)⁻¹ * (Matrix.of (fun i j : Fin 3 ↦ Pi.basisFun ℝ (Fin 3) i j)).det = _
  rw [h, Matrix.det_one, mul_one]

private def pairPolar (x : PairChart) : PolarChart :=
  let d := x.2.2 - x.2.1
  (x.1, x.2.1, ‖d‖, normalize d)

private theorem differentiable_pairPolar {y : PairChart} (hy : y.2.1 ≠ y.2.2) :
    DifferentiableAt ℝ pairPolar y := by
  let d (x : PairChart) := x.2.2 - x.2.1
  have hd : DifferentiableAt ℝ d y := by dsimp only [d]; fun_prop
  have hn : d y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hr := (contDiffAt_norm ℝ hn).differentiableAt (n := ∞) (by simp) |>.comp y hd
  exact differentiableAt_fst.prodMk ((differentiableAt_fst.comp y differentiableAt_snd).prodMk
    (hr.prodMk ((hr.inv (norm_ne_zero_iff.mpr hn)).smul hd)))

private theorem edgeProjection_smooth (e : Fin 6) : ContDiff ℝ ∞ (edgeProjection e) := by
  delta edgeProjection parameter vertex
  fun_prop

private theorem edge_ne {z : Total} (hz : z ∈ configurations) (e : Fin 6) :
    (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 := by
  apply hz.2.ne
  fin_cases e <;> decide

/-- Pulling the polar angular form to an edge agrees with pulling back along the
single evaluated direction, including derivatives in both base coordinates. -/
theorem pull_edgeMap {p : SmoothLoop} (g : DirectionMap p) {z : Total}
    (hz : z ∈ configurations) (e : Fin 6) :
    pull (edgeProjection e) (interior (pull g.toFun normalizedAngular)) z =
      (normalizedAngular (edgeMap g e z)).compContinuousLinearMap (fderiv ℝ (edgeMap g e) z) := by
  let y := edgeProjection e z
  have hn : y.2.2 - y.2.1 ≠ 0 := sub_ne_zero.mpr (edge_ne hz e).symm
  have hp : DifferentiableAt ℝ pairPolar y := differentiable_pairPolar (edge_ne hz e)
  have hg := (g.smooth (pairPolar y) hz.1 (norm_nonneg _)
    (norm_normalize_eq_one_iff.mpr hn)).differentiableAt (by simp)
  have he := (edgeProjection_smooth e).differentiable (by simp) z
  change _ = (normalizedAngular (g.toFun (pairPolar y))).compContinuousLinearMap
    (fderiv ℝ ((g.toFun ∘ pairPolar) ∘ edgeProjection e) z)
  rw [fderiv_comp z (hg.comp y hp) he, fderiv_comp y hg hp]
  rfl

private def tangentDerivative {p : SmoothLoop} (g : DirectionMap p) (z : Total) (e : Fin 6) :
    Total →L[ℝ] EdgeCoordinates :=
  (frameCoordinates (edgeMap g e z)).comp (fderiv ℝ (edgeMap g e) z)

private theorem wedge_in_tangent_coordinates {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (a : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) (D : Fin k → P →L[ℝ] EdgeCoordinates)
    (ha : ∀ i, a i = normalizedVolume.compContinuousLinearMap (D i)) :
    edgeWedge a v = ((2 * Real.pi ^ 2)⁻¹) ^ k *
      (Matrix.of (fun r c : Fin k × Fin 3 ↦ D r.1 (v c) r.2)).det := by
  rw [show a = _ from funext ha, edgeWedge_incidence (fun _ ↦ normalizedVolume)]
  simp only [normalizedVolume_basis, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The `(3!)⁻⁶` in the angular wedge cancels the internal permutations, so
the only normalization factor is the inverse area of each sphere. -/
theorem density_eq_jacobian {p : SmoothLoop} (g : DirectionMap p) {z : Total}
    (hz : z ∈ configurations) :
    density (pull g.toFun normalizedAngular) z = ((2 * Real.pi ^ 2)⁻¹) ^ 6 * jacobian g z := by
  have hedge (e : Fin 6) : pull (edgeProjection e) (interior (pull g.toFun normalizedAngular)) z =
      normalizedVolume.compContinuousLinearMap (tangentDerivative g z e) := by
    rw [pull_edgeMap g hz]
    let y := edgeProjection e z
    have hu : ‖edgeMap g e z‖ = 1 := g.unit (pairPolar y) hz.1 (norm_nonneg _)
      (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr (edge_ne hz e).symm))
    rw [normalizedAngular_frameCoordinates hu]
    rfl
  let M : Matrix (Fin 18) (Fin 18) ℝ := incidenceMatrix (tangentDerivative g z)
  have hM : (Matrix.of (fun r c : Fin 6 × Fin 3 ↦ tangentDerivative g z r.1
      (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv c)) r.2)) = M.submatrix finProdFinEquiv finProdFinEquiv := by
    ext r c
    simp [M, incidenceMatrix]
  delta density
  refine (wedge_in_tangent_coordinates (fun e ↦ pull (edgeProjection e) (interior (pull g.toFun normalizedAngular)) z)
    (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) _ hedge).trans ?_
  rw [hM, Matrix.det_submatrix_equiv_self]
  rfl

/-- The raw integral of the powered direction form written entirely in terms
of the signed determinant used by `HasSignedCount`. -/
theorem pullbackIntegral_eq_jacobian {p : SmoothLoop} (g : DirectionMap p) :
    pullbackIntegral g = ((2 * Real.pi ^ 2)⁻¹) ^ 6 * ∫ z in configurations, jacobian g z := by
  change (∫ z in configurations, density (pull g.toFun normalizedAngular) z) = _
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_configurations (fun _ hz ↦ density_eq_jacobian g hz)

end

end Submission.Lib.TetrahedronJacobian
