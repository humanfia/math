import Submission.Lib.DiskGraphCalculus.Closed
import Submission.Lib.DiskGraphCalculus.LinkingSpheres
import Submission.Lib.TetrahedronIntegral

/-!
# Differential calculus for the tetrahedron integral

The eighteen-form remains closed under variation of all six edge maps.
In particular, the same calculation applies on the parameter space of a
family of configurations. The product of independent normalized linking
forms has integral one in the product orientation.

Adapted from: here:o003
-/

namespace Submission.Lib.DiskGraphCalculus

open Submission.Lib.TetrahedronIntegral
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem differentiableAt_pull {f : P → Q} {η : ThreeForm Q} {x : P}
    (hf : ContDiffAt ℝ ∞ f x) (hη : DifferentiableAt ℝ η (f x)) :
    DifferentiableAt ℝ (pull f η) x :=
  (hη.comp x (hf.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)

theorem differentiableAt_interior {p : SmoothLoop} (w : Propagator p) {z : PairChart}
    (hb : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    DifferentiableAt ℝ (interior w.form) z := by
  let d (y : PairChart) := y.2.2 - y.2.1
  let F (y : PairChart) : PolarChart := (y.1, y.2.1, ‖d y‖, NormedSpace.normalize (d y))
  have hn : d z ≠ 0 := sub_ne_zero.mpr hd.symm
  have hder : ContDiffAt ℝ ∞ d z := (contDiff_snd.comp contDiff_snd).contDiffAt.sub
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖d y‖) z := (contDiffAt_norm ℝ hn).comp z hder
  have hu : ContDiffAt ℝ ∞ (fun y ↦ NormedSpace.normalize (d y)) z :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hder
  have hF : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk (hnorm.prodMk hu))
  have hω := w.smooth (F z) hb (norm_nonneg (d z)) (NormedSpace.norm_normalize_eq_one_iff.mpr hn)
  exact differentiableAt_pull (η := w.form) hF (hω.differentiableAt (by simp))

/-- The tetrahedron form is closed on any smooth family of pair evaluations
lying in the admissible distinct-point locus. In a homotopy the parameter
space may have dimension nineteen or higher. -/
theorem closed_propagator_product {p : SmoothLoop} (w : Propagator p) (f : Fin 6 → P → PairChart)
    {x : P} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (hb : ∀ i, (f i x).1 ∈ square) (hd : ∀ i, (f i x).2.1 ≠ (f i x).2.2) :
    extDeriv (fun y ↦ numberedEdgeWedge finProdFinEquiv
      (fun i ↦ pull (f i) (interior w.form) y)) x = 0 := by
  apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv
    (fun i ↦ pull (f i) (interior w.form))
  · exact fun i ↦ differentiableAt_pull (hf i) (differentiableAt_interior w (hb i) (hd i))
  · intro i
    change extDeriv (fun y ↦ (interior w.form (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)) x = 0
    rw [extDeriv_pullback (differentiableAt_interior w (hb i) (hd i)) (hf i) (by simp),
      w.closed _ (hb i) (hd i)]
    ext
    rfl

private theorem contDiff_edgeProjection (i : Fin 6) : ContDiff ℝ ∞ (edgeProjection i) := by
  delta edgeProjection parameter vertex
  fun_prop

private theorem endpoints_ne {z : Total} (hz : z ∈ configurations) (i : Fin 6) :
    (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
  apply hz.2.ne
  fin_cases i <;> decide

private def wedgeEvaluationFunction {k : ℕ} (η : Fin k → Q → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) (y : Q) := Submission.Lib.DiskGraphForms.edgeWedge (η · y) v

private theorem differentiableAt_wedge_evaluation {k : ℕ} (η : Fin k → Q → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin k × Fin 3 → P) {z : Q} (hη : ∀ i, DifferentiableAt ℝ (η i) z) :
    DifferentiableAt ℝ (wedgeEvaluationFunction η v) z := by
  have hd := differentiableAt_pi.mpr hη
  have hW : DifferentiableAt ℝ (fun y ↦ Submission.Lib.DiskGraphForms.edgeWedge (η · y)) z :=
    ((contDiff_edgeWedge (r := ∞)).contDiffAt.differentiableAt (by simp)).comp z hd
  exact (ContinuousAlternatingMap.apply ℝ P ℝ v).differentiableAt.comp z hW

private theorem differentiableAt_edge {p : SmoothLoop} (w : Propagator p) {z : Total}
    (hz : z ∈ configurations) (i : Fin 6) :
    DifferentiableAt ℝ (pull (edgeProjection i) (interior w.form)) z :=
  differentiableAt_pull (contDiff_edgeProjection i).contDiffAt
    (differentiableAt_interior w hz.1 (endpoints_ne hz i))

private theorem density_fun (η : ThreeForm PolarChart) : density η =
    wedgeEvaluationFunction (P := Total) (Q := Total) (fun e : Fin 6 ↦ pull (edgeProjection e) (interior η))
      (fun i : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) := by
  funext y
  delta density wedgeEvaluationFunction
  let f : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ := fun e ↦ pull (edgeProjection e) (interior η) y
  let g (e : Fin 6) := pull (edgeProjection e) (interior η)
  -- Keep the two edge families opaque to the eighteen-slot permutation sum.
  have h : f = (g · y) := rfl
  exact congrArg (fun θ : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦
    Submission.Lib.DiskGraphForms.edgeWedge θ
      (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i))) h

theorem differentiableAt_density {p : SmoothLoop} (w : Propagator p) {z : Total}
    (hz : z ∈ configurations) : DifferentiableAt ℝ (density w.form) z := by
  rw [density_fun]
  exact differentiableAt_wedge_evaluation _ _ (differentiableAt_edge w hz)

open Submission.Lib.DiskAngular Submission.Lib.DiskGraphForms

private theorem normalizedAngular_zero : normalizedAngular (0 : E) = 0 := by
  ext v
  change (2 * Real.pi ^ 2)⁻¹ • (fourVolume.curryLeft (NormedSpace.normalize (0 : E)))
    (fun j ↦ fderiv ℝ NormedSpace.normalize 0 (v j)) = 0
  simp

/-- The integrand vanishes wherever every edge is governed by the exterior
prescription. In particular, any nonzero contribution requires at least
two vertices in the fixed exterior cutoff ball. -/
theorem density_exterior_zero {p : SmoothLoop} (w : Propagator p) :
    ∃ R > (1 : ℝ), ∀ z ∈ configurations,
      (∀ e, R < max ‖(edgeProjection e z).2.1‖ ‖(edgeProjection e z).2.2‖) →
      density w.form z = 0 := by
  obtain ⟨R, hR, hfar⟩ := w.exterior
  refine ⟨R, hR, ?_⟩
  intro z hz hmax
  let a : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
  let b : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
  let x (y : Total) (i : Fin 4) := vertex y i +
    (parameter y).1 • (p.motion ((parameter y).2, vertex y i) - vertex y i)
  have hx (i : Fin 4) : DifferentiableAt ℝ (fun y ↦ x y i) z := by
    suffices h : ContDiff ℝ ∞ (fun y ↦ x y i) from h.differentiable (by simp) z
    dsimp only [x]
    delta parameter vertex
    have hp := p.smooth_motion
    fun_prop
  have hagree (i : Fin 6) : pull (edgeProjection i) (interior w.form) z = internalEdgeForm a b x z i := by
    have hD : DifferentiableAt ℝ (exteriorDifference p) (edgeProjection i z) := by
      delta exteriorDifference
      dsimp only
      have hp := p.smooth_motion.differentiable (by simp)
      fun_prop
    have heq : exteriorDifference p ∘ edgeProjection i = fun y ↦ x y (b i) - x y (a i) := rfl
    change (interior w.form (edgeProjection i z)).compContinuousLinearMap _ = _
    rw [hfar _ hz.1 (endpoints_ne hz i) (hmax i)]
    delta internalEdgeForm
    rw [← heq, fderiv_comp z hD ((contDiff_edgeProjection i).differentiable (by simp) z)]
    rfl
  have hw : edgeWedge (internalEdgeForm a b x z) = 0 := by
    by_cases hsep : ∀ i, x z (a i) ≠ x z (b i)
    · exact totalCollision_internal a b hx hsep
    · push Not at hsep
      obtain ⟨i, hi⟩ := hsep
      change edgeWedgeMultilinear (internalEdgeForm a b x z) = 0
      apply edgeWedgeMultilinear.map_coord_zero i
      delta internalEdgeForm
      rw [hi, sub_self, normalizedAngular_zero]
      ext
      rfl
  delta density
  simp only [hagree, hw]
  rfl

end

end Submission.Lib.DiskGraphCalculus
