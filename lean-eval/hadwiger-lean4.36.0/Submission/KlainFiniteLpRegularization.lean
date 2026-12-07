import Submission.KlainSymmetricApproximation

open LeanEval.ConvexGeometry
open Filter
open scoped Classical NNReal Pointwise Topology

namespace Submission

noncomputable def scaledCoordinateVertices (n : ℕ) (scale : ℝ≥0) :
    Finset (E n) :=
  Finset.univ.image fun coordinate : Fin n =>
    (scale : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ) coordinate

noncomputable def regularizedVertices {n : ℕ} (vertices : Finset (E n))
    (scale : ℝ≥0) : Finset (E n) :=
  vertices ∪ scaledCoordinateVertices n scale

theorem mem_scaledCoordinateVertices (n : ℕ) (scale : ℝ≥0)
    (coordinate : Fin n) :
    (scale : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ) coordinate ∈
      scaledCoordinateVertices n scale := by
  apply Finset.mem_image.mpr
  exact ⟨coordinate, Finset.mem_univ coordinate, rfl⟩

theorem regularizedVertices_nonempty {n : ℕ} {vertices : Finset (E n)}
    (hvertices : vertices.Nonempty) (scale : ℝ≥0) :
    (regularizedVertices vertices scale).Nonempty :=
  hvertices.mono Finset.subset_union_left

theorem regularizedVertices_span_eq_top {n : ℕ}
    (vertices : Finset (E n)) {scale : ℝ≥0} (hscale : 0 < scale) :
    Submodule.span ℝ (regularizedVertices vertices scale : Set (E n)) = ⊤ := by
  let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  apply le_antisymm le_top
  rw [← basis.span_eq]
  apply Submodule.span_le.mpr
  rintro point ⟨coordinate, rfl⟩
  have hscaled : (scale : ℝ) • basis coordinate ∈
      regularizedVertices vertices scale := by
    apply Finset.mem_union_right
    exact mem_scaledCoordinateVertices n scale coordinate
  have hscaledSpan : (scale : ℝ) • basis coordinate ∈
      Submodule.span ℝ (regularizedVertices vertices scale : Set (E n)) :=
    Submodule.subset_span hscaled
  have hscaleReal : (scale : ℝ) ≠ 0 := by positivity
  have hbasis : basis coordinate =
      (scale : ℝ)⁻¹ • ((scale : ℝ) • basis coordinate) := by
    rw [← mul_smul, inv_mul_cancel₀ hscaleReal, one_smul]
  rw [hbasis]
  exact Submodule.smul_mem _ _ hscaledSpan

theorem finiteLpEvaluation_regularized_injective {n : ℕ}
    (vertices : Finset (E n)) {scale : ℝ≥0} (hscale : 0 < scale)
    (index : ℕ) :
    Function.Injective
      (finiteLpEvaluation (regularizedVertices vertices scale) index) := by
  intro first second heq
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro coordinate
  let scaled : regularizedVertices vertices scale :=
    ⟨(scale : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ) coordinate,
      Finset.mem_union_right _ (mem_scaledCoordinateVertices n scale coordinate)⟩
  have hcoordinate := congrArg (fun values => values scaled) heq
  change first ((scale : ℝ) •
      (EuclideanSpace.basisFun (Fin n) ℝ) coordinate) =
    second ((scale : ℝ) •
      (EuclideanSpace.basisFun (Fin n) ℝ) coordinate) at hcoordinate
  simp only [map_smul, smul_eq_mul] at hcoordinate
  exact mul_left_cancel₀ (by positivity : (scale : ℝ) ≠ 0) hcoordinate

theorem finiteLpEvaluation_regularized_norm_pos {n : ℕ}
    (vertices : Finset (E n)) {scale : ℝ≥0} (hscale : 0 < scale)
    (index : ℕ) {functional : StrongDual ℝ (E n)}
    (hfunctional : functional ≠ 0) :
    0 < ‖finiteLpEvaluation (regularizedVertices vertices scale) index
      functional‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  have heq : finiteLpEvaluation (regularizedVertices vertices scale) index
      functional =
      finiteLpEvaluation (regularizedVertices vertices scale) index 0 := by
    simpa only [map_zero] using hzero
  have := finiteLpEvaluation_regularized_injective vertices hscale index heq
  exact hfunctional this

theorem exists_finiteLpEvaluation_regularized_unit_lowerBound {n : ℕ}
    [Nontrivial (E n)] (vertices : Finset (E n)) {scale : ℝ≥0}
    (hscale : 0 < scale) (index : ℕ) :
    ∃ lowerBound : ℝ, 0 < lowerBound ∧
      ∀ functional : StrongDual ℝ (E n), ‖functional‖ = 1 →
        lowerBound ≤
          ‖finiteLpEvaluation (regularizedVertices vertices scale) index
            functional‖ := by
  let support : StrongDual ℝ (E n) → ℝ := fun functional =>
    ‖finiteLpEvaluation (regularizedVertices vertices scale) index functional‖
  have hcontinuous : Continuous support := by
    exact (finiteLpEvaluation
      (regularizedVertices vertices scale) index).continuous.norm
  have hsphereNonempty :
      (Metric.sphere (0 : StrongDual ℝ (E n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨minimizer, hminimizer, hminimum⟩ :=
    (isCompact_sphere (0 : StrongDual ℝ (E n)) 1).exists_isMinOn
      hsphereNonempty hcontinuous.continuousOn
  refine ⟨support minimizer, ?_, ?_⟩
  · apply finiteLpEvaluation_regularized_norm_pos vertices hscale index
    intro hzero
    subst minimizer
    have hnorm : ‖(0 : StrongDual ℝ (E n))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp hminimizer
    rw [norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro functional hfunctional
    exact hminimum (mem_sphere_zero_iff_norm.mpr hfunctional)

theorem finiteLpEvaluation_norm_eq_powerSum {n : ℕ}
    (vertices : Finset (E n)) (index : ℕ)
    (functional : StrongDual ℝ (E n)) :
    ‖finiteLpEvaluation vertices index functional‖ =
      (∑ vertex : vertices,
        |functional vertex.1| ^ (finiteLpExponent index).toReal) ^
          (1 / (finiteLpExponent index).toReal) := by
  have hexponent : 0 < (finiteLpExponent index).toReal := by
    rw [finiteLpExponent, ENNReal.toReal_natCast]
    positivity
  simpa only [finiteLpEvaluation_apply, Real.norm_eq_abs] using
    PiLp.norm_eq_sum hexponent (finiteLpEvaluation vertices index functional)

theorem symmetrizedVertexSupport_nonnegative {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (functional : StrongDual ℝ (E n)) :
    0 ≤ symmetrizedVertexSupport vertices hvertices functional := by
  exact (abs_nonneg (functional hvertices.choose)).trans
    (abs_functional_le_symmetrizedVertexSupport
      vertices hvertices functional hvertices.choose_spec)

theorem norm_scaledCoordinateVertex {n : ℕ} (scale : ℝ≥0)
    {vertex : E n} (hvertex : vertex ∈ scaledCoordinateVertices n scale) :
    ‖vertex‖ = scale := by
  rw [scaledCoordinateVertices, Finset.mem_image] at hvertex
  obtain ⟨coordinate, _hcoordinate, rfl⟩ := hvertex
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg scale.coe_nonneg]
  simp only [OrthonormalBasis.norm_eq_one]
  ring

theorem symmetrizedVertexSupport_regularized_le {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (scale : ℝ≥0) (functional : StrongDual ℝ (E n)) :
    symmetrizedVertexSupport (regularizedVertices vertices scale)
        (regularizedVertices_nonempty hvertices scale) functional ≤
      symmetrizedVertexSupport vertices hvertices functional +
        ‖functional‖ * scale := by
  apply (Finset.sup'_le_iff (regularizedVertices_nonempty hvertices scale)
    (fun vertex => |functional vertex|)).mpr
  intro vertex hvertex
  rw [regularizedVertices, Finset.mem_union] at hvertex
  rcases hvertex with hvertex | hvertex
  · exact (abs_functional_le_symmetrizedVertexSupport
      vertices hvertices functional hvertex).trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) scale.coe_nonneg))
  · calc
      |functional vertex| ≤ ‖functional‖ * ‖vertex‖ :=
        functional.le_opNorm vertex
      _ = ‖functional‖ * scale := by
        rw [norm_scaledCoordinateVertex scale hvertex]
      _ ≤ symmetrizedVertexSupport vertices hvertices functional +
          ‖functional‖ * scale :=
        le_add_of_nonneg_left
          (symmetrizedVertexSupport_nonnegative vertices hvertices functional)

theorem symmetrizedVertexSupport_le_regularized {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (scale : ℝ≥0) (functional : StrongDual ℝ (E n)) :
    symmetrizedVertexSupport vertices hvertices functional ≤
      symmetrizedVertexSupport (regularizedVertices vertices scale)
        (regularizedVertices_nonempty hvertices scale) functional := by
  apply (Finset.sup'_le_iff hvertices
    (fun vertex => |functional vertex|)).mpr
  intro vertex hvertex
  exact abs_functional_le_symmetrizedVertexSupport
    (regularizedVertices vertices scale)
    (regularizedVertices_nonempty hvertices scale) functional
    (Finset.mem_union_left _ hvertex)

theorem dist_symmetrizedPolytopeBody_regularized_le {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (scale : ℝ≥0) :
    dist
      (symmetrizedPolytopeBody (regularizedVertices vertices scale)
        (regularizedVertices_nonempty hvertices scale))
      (symmetrizedPolytopeBody vertices hvertices) ≤ scale := by
  apply dist_convexBody_le_of_dualSupport_le _ _ scale scale.coe_nonneg
  · intro functional
    rw [convexBodyDualSupport_symmetrizedPolytopeBody,
      convexBodyDualSupport_symmetrizedPolytopeBody]
    exact symmetrizedVertexSupport_regularized_le
      vertices hvertices scale functional
  · intro functional
    rw [convexBodyDualSupport_symmetrizedPolytopeBody,
      convexBodyDualSupport_symmetrizedPolytopeBody]
    exact (symmetrizedVertexSupport_le_regularized
      vertices hvertices scale functional).trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) scale.coe_nonneg))

theorem exists_regularizedFiniteLpBody_tendsto {n : ℕ}
    (body : ConvexBody (E n)) (hbody : negBody body = body) :
    ∃ (vertices : ℕ → Finset (E n)) (scales : ℕ → ℝ≥0)
        (indices : ℕ → ℕ),
      (∀ index, (vertices index).Nonempty) ∧
      (∀ index, 0 < scales index) ∧
      (∀ index,
        Submodule.span ℝ
          (regularizedVertices (vertices index) (scales index) : Set (E n)) = ⊤) ∧
      Tendsto
        (fun index => finiteLpBody
          (regularizedVertices (vertices index) (scales index)) (indices index))
        atTop (𝓝 body) := by
  obtain ⟨polytopes, hpolytopes, hpolytopesTendsto⟩ :=
    exists_originSymmetricPolytopeBody_tendsto body hbody
  have hrepresentations : ∀ index : ℕ,
      ∃ vertices : Finset (E n), ∃ hvertices : vertices.Nonempty,
        polytopeBody vertices hvertices = polytopes index := by
    intro index
    obtain ⟨vertices, hvertices, hpolytope⟩ := (hpolytopes index).1
    exact ⟨vertices, hvertices, hpolytope.symm⟩
  choose vertices hvertices hpolytope using hrepresentations
  have hsymmetrized : ∀ index,
      symmetrizedPolytopeBody (vertices index) (hvertices index) =
        polytopes index := by
    intro index
    rw [← hpolytope index]
    apply le_antisymm
    · exact symmetrizedPolytopeBody_subset_of_symmetric
        (by simpa only [hpolytope index] using (hpolytopes index).2)
        (hvertices index) le_rfl
    · exact polytopeBody_subset_symmetrizedPolytopeBody
        (vertices index) (hvertices index)
  let scales : ℕ → ℝ≥0 := fun index =>
    ⟨1 / ((index : ℝ) + 1), by positivity⟩
  have hscales : ∀ index, 0 < scales index := by
    intro index
    change 0 < 1 / ((index : ℝ) + 1)
    positivity
  let regularizedPolytopes : ℕ → ConvexBody (E n) := fun index =>
    symmetrizedPolytopeBody
      (regularizedVertices (vertices index) (scales index))
      (regularizedVertices_nonempty (hvertices index) (scales index))
  have hregularizedTendsto : Tendsto regularizedPolytopes atTop (𝓝 body) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hpolytopeDist : Tendsto (fun index => dist (polytopes index) body)
        atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hpolytopesTendsto
    have hscaleTendsto : Tendsto (fun index : ℕ => (scales index : ℝ))
        atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    apply squeeze_zero (fun _ => dist_nonneg) (fun index => ?_)
      (by simpa only [zero_add] using hscaleTendsto.add hpolytopeDist)
    calc
      dist (regularizedPolytopes index) body ≤
          dist (regularizedPolytopes index) (polytopes index) +
            dist (polytopes index) body := dist_triangle _ _ _
      _ ≤ (scales index : ℝ) + dist (polytopes index) body := by
        apply add_le_add _ le_rfl
        change dist
          (symmetrizedPolytopeBody
            (regularizedVertices (vertices index) (scales index))
            (regularizedVertices_nonempty (hvertices index) (scales index)))
          (polytopes index) ≤ (scales index : ℝ)
        rw [← hsymmetrized index]
        exact dist_symmetrizedPolytopeBody_regularized_le
          (vertices index) (hvertices index) (scales index)
  have hfiniteLpTendsto : ∀ index,
      Tendsto
        (finiteLpBody
          (regularizedVertices (vertices index) (scales index)))
        atTop (𝓝 (regularizedPolytopes index)) := by
    intro index
    exact tendsto_finiteLpBody_symmetrizedPolytopeBody
      (regularizedVertices (vertices index) (scales index))
      (regularizedVertices_nonempty (hvertices index) (scales index))
  have hexists : ∀ index : ℕ, ∃ lpIndex : ℕ,
      dist
        (finiteLpBody (regularizedVertices (vertices index) (scales index)) lpIndex)
        (regularizedPolytopes index) < 1 / ((index : ℝ) + 1) := by
    intro index
    have hpositive : 0 < 1 / ((index : ℝ) + 1) := by positivity
    have heventually : ∀ᶠ lpIndex : ℕ in atTop,
        dist
          (finiteLpBody
            (regularizedVertices (vertices index) (scales index)) lpIndex)
          (regularizedPolytopes index) < 1 / ((index : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp (hfiniteLpTendsto index)).eventually
        (Iio_mem_nhds hpositive)
    obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp heventually
    exact ⟨threshold, hthreshold threshold le_rfl⟩
  choose indices hindices using hexists
  refine ⟨vertices, scales, indices, hvertices, hscales,
    fun index => regularizedVertices_span_eq_top
      (vertices index) (hscales index), ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hregularizedDist : Tendsto
      (fun index => dist (regularizedPolytopes index) body) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hregularizedTendsto
  have herror : Tendsto (fun index : ℕ => 1 / ((index : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero (fun _ => dist_nonneg) (fun index => ?_)
    (by simpa only [zero_add] using herror.add hregularizedDist)
  exact (dist_triangle _ (regularizedPolytopes index) body).trans
    (add_le_add (hindices index).le le_rfl)

end Submission
