-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/HeightChart.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FieldCoordinates

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Manifold Topology
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- NoExotic.exists_partialDiffeomorph_of_contDiffOn.
theorem NoExotic.exists_partialDiffeomorph_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hinv : (fderiv ℝ f x).IsInvertible) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ U ∧ (Φ : E → F) = f := by
  obtain ⟨A,hA⟩ := hinv
  have hdf : HasFDerivAt f (A : E →L[ℝ] F) x := by
    rw [hA]
    exact ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e,xe,sub,eq⟩ := CornerCoordinates.smooth_inverse_chart hU hf x hx A hdf
  exact ⟨e,xe,sub,funext eq⟩

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.RegularLevel.surjective_of_ne_zero.
theorem Smale.RegularLevel.surjective_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : Function.Surjective L := by
  have hex : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  intro r
  refine ⟨(r / L v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.RegularLevel.finrank_kernel_add_one.
theorem Smale.RegularLevel.finrank_kernel_add_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    Module.finrank ℝ L.ker + 1 = Module.finrank ℝ E := by
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (surjective_of_ne_zero hL)
  have hdim := L.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ L.range + Module.finrank ℝ L.ker = Module.finrank ℝ E at hdim
  rw [hr, finrank_top, Module.finrank_self] at hdim
  omega

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.RegularLevel.exists_height_partialDiffeomorph.
theorem Smale.RegularLevel.exists_height_partialDiffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {U : Set E} {x : E} (hU : IsOpen U)
    (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hreg : fderiv ℝ f x ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (fderiv ℝ f x).ker) E (ℝ × (fderiv ℝ f x).ker) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ U ∧ (∀ y, (Φ y).1 = f y) ∧ Φ x = (f x, 0) := by
  let L := fderiv ℝ f x
  have hs : HasStrictFDerivAt f L x :=
    (hf.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt_fderiv (by simp)
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (surjective_of_ne_zero hreg)
  have hk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let φ := hs.implicitFunctionDataOfComplemented f L hr hk
  have hg : ContDiffOn ℝ ∞ φ.prodFun U := by
    apply hf.prodMk
    change ContDiffOn ℝ ∞ (fun y => Classical.choose hk (y - x)) U
    exact (Classical.choose hk).contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const)
  obtain ⟨Φ, hΦ, hΦU, hΦf⟩ :=
    NoExotic.exists_partialDiffeomorph_of_contDiffOn hU hx hg φ.isInvertible_fderiv_prodFun
  refine ⟨Φ, hΦ, hΦU, ?_, ?_⟩
  · intro y
    rw [hΦf]
    rfl
  · rw [hΦf]
    change (f x, Classical.choose hk (x - x)) = (f x, 0)
    simp

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.RegularLevel.Model.
abbrev Smale.RegularLevel.Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.RegularLevel.exists_native_height_chart.
theorem Smale.RegularLevel.exists_native_height_chart {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : x ∉ Smale.ManifoldMorse.criticalPoints E f) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Model E) M (ℝ × Model E) ∞,
      x ∈ Φ.source ∧ (∀ y ∈ Φ.source, (Φ y).1 = f y) ∧ Φ x = (f x, 0) := by
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxe : x ∈ e.source := mem_chart_source E x
  let c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  have hreg : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := fun h =>
    hx ((Smale.ManifoldMorse.mem_criticalPoints_iff hf he hxe).mpr h)
  obtain ⟨d, hd, -, hfirst, hcenter⟩ :=
    exists_height_partialDiffeomorph e.open_target (e.map_source hxe)
      (Smale.ManifoldMorse.contDiffOn_chartExpression hf he) hreg
  let L := fderiv ℝ (f ∘ e.symm) (e x)
  have hdim : Module.finrank ℝ L.ker = Module.finrank ℝ (Model E) := by
    have hh := finrank_kernel_add_one hreg
    change Module.finrank ℝ L.ker + 1 = Module.finrank ℝ E at hh
    rw [finrank_euclideanSpace_fin]
    omega
  let j : L.ker ≃L[ℝ] Model E := ContinuousLinearEquiv.ofFinrankEq hdim
  let J : (ℝ × L.ker) ≃L[ℝ] (ℝ × Model E) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr j
  let τ := J.toDiffeomorph.toPartialDiffeomorph
  refine ⟨(c.trans d).trans τ, ⟨⟨hxe, hd⟩, Set.mem_univ _⟩, ?_, ?_⟩
  · intro y hy
    change (d (e y)).1 = f y
    rw [hfirst]
    exact congrArg f (e.left_inv hy.1.1)
  · change J (d (e x)) = (f x, 0)
    rw [hcenter]
    change (f (e.symm (e x)), j 0) = (f x, 0)
    rw [e.left_inv hxe, map_zero]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
