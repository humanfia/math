-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/FieldCoordinates.lean.
import Mathlib

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Manifold Topology
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.MorsePerturbation.isOpen_forall_mem_compact.
theorem Smale.MorsePerturbation.isOpen_forall_mem_compact {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {U : Set (P × X)} (hU : IsOpen U) :
    IsOpen {p : P | ∀ x ∈ K, (p, x) ∈ U} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : Set (P × K) := {q | (q.1, (q.2 : X)) ∉ U}
  have hB : IsClosed B :=
    hU.isClosed_compl.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hproj : IsClosed ((Prod.fst : P × K → P) '' B) := isClosedMap_fst_of_compactSpace B hB
  have heq : {p : P | ∀ x ∈ K, (p, x) ∈ U} = ((Prod.fst : P × K → P) '' B)ᶜ := by
    ext p
    constructor
    · intro hp ⟨⟨q, x⟩, hbad, hq⟩
      change q = p at hq
      subst q
      exact hbad (hp x x.property)
    · intro hp x hx
      by_contra hbad
      exact hp ⟨(p, ⟨x, hx⟩), hbad, rfl⟩
  rw [heq]
  exact hproj.isOpen_compl

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.ManifoldMorse.contDiffOn_chartExpression.
theorem Smale.ManifoldMorse.contDiffOn_chartExpression {E : Type*} {M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
  (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.ManifoldMorse.criticalPoints.
def Smale.ManifoldMorse.criticalPoints {M : Type*} [TopologicalSpace M] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (f : M → ℝ) : Set M :=
  {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0}

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.ManifoldMorse.mem_criticalPoints_iff.
theorem Smale.ManifoldMorse.mem_criticalPoints_iff {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source) :
    x ∈ criticalPoints E f ↔ fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
  have he' : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hcomp :
    fderiv ℝ (f ∘ e.symm) (e x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) := by
    ext v
    simpa only [mfderiv_eq_fderiv] using!
      (mfderiv_comp_apply_of_eq (e x) (hf.mdifferentiableAt (by simp))
        (he'.mdifferentiableAt_symm (e.map_source hx)) (e.left_inv hx) v)
  rw [hcomp]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 ↔ _
  constructor
  · intro h
    rw [h]
    ext v
    rfl
  · intro h
    ext v
    obtain ⟨w, hw⟩ := he'.symm.mfderiv_surjective (e.map_source hx) v
    have hh := congrArg (fun A : E →L[ℝ] ℝ => A w) h
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) w) = 0 at hh
    rw [hw] at hh
    exact hh

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.ManifoldMorse.criticalPoints_isClosed.
theorem Smale.ManifoldMorse.criticalPoints_isClosed {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) : IsClosed (criticalPoints E f) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxS : x ∈ e.source := mem_chart_source E x
  have hd := (contDiffOn_chartExpression hf he).fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  let V : Set E := e.target ∩ (fderiv ℝ (f ∘ e.symm)) ⁻¹' {0}ᶜ
  have hV : IsOpen V :=
    hd.continuousOn.isOpen_inter_preimage e.open_target
      (isClosed_singleton (x := (0 : E →L[ℝ] ℝ))).isOpen_compl
  have hU := e.continuousOn.isOpen_inter_preimage e.open_source hV
  have hxU : x ∈ e.source ∩ e ⁻¹' V :=
    ⟨hxS, e.map_source hxS, fun h => hx ((mem_criticalPoints_iff hf he hxS).mpr h)⟩
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy hc
  exact hy.2.2 ((mem_criticalPoints_iff hf he hy.1).mp hc)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.chartDirection.
def
    Smale.FlowConstruction.chartDirection {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (e : OpenPartialHomeomorph M E) (w : E) :
    (x : M) → TangentSpace 𝓘(ℝ, E) x :=
  VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e (fun y => (NormedSpace.fromTangentSpace y).symm w)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.contMDiffOn_chartDirection.
theorem Smale.FlowConstruction.contMDiffOn_chartDirection {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (w : E) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun x => (⟨x, chartDirection e w x⟩ : TangentBundle 𝓘(ℝ, E) M)) e.source := by
  have hW :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun y : E => (⟨y, (NormedSpace.fromTangentSpace y).symm w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have he' : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  intro x hx
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x).IsInvertible := ⟨he'.mfderiv hx, rfl⟩
  exact
    ((hW (e x)).mpullback_vectorField_preimage (contMDiffAt_of_mem_maximalAtlas he hx) hinv
        (by simp)).contMDiffWithinAt

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.mvfderiv_chartDirection.
theorem Smale.FlowConstruction.mvfderiv_chartDirection {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (w : E) {x : M} (hx : x ∈ e.source) :
    mvfderiv 𝓘(ℝ, E) f x (chartDirection e w x) = fderiv ℝ (f ∘ e.symm) (e x) w := by
  have he' : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have h₁ := he'.comp_symm_deriv (e.map_source hx)
  rw [e.left_inv hx] at h₁
  have hi := ContinuousLinearMap.inverse_eq h₁ (he'.symm_comp_deriv hx)
  have hc :
    fderiv ℝ (f ∘ e.symm) (e x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) := by
    ext v
    simpa only [mfderiv_eq_fderiv] using!
      (mfderiv_comp_apply_of_eq (e x) (hf.mdifferentiableAt (by simp))
        (he'.mdifferentiableAt_symm (e.map_source hx)) (e.left_inv hx) v)
  unfold chartDirection
  rw [VectorField.mpullback_apply, hi]
  exact (congrArg (fun A : E →L[ℝ] ℝ => A w) hc).symm

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.exists_unitSpeedField_near_regular.
theorem Smale.FlowConstruction.exists_unitSpeedField_near_regular {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hp : p ∉ Smale.ManifoldMorse.criticalPoints E f) :
    ∃ U : Set M,
      IsOpen U ∧
        p ∈ U ∧
          ∃ V : (x : M) → TangentSpace 𝓘(ℝ, E) x,
            ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
                (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) U ∧
              ∀ x ∈ U, mvfderiv 𝓘(ℝ, E) f x (V x) = 1 := by
  classical
  let e := chartAt E p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpS : p ∈ e.source := mem_chart_source E p
  have hdf : fderiv ℝ (f ∘ e.symm) (e p) ≠ 0 := fun h =>
    hp ((Smale.ManifoldMorse.mem_criticalPoints_iff hf he hpS).mpr h)
  have hw : ∃ w : E, fderiv ℝ (f ∘ e.symm) (e p) w ≠ 0 := by
    by_contra! h
    exact hdf (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hw
  let D : M → ℝ := fun x => fderiv ℝ (f ∘ e.symm) (e x) w
  have hder :=
    (Smale.ManifoldMorse.contDiffOn_chartExpression hf he).fderiv_of_isOpen e.open_target (m := ∞)
      (by simp)
  have hD : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ D e.source :=
    (hder.clm_apply contDiffOn_const).contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas he)
      (fun _ hx => e.map_source hx)
  let U : Set M := e.source ∩ D ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    hD.continuousOn.isOpen_inter_preimage e.open_source
      (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x => (D x)⁻¹ • chartDirection e w x
  refine ⟨U, hU, ⟨hpS, hw⟩, V, ?_, ?_⟩
  · exact
      ((hD.mono Set.inter_subset_left).inv₀ (fun _ hx => hx.2)).smul_section
        ((contMDiffOn_chartDirection he w).mono Set.inter_subset_left)
  · intro x hx
    change mvfderiv 𝓘(ℝ, E) f x ((D x)⁻¹ • chartDirection e w x) = 1
    rw [map_smul, smul_eq_mul, mvfderiv_chartDirection hf he w hx.1]
    exact inv_mul_cancel₀ hx.2

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.exists_prescribedDerivativeField.
theorem Smale.FlowConstruction.exists_prescribedDerivativeField {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {f χ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hsupp : tsupport χ ⊆ (Smale.ManifoldMorse.criticalPoints E f)ᶜ) :
    ∃ V : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
        ∀ x, mvfderiv 𝓘(ℝ, E) f x (V x) = χ x := by
  let C : (x : M) → Set (TangentSpace 𝓘(ℝ, E) x) := fun x => {w | mvfderiv 𝓘(ℝ, E) f x w = χ x}
  have hC (x : M) : Convex ℝ (C x) :=
    (convex_singleton (χ x)).linear_preimage (mvfderiv 𝓘(ℝ, E) f x).toLinearMap
  have hlocal :
    ∀ p : M,
      ∃ U ∈ 𝓝 p,
        ∃ V : (x : M) → TangentSpace 𝓘(ℝ, E) x,
          ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M))
              U ∧
            ∀ x ∈ U, V x ∈ C x := by
    intro p
    by_cases hp : p ∉ Smale.ManifoldMorse.criticalPoints E f
    · obtain ⟨U, hU, hpU, V, hV, hVunit⟩ := exists_unitSpeedField_near_regular hf hp
      refine ⟨U, hU.mem_nhds hpU, (fun x => χ x • V x), hχ.contMDiffOn.smul_section hV, ?_⟩
      intro x hx
      change mvfderiv 𝓘(ℝ, E) f x (χ x • V x) = χ x
      rw [map_smul, hVunit x hx, smul_eq_mul, mul_one]
    · have hps : p ∉ tsupport χ := fun h => hp (hsupp h)
      refine
        ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hps, (fun _ => 0),
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E))).contMDiffOn, ?_⟩
      intro x hx
      change mvfderiv 𝓘(ℝ, E) f x 0 = χ x
      rw [map_zero, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨V, hV⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E)
      (TangentSpace 𝓘(ℝ, E) (M := M)) C hC hlocal
  exact ⟨V, V.contMDiff, hV⟩

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.partialChartField.
def Smale.FlowConstruction.partialChartField {E F M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace E M] (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M F ∞) (W : F → F) :
    (x : M) → TangentSpace 𝓘(ℝ, E) x :=
  VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, F) e (fun y => (NormedSpace.fromTangentSpace y).symm (W y))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.contMDiffOn_partialChartField.
theorem Smale.FlowConstruction.contMDiffOn_partialChartField {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [CompleteSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M F ∞) {W : F → F} (hW : ContDiff ℝ ∞ W) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun x => (⟨x, partialChartField e W x⟩ : TangentBundle 𝓘(ℝ, E) M)) e.source := by
  let e' := e.toOpenPartialHomeomorph
  have he : e'.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) :=
    ⟨e.contMDiffOn.mdifferentiableOn (by simp), e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hW' :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).tangent) ∞
      (fun y : F =>
        (⟨y, (NormedSpace.fromTangentSpace y).symm (W y)⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hW
  intro x hx
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e x).IsInvertible := ⟨he.mfderiv hx, rfl⟩
  exact
    ((hW' (e x)).mpullback_vectorField_preimage
        ((e.contMDiffOn x hx).contMDiffAt (e.open_source.mem_nhds hx)) hinv
        (by simp)).contMDiffWithinAt

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- Smale.FlowConstruction.mvfderiv_partialChartField.
theorem Smale.FlowConstruction.mvfderiv_partialChartField {E F M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace E M] {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M F ∞) (W : F → F) {x : M} (hx : x ∈ e.source) :
    mvfderiv 𝓘(ℝ, E) f x (partialChartField e W x) = fderiv ℝ (f ∘ e.symm) (e x) (W (e x)) := by
  let e' := e.toOpenPartialHomeomorph
  have he : e'.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) :=
    ⟨e.contMDiffOn.mdifferentiableOn (by simp), e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have h₁ := he.comp_symm_deriv (e'.map_source hx)
  rw [e'.left_inv hx] at h₁
  have hi := ContinuousLinearMap.inverse_eq h₁ (he.symm_comp_deriv hx)
  have hc :
    fderiv ℝ (f ∘ e'.symm) (e' x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) e'.symm (e' x)) := by
    ext v
    simpa only [mfderiv_eq_fderiv] using!
      (mfderiv_comp_apply_of_eq (e' x) (hf.mdifferentiableAt (by simp))
        (he.mdifferentiableAt_symm (e'.map_source hx)) (e'.left_inv hx) v)
  unfold partialChartField
  rw [VectorField.mpullback_apply]
  change
    mvfderiv 𝓘(ℝ, E) f x
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e' x).inverse
          ((NormedSpace.fromTangentSpace (e' x)).symm (W (e' x)))) =
      _
  rw [hi]
  exact (congrArg (fun A : F →L[ℝ] ℝ => A (W (e' x))) hc).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
