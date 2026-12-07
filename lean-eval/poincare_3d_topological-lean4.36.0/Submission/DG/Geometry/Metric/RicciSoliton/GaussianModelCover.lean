-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverGaussian.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/GaussianModelCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCover
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Metric.PullbackCompleteness
import Submission.DG.Geometry.Metric.RicciSoliton.GaussianRigidity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverGaussian.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
  [FiniteDimensional Real V]

theorem solitonModelCovering_gaussian_deckGroup_eq_bot
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    coveringDeckGroup cover = ⊥ := by
  apply le_antisymm
  · intro gamma hgamma
    simp only [Subgroup.mem_bot]
    let deck : coveringDeckGroup cover := ⟨gamma, hgamma⟩
    have hpotential := solitonModelCovering_deckGroup_potential hπ deck 0
    change gaussianPotential (gamma 0) = gaussianPotential 0 at hpotential
    simp only [gaussianPotential_apply, norm_zero] at hpotential
    have hfix : gamma 0 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖gamma 0‖]
    have hdeck : deck = 1 := coveringDeckGroup_eq_one_of_apply_eq
      (solitonModelCovering_isCoveringMap hπ) deck 0 hfix
    exact congrArg Subtype.val hdeck
  · exact bot_le

theorem solitonModelCovering_gaussian_injective
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    Function.Injective cover := by
  intro x y hxy
  obtain ⟨gamma, hgamma⟩ :=
    (coveringDeckGroup_apply_eq_iff
      (solitonModelCovering_isCoveringMap hπ)).mp hxy
  have hmem : gamma.1 ∈ (⊥ : Subgroup (Equiv.Perm V)) := by
    rw [← solitonModelCovering_gaussian_deckGroup_eq_bot hπ]
    exact gamma.property
  have hone : gamma = 1 := by
    apply Subtype.ext
    simpa using hmem
  rw [hone] at hgamma
  simpa using hgamma.symm

noncomputable def gaussianSolitonModelCoveringDiffeomorph
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    V ≃ₘ⟮𝓘(Real, V), I⟯ M :=
  (solitonModelCovering_isLocalDiffeomorph hπ).diffeomorphOfBijective
    ⟨solitonModelCovering_gaussian_injective hπ,
      solitonModelCovering_surjective hπ⟩

@[simp] theorem gaussianSolitonModelCoveringDiffeomorph_apply
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) (x : V) :
    gaussianSolitonModelCoveringDiffeomorph hπ x = cover x :=
  rfl

theorem gaussianSolitonModelCoveringDiffeomorph_pullbackMetric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    Diffeomorph.pullbackMetricCross g
        (gaussianSolitonModelCoveringDiffeomorph hπ) =
      euclideanMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner]
  exact (solitonModelCovering_metric hπ x v w).symm

theorem gaussianSolitonModelCoveringDiffeomorph_symm_pullbackMetric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    Diffeomorph.pullbackMetricCross (euclideanMetric (E := V))
      (gaussianSolitonModelCoveringDiffeomorph hπ).symm = g :=
  Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
    (gaussianSolitonModelCoveringDiffeomorph_pullbackMetric hπ)

theorem gaussianSolitonModelCoveringDiffeomorph_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    gaussianPotential (E := V) =
      f.comp (gaussianSolitonModelCoveringDiffeomorph hπ).toContMDiffMap := by
  apply ContMDiffMap.ext
  intro x
  exact solitonModelCovering_potential hπ x

theorem gaussianSolitonModelCoveringDiffeomorph_symm_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : V → M}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    f = gaussianPotential.comp
      (gaussianSolitonModelCoveringDiffeomorph hπ).symm.toContMDiffMap := by
  apply ContMDiffMap.ext
  intro y
  have hpotential := solitonModelCovering_potential hπ
    ((gaussianSolitonModelCoveringDiffeomorph hπ).symm y)
  change gaussianPotential ((gaussianSolitonModelCoveringDiffeomorph hπ).symm y) =
    f ((gaussianSolitonModelCoveringDiffeomorph hπ)
      ((gaussianSolitonModelCoveringDiffeomorph hπ).symm y)) at hpotential
  rw [(gaussianSolitonModelCoveringDiffeomorph hπ).apply_symm_apply] at hpotential
  exact hpotential.symm

theorem solitonModelCovering_gaussian_of_isometry
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (e : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V)
    (hg : Diffeomorph.pullbackMetricCross (euclideanMetric (E := V)) e = g)
    (hf : f = gaussianPotential.comp e.toContMDiffMap) :
    solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f e.symm := by
  have hcomplete : RiemannianMetricComplete (I := I)
      (localPullMetric (euclideanMetric (E := V)) e e.isLocalDiffeomorph) := by
    rw [← Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    exact RiemannianMetricComplete.pullbackCross _ e normalizedGradientRicciSoliton_gaussian.1
  have hsol := normalizedGradientRicciSoliton_localPullMetric
    (normalizedGradientRicciSoliton_gaussian (E := V)) e.isLocalDiffeomorph hcomplete
  rw [← Diffeomorph.pullbackMetricCross_eq_localPullMetric, hg] at hsol
  change normalizedGradientRicciSoliton g (gaussianPotential.comp e.toContMDiffMap) at hsol
  rw [← hf] at hsol
  refine ⟨normalizedGradientRicciSoliton_gaussian, hsol, e.symm.isLocalDiffeomorph,
    e.symm.surjective, ?_, ?_, ?_⟩
  · exact (solitonModelCovering_isCoveringMap (solitonModelCovering_refl hsol)).comp_homeomorph
      e.symm.toHomeomorph
  · intro x v w
    have h := congrArg (fun k : SmoothRiemannianMetric 𝓘(ℝ, V) V => k.inner x v w)
      (Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hg)
    rw [Diffeomorph.pullbackMetricCross_inner] at h
    exact h.symm
  · intro x
    rw [hf]
    change gaussianPotential x = gaussianPotential (e (e.symm x))
    rw [e.apply_symm_apply]

theorem exists_solitonModelCovering_gaussian_iff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} :
    (∃ cover : V → M, solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) ↔
    ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V,
      Diffeomorph.pullbackMetricCross (euclideanMetric (E := V)) e = g ∧
      f = gaussianPotential.comp e.toContMDiffMap := by
  constructor
  · rintro ⟨cover, hcover⟩
    exact ⟨(gaussianSolitonModelCoveringDiffeomorph hcover).symm,
      gaussianSolitonModelCoveringDiffeomorph_symm_pullbackMetric hcover,
      gaussianSolitonModelCoveringDiffeomorph_symm_potential hcover⟩
  · rintro ⟨e, hg, hf⟩
    exact ⟨e.symm, solitonModelCovering_gaussian_of_isometry e hg hf⟩

variable {L : Type*} [TopologicalSpace L]
variable {K : ModelWithCorners Real V L} [K.Boundaryless]
variable {P : Type*} [TopologicalSpace P] [ChartedSpace L P]
  [IsManifold K ∞ P] [SigmaCompactSpace P] [T2Space P]

theorem isGaussianGradientRicciSoliton_of_solitonModelCovering
    {g : SmoothRiemannianMetric K P} {f : C^∞⟮K, P; Real⟯}
    {cover : V → P}
    (hπ : solitonModelCovering (euclideanMetric (E := V))
      (gaussianPotential (E := V)) g f cover) :
    isGaussianGradientRicciSoliton (E := V) g f 1 := by
  let Phi : V ≃ₘ⟮𝓘(Real, V), K⟯ P :=
    gaussianSolitonModelCoveringDiffeomorph hπ
  refine ⟨zero_lt_one, Phi.symm, 0, ?_, ?_⟩
  · calc
      Diffeomorph.pullbackMetricCross euclideanMetric Phi.symm = g :=
        gaussianSolitonModelCoveringDiffeomorph_symm_pullbackMetric hπ
      _ = scaleMetric (I := K) 1 zero_lt_one g := by
        apply SmoothRiemannianMetric.ext_inner
        intro y v w
        simp only [scaleMetric_inner, one_mul]
  · apply ContMDiffMap.ext
    intro y
    have hpotential := congrArg (fun q : C^∞⟮K, P; Real⟯ => q y)
      (gaussianSolitonModelCoveringDiffeomorph_symm_potential hπ)
    change f y + 0 = gaussianPotential (Phi.symm y)
    simpa using hpotential

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverGaussian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/GaussianModelCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private noncomputable def identityTrivialization (X : Type*) [TopologicalSpace X] :
    Trivialization Unit (id : X → X) :=
  { toOpenPartialHomeomorph := (Homeomorph.prodUnique X Unit).symm.toOpenPartialHomeomorph
    baseSet := Set.univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun := by intro p hp; rfl }

private theorem identity_isCoveringMap (X : Type*) [TopologicalSpace X] :
    IsCoveringMap (id : X → X) := by
  refine IsCoveringMap.mk (f := (id : X → X)) (fun _ : X => Unit)
    (fun _ => identityTrivialization X) ?_
  intro x
  exact Set.mem_univ x

omit [FiniteDimensional Real E] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem diffeomorph_isCoveringMap
  (Φ : E ≃ₘ⟮modelWithCornersSelf Real E, I⟯ M) :
    IsCoveringMap (Φ : E → M) := by
  have hcomp := (identity_isCoveringMap E).homeomorph_comp Φ.toHomeomorph
  change IsCoveringMap (Φ : E → M) at hcomp
  exact hcomp

theorem exists_solitonModelCovering_of_isGaussianGradientRicciSoliton
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hGaussian : isGaussianGradientRicciSoliton (I := I) (E := E) g f 1) :
    ∃ cover : E → M,
      solitonModelCovering (euclideanMetric (E := E))
        (gaussianPotential (E := E)) g f cover := by
  rcases hGaussian with ⟨_hσ, Ψ, b, hmetric, hpotential⟩
  let fShift : C^∞⟮I, M; Real⟯ :=
    f + ContMDiffMap.const (I := I)
      (I' := modelWithCornersSelf Real Real) (M := M) (n := ∞) b
  have hmetric' : Diffeomorph.pullbackMetricCross euclideanMetric Ψ = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hxy := Diffeomorph.pullbackMetricCross_inner euclideanMetric Ψ x v w
    rw [hmetric] at hxy
    rw [Diffeomorph.pullbackMetricCross_inner]
    simpa only [scaleMetric_inner, one_mul] using hxy.symm
  have hpull : localPullMetric g Ψ.symm Ψ.symm.isLocalDiffeomorph =
      euclideanMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    have hxy := Diffeomorph.pullbackMetricCross_inner g Ψ.symm x v w
    rw [Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric'] at hxy
    exact hxy.symm
  have hshift : normalizedGradientRicciSoliton (I := I) g fShift := by
    apply normalizedGradientRicciSoliton_of_surjective_localPullMetric
      (I := modelWithCornersSelf Real E) (J := I)
      (h := euclideanMetric (E := E))
      (Fpot := gaussianPotential (E := E))
      (g := g) (f := fShift) (Phi := Ψ.symm)
      normalizedGradientRicciSoliton_gaussian h.1
      Ψ.symm.isLocalDiffeomorph Ψ.symm.surjective
    · exact hpull
    · intro x
      have hx := congrArg (fun q : C^∞⟮I, M; Real⟯ => q (Ψ.symm x)) hpotential
      change f (Ψ.symm x) + b = gaussianPotential (Ψ (Ψ.symm x)) at hx
      rw [Ψ.apply_symm_apply] at hx
      exact hx.symm
  let nonemptyM : Nonempty M := ⟨Ψ.symm 0⟩
  have hb : b = 0 :=
    @normalizedGradientRicciSoliton_add_const_unique E _ _ _ H _ I _ M _ _ _ _ _
      nonemptyM g f b h hshift
  let cover : E → M := Ψ.symm
  refine ⟨cover, ?_⟩
  refine ⟨normalizedGradientRicciSoliton_gaussian, h,
    Ψ.symm.isLocalDiffeomorph, Ψ.symm.surjective,
    diffeomorph_isCoveringMap Ψ.symm, ?_, ?_⟩
  · intro x v w
    have hxy := Diffeomorph.pullbackMetricCross_inner g Ψ.symm x v w
    rw [Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric'] at hxy
    simpa only [cover] using hxy
  · intro x
    have hx := congrArg (fun q : C^∞⟮I, M; Real⟯ => q (Ψ.symm x)) hpotential
    change f (Ψ.symm x) + b = gaussianPotential (Ψ (Ψ.symm x)) at hx
    rw [Ψ.apply_symm_apply, hb, add_zero] at hx
    exact hx.symm

theorem exists_solitonModelCovering_of_normalizedGradientRicciSoliton_of_scalar_eq_zero
    [NeZero (Module.finrank Real E)]
    [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x : M} (hx : metricScalarAt (I := I) g x = 0) :
    ∃ cover : E → M,
      solitonModelCovering (euclideanMetric (E := E))
        (gaussianPotential (E := E)) g f cover := by
  apply exists_solitonModelCovering_of_isGaussianGradientRicciSoliton
    (I := I) h
  exact normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero
    (I := I) h hx

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/GaussianModelCover.lean ======
