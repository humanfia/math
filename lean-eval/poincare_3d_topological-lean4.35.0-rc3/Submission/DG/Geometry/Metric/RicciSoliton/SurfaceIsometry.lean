-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceCompactness.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceClassification.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceIsometry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.BonnetMyers.Compactness
import Submission.DG.Geometry.Metric.RicciSoliton.GaussianRigidity
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceIdentities
import Submission.DG.Geometry.Metric.RicciSoliton.GaussianModelCover
import Submission.DG.Geometry.Metric.RicciSoliton.PositiveModelCover
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceMorse
import Submission.DG.Geometry.Metric.ProjectiveSpace
import Submission.DG.Geometry.Metric.PullbackScaling
import Submission.DG.Geometry.Metric.Sphere.Isometry.Representation
import Submission.DG.Geometry.Metric.PullbackCompleteness
import Submission.DG.Geometry.Curvature.ModelChange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceCompactness.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M]

theorem normalizedGradientRicciSoliton_compactSpace_of_finrank_eq_two_of_not_isGaussian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f 1) :
    CompactSpace M := by
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  obtain ⟨c, hc⟩ :=
    normalizedGradientRicciSoliton_exists_scalar_eq_const_mul_exp_of_finrank_eq_two
      (I := I) h hdim
  have hscalar : ∀ x : M, 0 < metricScalarAt (I := I) (M := M) g x :=
    normalizedGradientRicciSoliton_scalar_pos_of_not_isGaussian (I := I) h hnot
  have hpotential : ∀ x : M, 0 < f x :=
    normalizedGradientRicciSoliton_potential_pos_of_not_isGaussian (I := I) h hnot
  have hcpos : 0 < c := by
    let x : M := Classical.arbitrary M
    have hx := hscalar x
    rw [hc x] at hx
    rcases (mul_pos_iff.mp hx) with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge (Real.exp_pos (f x)).le hneg.2)
  have hRic : Riemannian.BonnetMyers.RicciBoundedBelow (I := I) g
      (((Module.finrank Real E : Real) - 1) * (c / 2)) := by
    intro x v
    rw [hdim]
    norm_num
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two
      (I := I) g hdim x v v, hc x]
    have hexp : 1 ≤ Real.exp (f x) := Real.one_le_exp (hpotential x).le
    have hcoef : c / 2 ≤ c * Real.exp (f x) / 2 := by
      nlinarith
    have hinner : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact (g.pos x v hv).le
    exact mul_le_mul_of_nonneg_right hcoef hinner
  exact Riemannian.BonnetMyers.bonnet_myers_compactSpace_of_complete_metric
    (I := I) g h.1 (by omega) (by positivity) hRic

theorem gradientRicciSoliton_compactSpace_of_finrank_eq_two_of_not_isGaussian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hdim : Module.finrank Real E = 2)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f sigma) :
    CompactSpace M := by
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  obtain ⟨C, hnormalized⟩ :=
    gradientRicciSoliton_exists_normalized (I := I) hcomplete hsol hsigma
  let gHat : SmoothRiemannianMetric I M := scaleMetric (I := I) sigma hsigma g
  let fHat : C^∞⟮I, M; Real⟯ := f + ContMDiffMap.const (C / sigma)
  have hnotHat : ¬ isGaussianGradientRicciSoliton (E := E) gHat fHat 1 := by
    intro hGaussian
    have hGaussianMetric : isGaussianGradientRicciSoliton (E := E) gHat f 1 :=
      (isGaussianGradientRicciSoliton_add_const (I := I) (g := gHat)
        (f := f) (σ := 1) (C / sigma)).mp hGaussian
    exact hnot
      ((isGaussianGradientRicciSoliton_scaleMetric (I := I) hsigma).mp
        hGaussianMetric)
  exact normalizedGradientRicciSoliton_compactSpace_of_finrank_eq_two_of_not_isGaussian
    (I := I) hnormalized hdim hnotHat

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceClassification.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M]

theorem exists_gaussian_or_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) :
    (∃ cover : E → M,
      solitonModelCovering (euclideanMetric (E := E))
        (gaussianPotential (E := E)) g f cover) ∨
      ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M,
        solitonModelCovering roundTwoSphereShrinkerMetric
            roundTwoSphereShrinkerPotential g f cover ∧
          IsQuotientCoveringMap cover (coveringDeckGroup cover) ∧
          ((∃ e : Metric.sphere
              (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₜ M,
              ∀ x, e x = cover x) ∨
            (∃ e : RealProjectivePlane ≃ₜ M,
              ∀ x, e (realProjectivePlaneQuotientMap x) = cover x)) := by
  by_cases hGaussian : isGaussianGradientRicciSoliton (E := E) g f 1
  · left
    exact exists_solitonModelCovering_of_isGaussianGradientRicciSoliton h hGaussian
  · right
    let _ : CompactSpace M :=
      normalizedGradientRicciSoliton_compactSpace_of_finrank_eq_two_of_not_isGaussian
        (I := I) h hdim hGaussian
    have hscalar :=
      normalizedGradientRicciSoliton_scalar_eq_one_of_compact_of_finrank_eq_two
        (I := I) (E := E) h hdim
    exact
      exists_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_compact_of_finrank_eq_two_of_scalar_eq_one
        (I := I) h hdim hscalar

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceClassification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceIsometry.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local instance : IsManifold (𝓡 2) ∞
    (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) := inferInstance

local instance : IsManifold (𝓡 2) ∞ RealProjectivePlane := inferInstance

private theorem roundTwoSphereShrinkerMetric_eq_scaleMetric :
    roundTwoSphereShrinkerMetric =
      scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
  norm_num

section Exclusivity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real F H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem euclidean_round_projective_isometries_pairwise_exclusive
    (g : SmoothRiemannianMetric I M) {sigma : Real} (hsigma : 0 < sigma) :
    List.Pairwise (fun P Q : Prop => ¬ (P ∧ Q))
      [∃ e : M ≃ₘ⟮I, 𝓡 2⟯ EuclideanSpace Real (Fin 2),
        Diffeomorph.pullbackMetricCross euclideanMetric e = g,
      ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g,
      ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ RealProjectivePlane,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g] := by
  apply List.Pairwise.cons
  · intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · rintro ⟨⟨e, _⟩, ⟨d, _⟩⟩
      let : CompactSpace M := d.symm.toHomeomorph.compactSpace
      exact (not_compactSpace_iff.mpr
        (inferInstance : NoncompactSpace (EuclideanSpace Real (Fin 2))))
        e.toHomeomorph.compactSpace
    · obtain rfl := List.mem_singleton.mp hP
      rintro ⟨⟨e, _⟩, ⟨d, _⟩⟩
      let : CompactSpace M := d.symm.toHomeomorph.compactSpace
      exact (not_compactSpace_iff.mpr
        (inferInstance : NoncompactSpace (EuclideanSpace Real (Fin 2))))
        e.toHomeomorph.compactSpace
  apply List.Pairwise.cons
  · intro P hP
    obtain rfl := List.mem_singleton.mp hP
    rintro ⟨⟨e, he⟩, ⟨d, hd⟩⟩
    let c := 2 / sigma
    have hc : 0 < c := div_pos (by norm_num) hsigma
    let Phi : RealProjectivePlane ≃ₘ⟮𝓡 2, 𝓡 2⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 := d.symm.trans e
    have hscale : Diffeomorph.pullbackMetricCross
        (scaleMetric c hc (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) Phi =
      scaleMetric c hc (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) := by
      rw [show Phi = d.symm.trans e from rfl, ← Diffeomorph.pullbackMetricCross_trans, he]
      exact Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hd
    rw [Diffeomorph.pullbackMetricCross_scaleMetric] at hscale
    apply not_exists_diffeomorph_pullbackMetric_roundProjectiveMetric
      (E := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)
    refine ⟨Phi, ?_⟩
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hm := congrArg (fun k : SmoothRiemannianMetric (𝓡 2) RealProjectivePlane =>
      k.inner x v w) hscale
    simp only [scaleMetric_inner] at hm
    exact mul_left_cancel₀ hc.ne' hm
  apply List.Pairwise.cons
  · intro P hP
    exact False.elim (List.not_mem_nil hP)
  exact List.Pairwise.nil

end Exclusivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

omit [ConnectedSpace M] in
private theorem pullbackMetric_roundProjective_of_solitonModelCovering
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M}
    (hcover : solitonModelCovering roundTwoSphereShrinkerMetric
      roundTwoSphereShrinkerPotential g f cover)
    (Phi : RealProjectivePlane ≃ₘ⟮𝓡 2, I⟯ M)
    (hPhi : ∀ x, Phi (realProjectivePlaneQuotientMap x) = cover x) :
    Diffeomorph.pullbackMetricCross g Phi =
      scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) := by
  let q := realProjectivePlaneQuotientMap
  have hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q :=
    realProjectiveSpaceQuotientMap_isLocalDiffeomorph
  have hqsurj : Function.Surjective q := realProjectivePlaneQuotientMap_surjective
  apply localPullMetric_injective_of_surjective q hq hqsurj
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hpi := solitonModelCovering_metric hcover x v w
  have hcovereq : cover = (Phi : RealProjectivePlane → M) ∘ q := (funext hPhi).symm
  rw [hcovereq] at hpi
  have hchain : mfderiv (𝓡 2) I ((Phi : RealProjectivePlane → M) ∘ q) x =
      (mfderiv (𝓡 2) I Phi (q x)).comp (mfderiv (𝓡 2) (𝓡 2) q x) :=
    mfderiv_comp x (Phi.contMDiff.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp))
  rw [hchain, roundTwoSphereShrinkerMetric_eq_scaleMetric, scaleMetric_inner] at hpi
  simp only [ContinuousLinearMap.comp_apply] at hpi
  have hproj := congrArg
    (fun k : SmoothRiemannianMetric (𝓡 2)
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) => k.inner x v w)
    (localPullMetric_roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))
  rw [localPullMetric_inner] at hproj
  rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner,
    localPullMetric_inner, scaleMetric_inner]
  exact hpi.symm.trans (congrArg (fun r : Real => 2 * r) hproj.symm)

private theorem normalizedGradientRicciSoliton_model_isometries_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) :
    (∃ e : E ≃ₘ⟮𝓘(Real, E), I⟯ M,
      Diffeomorph.pullbackMetricCross g e = euclideanMetric ∧
        ∀ x, f (e x) = gaussianPotential x) ∨
      (∃ e : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₘ⟮𝓡 2, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          scaleMetric 2 (by norm_num)
            (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) ∧
          ∀ x, f (e x) = 1) ∨
      (∃ e : RealProjectivePlane ≃ₘ⟮𝓡 2, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) ∧
          ∀ x, f (e x) = 1) := by
  obtain hGaussian | ⟨cover, hcover, _, hmodels⟩ :=
    exists_gaussian_or_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_finrank_eq_two
      h hdim
  · obtain ⟨cover, hcover⟩ := hGaussian
    refine Or.inl ⟨gaussianSolitonModelCoveringDiffeomorph hcover,
      gaussianSolitonModelCoveringDiffeomorph_pullbackMetric hcover, ?_⟩
    intro x
    exact (solitonModelCovering_potential hcover x).symm
  rcases hmodels with ⟨e, he⟩ | ⟨e, he⟩
  · have hinj : Function.Injective cover := by
      intro x y hxy
      apply e.injective
      simpa only [he] using hxy
    let Phi : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₘ⟮𝓡 2, I⟯ M :=
      (solitonModelCovering_isLocalDiffeomorph hcover).diffeomorphOfBijective
        ⟨hinj, solitonModelCovering_surjective hcover⟩
    refine Or.inr (Or.inl ⟨Phi, ?_, ?_⟩)
    · rw [← roundTwoSphereShrinkerMetric_eq_scaleMetric]
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [Diffeomorph.pullbackMetricCross_inner]
      exact (solitonModelCovering_metric hcover x v w).symm
    · intro x
      exact (solitonModelCovering_potential hcover x).symm
  · let q := realProjectivePlaneQuotientMap
    have hq : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q :=
      realProjectiveSpaceQuotientMap_isLocalDiffeomorph
    have hqsurj : Function.Surjective q := realProjectivePlaneQuotientMap_surjective
    have hcomp : (e : RealProjectivePlane → M) ∘ q = cover := funext he
    have heSmooth : ContMDiff (𝓡 2) I ∞ (e : RealProjectivePlane → M) :=
      hq.contMDiff_of_comp_of_surjective hqsurj
        (by rw [hcomp]; exact solitonModelCovering_contMDiff hcover)
    have hcompInv : (e.symm : M → RealProjectivePlane) ∘ cover = q := by
      funext x
      simp only [Function.comp_apply, ← he x, e.symm_apply_apply, q]
    have heInvSmooth : ContMDiff I (𝓡 2) ∞ (e.symm : M → RealProjectivePlane) :=
      (solitonModelCovering_isLocalDiffeomorph hcover).contMDiff_of_comp_of_surjective
        (solitonModelCovering_surjective hcover) (by rw [hcompInv]; exact hq.contMDiff)
    let Phi : RealProjectivePlane ≃ₘ⟮𝓡 2, I⟯ M :=
      { toEquiv := e.toEquiv
        contMDiff_toFun := heSmooth
        contMDiff_invFun := heInvSmooth }
    refine Or.inr (Or.inr ⟨Phi, ?_, ?_⟩)
    · exact pullbackMetric_roundProjective_of_solitonModelCovering hcover Phi he
    · intro y
      obtain ⟨x, rfl⟩ := hqsurj y
      have hp := solitonModelCovering_potential hcover x
      change 1 = f (cover x) at hp
      exact (hp.trans (congrArg f (he x).symm)).symm

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem exists_gaussian_isometry_of_scaled_pullbackMetric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {sigma a : Real} (hsigma : 0 < sigma) (hdim : Module.finrank Real E = 2)
    (e : E ≃ₘ⟮𝓘(Real, E), I⟯ M)
    (hmetric : Diffeomorph.pullbackMetricCross (scaleMetric sigma hsigma g) e =
      euclideanMetric)
    (hpotential : ∀ x, f (e x) + a = gaussianPotential x) :
    ∃ Phi : M ≃ₘ⟮I, 𝓡 2⟯ EuclideanSpace Real (Fin 2),
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = g ∧
        ∀ x, f x + a = sigma * ‖Phi x‖ ^ 2 / 4 := by
  let L : E ≃ₗᵢ[Real] EuclideanSpace Real (Fin 2) :=
    ((stdOrthonormalBasis Real E).reindex (finCongr hdim)).repr
  let r := Real.sqrt sigma
  have hr : 0 < r := Real.sqrt_pos.2 hsigma
  have hrSq : r ^ 2 = sigma := Real.sq_sqrt hsigma.le
  let T : EuclideanSpace Real (Fin 2) ≃L[Real] E :=
    L.symm.toContinuousLinearEquiv.trans
      ((LinearEquiv.smulOfNeZero Real E r hr.ne').toContinuousLinearEquiv)
  have hT (x : EuclideanSpace Real (Fin 2)) : T x = r • L.symm x := rfl
  have hTinner (v w : EuclideanSpace Real (Fin 2)) :
      inner Real (T v) (T w) = sigma * inner Real v w := by
    rw [hT, hT, real_inner_smul_left, real_inner_smul_right, L.symm.inner_map_map]
    rw [← mul_assoc, ← sq, hrSq]
  have hTnorm (x : EuclideanSpace Real (Fin 2)) : ‖T x‖ ^ 2 = sigma * ‖x‖ ^ 2 := by
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos hr, L.symm.norm_map, mul_pow, hrSq]
  have hderiv (x : EuclideanSpace Real (Fin 2)) :
      mfderiv (𝓡 2) 𝓘(Real, E) T.toDiffeomorph x = T.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    change fderiv Real (T.toContinuousLinearMap : EuclideanSpace Real (Fin 2) → E) x = _
    exact T.toContinuousLinearMap.fderiv
  let Psi : EuclideanSpace Real (Fin 2) ≃ₘ⟮𝓡 2, I⟯ M := T.toDiffeomorph.trans e
  have hPsi : Diffeomorph.pullbackMetricCross g Psi = euclideanMetric := by
    rw [show Psi = T.toDiffeomorph.trans e from rfl,
      ← Diffeomorph.pullbackMetricCross_trans]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, hderiv, euclideanMetric_inner,
      Diffeomorph.pullbackMetricCross_inner]
    rw [Diffeomorph.pullbackMetricCross_scaleMetric] at hmetric
    have hm := congrArg (fun k : SmoothRiemannianMetric 𝓘(Real, E) E =>
      k.inner (T x) (T v) (T w)) hmetric
    change sigma * (Diffeomorph.pullbackMetricCross g e).inner
      (T x) (T v) (T w) = inner Real (T v) (T w) at hm
    have hpt := Diffeomorph.pullbackMetricCross_inner g e (T x) (T v) (T w)
    exact mul_left_cancel₀ hsigma.ne'
      ((congrArg (fun z : Real => sigma * z) hpt).symm.trans
        (hm.trans (hTinner v w)))
  refine ⟨Psi.symm, Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hPsi, ?_⟩
  intro x
  have hp := hpotential (T (Psi.symm x))
  have hx : e (T (Psi.symm x)) = x := Psi.apply_symm_apply x
  rw [hx, gaussianPotential_apply, hTnorm] at hp
  exact hp

theorem gradientRicciSoliton_classification_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma) (hdim : Module.finrank Real E = 2) :
    (∃ e : M ≃ₘ⟮I, 𝓡 2⟯ EuclideanSpace Real (Fin 2), ∃ b : Real,
      Diffeomorph.pullbackMetricCross euclideanMetric e = g ∧
        ∀ x, f x + b = sigma * ‖e x‖ ^ 2 / 4) ∨
      (∃ e : M ≃ₘ⟮I, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
        ∃ b : Real,
          Diffeomorph.pullbackMetricCross
            (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
              (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g ∧
            ∀ x, f x = b) ∨
      (∃ e : M ≃ₘ⟮I, 𝓡 2⟯ RealProjectivePlane, ∃ b : Real,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g ∧
          ∀ x, f x = b) := by
  obtain ⟨C, hnormalized⟩ := gradientRicciSoliton_exists_normalized hcomplete hsol hsigma
  rcases normalizedGradientRicciSoliton_model_isometries_of_finrank_eq_two hnormalized hdim
    with ⟨e, hmetric, hpotential⟩ | ⟨e, hmetric, hpotential⟩ | ⟨e, hmetric, hpotential⟩
  · obtain ⟨Phi, hPhi, hp⟩ :=
      exists_gaussian_isometry_of_scaled_pullbackMetric hsigma hdim e hmetric hpotential
    exact Or.inl ⟨Phi, C / sigma, hPhi, hp⟩
  · refine Or.inr (Or.inl ⟨e.symm, 1 - C / sigma, ?_, ?_⟩)
    · apply Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      have hm := congrArg (fun k : SmoothRiemannianMetric (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) => k.inner x v w) hmetric
      simp only [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner] at hm ⊢
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hsigma.ne').mpr
      simpa only [mul_comm] using hm
    · intro x
      have hp := hpotential (e.symm x)
      change f (e (e.symm x)) + C / sigma = 1 at hp
      rw [e.apply_symm_apply] at hp
      linarith
  · refine Or.inr (Or.inr ⟨e.symm, 1 - C / sigma, ?_, ?_⟩)
    · apply Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      have hm := congrArg (fun k : SmoothRiemannianMetric (𝓡 2) RealProjectivePlane =>
        k.inner x v w) hmetric
      simp only [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner] at hm ⊢
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hsigma.ne').mpr
      simpa only [mul_comm] using hm
    · intro x
      have hp := hpotential (e.symm x)
      change f (e (e.symm x)) + C / sigma = 1 at hp
      rw [e.apply_symm_apply] at hp
      linarith

theorem gradientRicciSoliton_classification_exclusive_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma) (hdim : Module.finrank Real E = 2) :
    let gaussian := ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ EuclideanSpace Real (Fin 2), ∃ b : Real,
      Diffeomorph.pullbackMetricCross euclideanMetric e = g ∧
        ∀ x, f x + b = sigma * ‖e x‖ ^ 2 / 4
    let sphere := ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
      ∃ b : Real,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g ∧
          ∀ x, f x = b
    let projective := ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ RealProjectivePlane, ∃ b : Real,
      Diffeomorph.pullbackMetricCross
        (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
          (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g ∧
        ∀ x, f x = b
    (gaussian ∧ ¬ sphere ∧ ¬ projective) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ projective) ∨
      (projective ∧ ¬ gaussian ∧ ¬ sphere) := by
  intro gaussian sphere projective
  have hsep := euclidean_round_projective_isometries_pairwise_exclusive g hsigma
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, and_true] at hsep
  have hgs : ¬ (gaussian ∧ sphere) := by
    rintro ⟨⟨e, _, he, _⟩, ⟨d, _, hd, _⟩⟩
    exact hsep.1.1 ⟨⟨e, he⟩, ⟨d, hd⟩⟩
  have hgp : ¬ (gaussian ∧ projective) := by
    rintro ⟨⟨e, _, he, _⟩, ⟨d, _, hd, _⟩⟩
    exact hsep.1.2 ⟨⟨e, he⟩, ⟨d, hd⟩⟩
  have hsp : ¬ (sphere ∧ projective) := by
    rintro ⟨⟨e, _, he, _⟩, ⟨d, _, hd, _⟩⟩
    exact hsep.2 ⟨⟨e, he⟩, ⟨d, hd⟩⟩
  rcases gradientRicciSoliton_classification_of_finrank_eq_two hcomplete hsol hsigma hdim
    with h | h | h
  · exact Or.inl ⟨h, fun hs => hgs ⟨h, hs⟩, fun hp => hgp ⟨h, hp⟩⟩
  · exact Or.inr (Or.inl ⟨h, fun hg => hgs ⟨hg, h⟩, fun hp => hsp ⟨h, hp⟩⟩)
  · exact Or.inr (Or.inr ⟨h, fun hg => hgp ⟨hg, h⟩, fun hs => hsp ⟨hs, h⟩⟩)

theorem gradientRicciSoliton_exists_gaussian_isometry_of_finrank_eq_two_of_noncompact
    [NoncompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma) (hdim : Module.finrank Real E = 2) :
    ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ EuclideanSpace Real (Fin 2), ∃ b : Real,
      Diffeomorph.pullbackMetricCross euclideanMetric e = g ∧
        ∀ x, f x + b = sigma * ‖e x‖ ^ 2 / 4 := by
  rcases gradientRicciSoliton_classification_of_finrank_eq_two hcomplete hsol hsigma hdim
    with h | ⟨e, _, _, _⟩ | ⟨e, _, _, _⟩
  · exact h
  · exact False.elim ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M))
      e.symm.toHomeomorph.compactSpace)
  · exact False.elim ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M))
      e.symm.toHomeomorph.compactSpace)

omit [ConnectedSpace M] in
private theorem round_sphere_isometry_of_innerProductSpace
    [SimplyConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma) (hdim : Module.finrank Real E = 2)
    (hnonflat : ∃ x : M, Curvature.metricRm04At (I := I) g x ≠ 0) :
    ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1,
      ∃ b : Real,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))) e = g ∧
          ∀ x, f x = b := by
  let : CompleteSpace E := FiniteDimensional.complete Real E
  rcases gradientRicciSoliton_classification_of_finrank_eq_two hcomplete hsol hsigma hdim
    with ⟨e, _, hmetric, _⟩ | h | ⟨e, _, _, _⟩
  · obtain ⟨x, hx⟩ := hnonflat
    exfalso
    apply hx
    have hscalar : Curvature.metricScalarAt (I := I) g x = 0 := by
      apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
      intro v w
      rw [← hmetric, Curvature.ricciTensor_pullbackCross, euclideanMetric_ricciTensor]
    apply ContinuousMultilinearMap.ext
    intro v
    change Curvature.metricRm04At (I := I) g x v = 0
    have hvec : Curvature.vec4 (v 0) (v 1) (v 2) (v 3) = v := by
      funext i
      fin_cases i <;> rfl
    have hv := Curvature.metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two
      g hdim x (v 0) (v 1) (v 2) (v 3)
    simpa only [Curvature.metricRm04StandardAt, Curvature.tensor04StandardAt, hvec, hscalar,
      zero_div, zero_mul] using hv
  · exact h
  · exact False.elim (not_simplyConnectedSpace_realProjectivePlane
      e.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace)

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

open Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [SimplyConnectedSpace M]

theorem gradientRicciSoliton_exists_round_sphere_isometry_of_finrank_eq_two_of_simply_connected_of_nonflat
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {sigma : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma) (hdim : Module.finrank ℝ E = 2)
    (hnonflat : ∃ x : M, metricRm04At (I := I) g x ≠ 0) :
    ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ b : ℝ,
        Diffeomorph.pullbackMetricCross
          (scaleMetric (2 / sigma) (div_pos (by norm_num) hsigma)
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) e = g ∧
          ∀ x, f x = b := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (toEuclidean (E := E)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv L
  let Phi : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
  let k : SmoothRiemannianMetric J M := g.transContinuousLinearEquiv L
  let u : C^∞⟮J, M; ℝ⟯ := f.comp Phi.symm.toContMDiffMap
  have hk : RiemannianMetricComplete (I := J) k :=
    RiemannianMetricComplete.pullbackCross g Phi.symm hcomplete
  have hu : gradientRicciSoliton (I := J) k u sigma :=
    gradientRicciSoliton_pullbackCross hsol Phi.symm
  have hknonflat : ∃ x : M, metricRm04At (I := J) k x ≠ 0 := by
    obtain ⟨x, hx⟩ := hnonflat
    refine ⟨x, ?_⟩
    intro hzero
    apply hx
    have hscalar : metricScalarAt (I := I) g x = 0 := by
      have hz := metricScalarAt_eq_zero_of_metricRm04At_eq_zero k x hzero
      exact (metricScalarAt_transContinuousLinearEquiv g L x).symm.trans hz
    apply ContinuousMultilinearMap.ext
    intro v
    change metricRm04At (I := I) g x v = 0
    have hvec : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
      funext i
      fin_cases i <;> rfl
    have hv := metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two
      g hdim x (v 0) (v 1) (v 2) (v 3)
    simpa only [metricRm04StandardAt, tensor04StandardAt, hvec, hscalar, zero_div, zero_mul] using hv
  obtain ⟨Psi, b, hmetric, hpotential⟩ :=
    round_sphere_isometry_of_innerProductSpace
      hk hu hsigma (by simp) hknonflat
  refine ⟨Phi.trans Psi, b, ?_, ?_⟩
  · rw [← Diffeomorph.pullbackMetricCross_trans, hmetric]
    exact SmoothRiemannianMetric.pullback_transContinuousLinearEquiv g L
  · intro x
    exact hpotential x

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceIsometry.lean ======
