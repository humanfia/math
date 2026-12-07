-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Interpolation/ConvexAnnulus.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/LocalLowerSemicontinuity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLocalization.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartComparison.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartMinimality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Interpolation.AnnulusComparison
import Submission.DG.Analysis.Sobolev.Interpolation.AnnulusEnergy
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Affine
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Analysis.Integration.Measure.Affine
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Coordinates
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Scaling
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Geometry.Metric.ConvexSourceLipschitz
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.IntrinsicReplacement
import Submission.DG.Analysis.Integration.PlaneScaling
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.CircleCompactness
import Submission.DG.Analysis.Sobolev.Euclidean.TargetApproximation.Convex
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Topology.Connected.FiniteEDistance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/ConvexAnnulus.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F]

section Normed

variable [NormedSpace ℝ F]

theorem attachThinAnnulus_mapsTo_closedBall_of_convex
    {K : Set F} (hK : Convex ℝ K) {u v : ℂ → F} {R h : ℝ}
    (hh : 0 < h) (hhR : h < R)
    (hu : MapsTo u (sphere (0 : ℂ) R) K)
    (hv : MapsTo v (closedBall (0 : ℂ) R) K) :
    MapsTo (attachThinAnnulus u v id R h) (closedBall (0 : ℂ) R) K := by
  intro z hz
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  by_cases hi : ‖z‖ ≤ R - h
  · rw [attachThinAnnulus_inner u v id R h hi]
    apply hv
    have ha := sub_pos.mpr hhR
    have hR := hh.trans hhR
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR ha)]
    exact (mul_le_mul_of_nonneg_left hi (div_nonneg hR.le ha.le)).trans_eq
      (div_mul_cancel₀ R ha.ne')
  · have hshell : R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R := ⟨(lt_of_not_ge hi).le, hzR⟩
    rw [attachThinAnnulus_shell u v id hh hhR (fun _ _ => rfl) (fun _ _ => rfl) hshell]
    have hp : thinAnnulusProjection R z ∈ sphere (0 : ℂ) R := by
      simpa only [mem_sphere, dist_zero_right] using
        thinAnnulusProjection_norm (hh.trans hhR).le z
    have hθ := thinAnnulusParameter_mem_Icc hh hshell
    exact hK (hv (sphere_subset_closedBall hp)) (hu hp)
      (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 _)

theorem integrableOn_quadratic_fderiv_of_lipschitz [FiniteDimensional ℝ F]
    {f : ℂ → F} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S : Set ℂ} (hS : IsCompact S) {K : Set F} (hK : IsCompact K)
    (hfK : MapsTo f S K) (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) :
    IntegrableOn (fun z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) S := by
  borelize F
  let μ : Measure ℂ := volume.restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  have hm (w : ℂ) : MemLp (fun z => fderiv ℝ f z w) 2 μ := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
      ((L : ℝ) * ‖w‖)
    exact Eventually.of_forall fun z => ((fderiv ℝ f z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg w))
  have hAc : ContinuousOn (fun z => A (f z)) S := hA.comp hf.continuous.continuousOn hfK
  have hAm (v w : F) : AEStronglyMeasurable (fun z => A (f z) v w) μ :=
    ((hAc.clm_apply continuousOn_const).clm_apply continuousOn_const).aestronglyMeasurable
      hS.measurableSet
  have hnorm : ContinuousOn (fun x => ‖A x‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  have hAb : ∀ᵐ z ∂μ, ‖A (f z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact hC (mem_image_of_mem (fun x => ‖A x‖) (hfK hz))
  exact ((integrable_bilinear_of_apply_aestronglyMeasurable (fun z => A (f z))
    hAm hAb (hm 1) (hm 1)).add
    (integrable_bilinear_of_apply_aestronglyMeasurable (fun z => A (f z))
      hAm hAb (hm Complex.I) (hm Complex.I))).div_const 2

end Normed

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_convex_thin_annulus_tendsto_quadratic_energy
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    {R : ℝ} (hR : 0 < R)
    (hgap : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
      ‖v n (circleMap 0 R (2 * Real.pi * t - Real.pi)) -
        u n (circleMap 0 R (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0))
    {D : ℝ} (hder : ∀ n, (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => v n (circleMap 0 R (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => u n (circleMap 0 R (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤ D)
    {K : Set F} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (huK : ∀ᶠ n in atTop, MapsTo (u n) (sphere (0 : ℂ) R) K)
    (hvK : ∀ n, MapsTo (v n) (closedBall (0 : ℂ) R) K) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, h n < R / 2 ∧
        (∃ C : ℝ≥0, LipschitzWith C (attachThinAnnulus (u n) (v n) id R (h n))) ∧
        MapsTo (attachThinAnnulus (u n) (v n) id R (h n)) (closedBall (0 : ℂ) R) K) ∧
      (∀ n z, R ≤ ‖z‖ → attachThinAnnulus (u n) (v n) id R (h n) z = u n z) ∧
      ∀ (A : F → F →L[ℝ] F →L[ℝ] ℝ), ContinuousOn A K →
        Tendsto (fun n =>
          (∫ z in closedBall (0 : ℂ) R,
            (A (attachThinAnnulus (u n) (v n) id R (h n) z)
                (fderiv ℝ (attachThinAnnulus (u n) (v n) id R (h n)) z 1)
                (fderiv ℝ (attachThinAnnulus (u n) (v n) id R (h n)) z 1) +
              A (attachThinAnnulus (u n) (v n) id R (h n) z)
                (fderiv ℝ (attachThinAnnulus (u n) (v n) id R (h n)) z Complex.I)
                (fderiv ℝ (attachThinAnnulus (u n) (v n) id R (h n)) z Complex.I)) / 2) -
          (∫ z in closedBall (0 : ℂ) R,
            (A (v n z) (fderiv ℝ (v n) z 1) (fderiv ℝ (v n) z 1) +
              A (v n z) (fderiv ℝ (v n) z Complex.I) (fderiv ℝ (v n) z Complex.I)) / 2))
          atTop (𝓝 0) := by
  obtain ⟨h, hh, hh0, hgood, houter, hnorm⟩ :=
    exists_width_tendsto_annulus_energy_attachThinAnnulus_zero u v Ku Kv hu hv
      (fun _ => R) hR (fun _ => ⟨le_rfl, le_rfl⟩) hgap hder id differentiable_id
      (L := 1) (by
        intro x
        rw [fderiv_id]
        exact ContinuousLinearMap.norm_id_le) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hmaps : ∀ᶠ n in atTop,
      MapsTo (attachThinAnnulus (u n) (v n) id R (h n)) (closedBall (0 : ℂ) R) K := by
    filter_upwards [hgood, huK] with n hn huKn
    exact attachThinAnnulus_mapsTo_closedBall_of_convex hKconv (hh n)
      (by linarith [hn.1]) huKn (hvK n)
  refine ⟨h, hh, hh0, hgood.and hmaps |>.mono (fun n hn =>
    ⟨hn.1.1, hn.1.2, hn.2⟩), houter, ?_⟩
  intro A hA
  let f (n : ℕ) := attachThinAnnulus (u n) (v n) id R (h n)
  let S (n : ℕ) := {z : ℂ | ‖z‖ ∈ Icc (R - h n) R}
  let energy (w : ℂ → F) (z : ℂ) :=
    (A (w z) (fderiv ℝ w z 1) (fderiv ℝ w z 1) +
      A (w z) (fderiv ℝ w z Complex.I) (fderiv ℝ w z Complex.I)) / 2
  have hsub (n : ℕ) : S n ⊆ closedBall (0 : ℂ) R := fun z hz =>
    mem_closedBall_zero_iff.mpr hz.2
  have hcompact (n : ℕ) : IsCompact (S n) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (hsub n)
  have hquad : Tendsto (fun n => ∫ z in S n, energy (f n) z) atTop (𝓝 0) :=
    tendsto_integral_quadratic_fderiv_of_eventually_lipschitz f S hcompact hK A hA
      (by
        filter_upwards [hgood, hmaps] with n hn hnK
        exact ⟨hn.2, hnK.mono_left (hsub n)⟩) hnorm
  apply hquad.congr'
  filter_upwards [hgood, hmaps] with n hn hnK
  obtain ⟨C, hC⟩ := hn.2
  have hhR : h n < R := by linarith [hn.1]
  have hint := integrableOn_quadratic_fderiv_of_lipschitz hC
    (isCompact_closedBall (0 : ℂ) R) hK hnK A hA
  have heq := integral_quadratic_fderiv_attachThinAnnulus_closedBall
    A (u n) (v n) id (hh n) hhR (le_refl R) hint
  change (∫ z in closedBall (0 : ℂ) R, energy (f n) z) =
    (∫ z in closedBall (0 : ℂ) R, energy (v n) z) +
      (∫ z in closedBall (0 : ℂ) R \ closedBall (0 : ℂ) (R - h n), energy (f n) z) +
      ∫ z in closedBall (0 : ℂ) R \ closedBall (0 : ℂ) R, energy (u n) z at heq
  simp only [Set.sdiff_self, setIntegral_empty, add_zero] at heq
  have hsets : closedBall (0 : ℂ) R \ closedBall (0 : ℂ) (R - h n) =ᵐ[volume] S n := by
    have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ sphere (0 : ℂ) (R - h n) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere volume (0 : ℂ) (R - h n)
    filter_upwards [hnull] with z hz
    apply propext
    have hne : ‖z‖ ≠ R - h n := by simpa only [mem_sphere, dist_zero_right] using hz
    change (z ∈ closedBall (0 : ℂ) R ∧ z ∉ closedBall (0 : ℂ) (R - h n)) ↔
      (R - h n ≤ ‖z‖ ∧ ‖z‖ ≤ R)
    simp only [mem_closedBall, dist_zero_right, not_le]
    exact ⟨fun hz => ⟨hz.2.le, hz.1⟩,
      fun hz => ⟨hz.2, lt_of_le_of_ne hz.1 hne.symm⟩⟩
  have hshell : (∫ z in closedBall (0 : ℂ) R \ closedBall (0 : ℂ) (R - h n),
      energy (f n) z) = ∫ z in S n, energy (f n) z := setIntegral_congr_set hsets
  change (∫ z in S n, energy (f n) z) =
    (∫ z in closedBall (0 : ℂ) R, energy (f n) z) -
      ∫ z in closedBall (0 : ℂ) R, energy (v n) z
  rw [heq, hshell]
  ring

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/ConvexAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/LocalLowerSemicontinuity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal Pointwise

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem integral_weighted_diskMapEnergyDensity_comp_affine
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (ρ : M → ℝ) (b : ℂ)
    {r : ℝ} (hr : r ≠ 0) (S : Set ℂ) :
    (∫ z in S, ρ (U (b + r • z)) * diskMapEnergyDensity g (fun w => U (b + r • w)) z) =
      ∫ z in (fun w => b + r • w) '' S, ρ (U z) * diskMapEnergyDensity g U z := by
  simp_rw [diskMapEnergyDensity_comp_affine]
  have heq (z : ℂ) : ρ (U (b + r • z)) * (r ^ 2 * diskMapEnergyDensity g U (b + r • z)) =
      r ^ 2 * (ρ (U (b + r • z)) * diskMapEnergyDensity g U (b + r • z)) := by ring
  simp_rw [heq]
  rw [integral_const_mul, Measure.setIntegral_comp_smul volume
    (fun z => ρ (U (b + z)) * diskMapEnergyDensity g U (b + z)) S hr]
  simp only [Complex.finrank_real_complex, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr), one_mul]
  simpa only [← image_smul, image_image] using
    ((measurePreserving_add_left (volume : Measure ℂ) b).setIntegral_image_emb
      (MeasurableEquiv.addLeft b).measurableEmbedding
      (fun z => ρ (U z) * diskMapEnergyDensity g U z) (r • S)).symm

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem integral_weighted_disk_energy_of_affine_restriction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (hU : Continuous U)
    (ρ : M → ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    let w : C(closedDisk, M) := ⟨fun z => U (b + r • (z : ℂ)),
      hU.comp (continuous_const.add (continuous_subtype_val.const_smul r))⟩
    (∫ z in closedBall (0 : ℂ) 1,
      ρ (diskExtension w z) * diskMapEnergyDensity g (diskExtension w) z) =
      ∫ z in ball b r, ρ (U z) * diskMapEnergyDensity g U z := by
  intro w
  have heq : (∫ z in closedBall (0 : ℂ) 1,
      ρ (diskExtension w z) * diskMapEnergyDensity g (diskExtension w) z) =
      ∫ z in closedBall (0 : ℂ) 1,
        ρ (U (b + r • z)) * diskMapEnergyDensity g (fun y => U (b + r • y)) z := by
    apply integral_congr_ae
    filter_upwards [ae_disk_interior] with z hz
    have he : diskExtension w =ᶠ[𝓝 z] (fun y => U (b + r • y)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact diskExtension_coe w ⟨y, ball_subset_closedBall hy⟩
    unfold diskMapEnergyDensity diskMapPartial
    rw [he.mfderiv_eq, he.eq_of_nhds]
    rfl
  rw [heq, integral_weighted_diskMapEnergyDensity_comp_affine g U ρ b hr.ne']
  have himage : (fun w : ℂ => b + r • w) '' closedBall 0 1 = closedBall b r := by
    simpa only [← image_vadd, ← image_smul, image_image, vadd_eq_add] using
      affinity_unitClosedBall hr.le b
  rw [himage]
  have hrestrict : (volume.restrict (closedBall b r)).restrict (ball b r) =
      volume.restrict (closedBall b r) :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_mem_ball_of_measure_sphere_eq_zero (Measure.addHaar_sphere volume b r))
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr ball_subset_closedBall] at hrestrict
  rw [hrestrict]

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem weighted_chart_energy_le_liminf_on_ball
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p)
    (hρ : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A)
    (hw : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm x))) i) (ball 0 1))
    (b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hbr : ‖b‖ + r < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B (p : M) := (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball b r,
      B (v (e x)) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      liminf (fun n => ∫ z in ball (e b) r,
        ρ (diskExtension (u n) z) * diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let U (n : ℕ) : ℂ → M := diskExtension (u n)
  have hUc (n : ℕ) : Continuous (U n) := (u n).continuous.comp diskRetraction_lipschitz.continuous
  let a : ℂ → ℂ := fun z => e b + r • z
  let w (n : ℕ) : C(closedDisk, M) := ⟨fun z => U n (a z),
    (hUc n).comp (continuous_const.add (continuous_subtype_val.const_smul r))⟩
  have hscaleLip : LipschitzWith (Real.nnabs r) a := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [a, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs, Real.coe_nnabs, le_refl]
  have hwLip (n : ℕ) : ∃ C : ℝ≥0, ∀ z z',
      riemannianEDistOf g (w n z) (w n z') ≤ (C : ℝ≥0∞) * edist z z' := by
    obtain ⟨C, hC⟩ := hLip n
    refine ⟨C * Real.nnabs r, fun z z' => ?_⟩
    exact (diskExtension_riemannian_lipschitz g hC (a z) (a z')).trans
      ((mul_le_mul_right (hscaleLip z z') (C : ℝ≥0∞)).trans_eq (by
        rw [ENNReal.coe_mul, mul_assoc]
        rfl))
  have hballC : ball (e b) r ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hn : ‖z‖ ≤ dist z (e b) + ‖e b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - e b) (e b)
    rw [e.norm_map] at hn
    exact mem_ball.mpr (by rw [dist_zero_right]; have hd := mem_ball.mp hz; linarith)
  have hmaps : MapsTo a (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    apply hballC
    simp only [a, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_iff_lt_one_right hr).mpr (mem_ball_zero_iff.mp hz)
  have hwAE : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (w n) z) atTop (𝓝 (v (a z))) := by
    have hq := ((measurePreserving_add_left (volume : Measure ℂ) (e b)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hr.ne')).restrict hmaps
    filter_upwards [hq.ae hae, ae_restrict_mem measurableSet_ball] with z hz hzB
    have heq (n : ℕ) : diskExtension (w n) z = U n (a z) :=
      diskExtension_coe (w n) ⟨z, ball_subset_closedBall hzB⟩
    simpa only [heq, U, a, Function.comp_apply] using hz
  have hwenergy (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (w n)) z) ≤ A := by
    have hi := integral_weighted_disk_energy_of_affine_restriction g (U n) (hUc n)
      (fun _ => (1 : ℝ)) (e b) hr
    simp only [one_mul] at hi
    rw [hi]
    obtain ⟨C, hC⟩ := hLip n
    exact (setIntegral_mono_set (integrable_diskMapEnergyDensity g hC)
      (Eventually.of_forall fun z => div_nonneg
        (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
          (by norm_num))
      (Eventually.of_forall (hballC.trans ball_subset_closedBall))).trans (henergy n)
  obtain ⟨hv, hbound⟩ := exists_weighted_chart_energy_le_liminf_of_cutoffs
    g L Φ χ ρ hχ hχc hχsupport hρsmooth hρc hρnonneg hρ w (v ∘ a) hwLip hwAE hwenergy
  let B (p : M) := (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
    L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hplane : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) => b + r • x) (ball 0 1) (ball 0 1) := by
    intro x hx
    have hxnorm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hn := norm_add_le b (r • x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hn
    exact mem_ball_zero_iff.mpr (hn.trans_lt (by nlinarith))
  let hw' (i : Fin m) := ((hw i).compAddSmul b hr.ne').restrict isOpen_ball hplane
  have heqfun (i : Fin m) :
      (fun x => L (χ (v (e (b + r • x))) • Φ.symm (v (e (b + r • x)))) i) =
        (fun x => L (χ ((v ∘ a) (e x)) • Φ.symm ((v ∘ a) (e x))) i) := by
    funext x
    simp only [Function.comp_apply, a, map_add, map_smul]
  have hgr (i : Fin m) : (hw' i).weakGrad =ᵐ[volume.restrict (ball 0 1)] (hv i).weakGrad := by
    have hfun : (fun x => L (χ (v (e (b + r • x))) • Φ.symm (v (e (b + r • x)))) i) =ᵐ[
        volume.restrict (ball 0 1)]
        (fun x => L (χ ((v ∘ a) (e x)) • Φ.symm ((v ∘ a) (e x))) i) :=
      Eventually.of_forall fun x => congrFun (heqfun i) x
    exact ((hw' i).congr hfun).ae_eq isOpen_ball (hv i)
  have hgradEq : (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      B ((v ∘ a) (e x)) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in ball b r,
        B (v (e x)) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    trans ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      B (v (e (b + r • x)))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hr.ne').weakGrad x j))
        (WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hr.ne').weakGrad x j))
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hgr] with x hx
      have hG : (WithLp.toLp 2 (fun i => (hv i).weakGrad x j) : EuclideanSpace ℝ (Fin m)) =
          WithLp.toLp 2 (fun i => ((hw i).compAddSmul b hr.ne').weakGrad x j) := by
        ext i
        exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z j) (hx i).symm
      rw [hG]
      simp only [Function.comp_apply, a, map_add, map_smul]
    · exact Analysis.integral_quadratic_weakGrad_compAddSmul_ball hw (fun x => B (v (e x))) b hr j
  have hweighted (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1,
      ρ (diskExtension (w n) z) * diskMapEnergyDensity g (diskExtension (w n)) z) =
      ∫ z in ball (e b) r, ρ (U n z) * diskMapEnergyDensity g (U n) z :=
    integral_weighted_disk_energy_of_affine_restriction g (U n) (hUc n) ρ (e b) hr
  change (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
    B ((v ∘ a) (e x)) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ≤ _ at hbound
  rw [hgradEq] at hbound
  simpa only [hweighted] using hbound

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem chart_energy_le_liminf_disk_energy_on_ball
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p)
    (hρ : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A)
    (hw : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm x))) i) (ball 0 1))
    (b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hbr : ‖b‖ + r < 1)
    (hρle : ∀ p, ρ p ≤ 1)
    (hρone : ∀ x ∈ ball b r, ρ (v (Complex.orthonormalBasisOneI.repr.symm x)) = 1)
    (hz : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm x))) i) (ball b r)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B (p : M) := (pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
    (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball b r,
      B (v (e x)) (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      liminf (fun n => ∫ z in ball (e b) r,
        diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let U (n : ℕ) : ℂ → M := diskExtension (u n)
  let B (p : M) := (pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
    L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let Bw (p : M) := (ρ p • pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
    L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hsub : ball b r ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
    exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  have hsubC : ball (e b) r ⊆ closedBall (0 : ℂ) 1 := by
    intro z hzB
    have hn : ‖z‖ ≤ dist z (e b) + ‖e b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - e b) (e b)
    rw [e.norm_map] at hn
    exact mem_closedBall_zero_iff.mpr (by have hd := mem_ball.mp hzB; linarith)
  have hχone (x) (hx : x ∈ ball b r) : χ (v (e x)) = 1 := by
    have hne : ρ (v (e x)) ≠ 0 := by rw [hρone x hx]; exact one_ne_zero
    exact (interior_subset (s := {p : M | χ p = 1})) (hρ (subset_tsupport _ hne)).1
  have hgr (i : Fin m) : (hw i).weakGrad =ᵐ[volume.restrict (ball b r)] (hz i).weakGrad := by
    let hw' := (hw i).restrict isOpen_ball hsub
    have heq : (fun x => L (χ (v (e x)) • Φ.symm (v (e x))) i) =ᵐ[
        volume.restrict (ball b r)] (fun x => L (Φ.symm (v (e x))) i) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hχone x hx, one_smul]
    exact (hw'.congr heq).ae_eq isOpen_ball (hz i)
  have hleft : (∑ j : Fin 2, ∫ x in ball b r,
      Bw (v (e x)) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in ball b r,
        B (v (e x)) (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hz i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hgr, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hG : (WithLp.toLp 2 (fun i => (hw i).weakGrad x j) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 (fun i => (hz i).weakGrad x j) := by
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z j) (hx i)
    have hρx : ρ (v (e x)) = 1 := hρone x hxB
    simp only [hG, Bw, hρx, one_smul, B]
  have hweighted := weighted_chart_energy_le_liminf_on_ball g L Φ χ ρ hχ hχc hχsupport
    hρsmooth hρc hρnonneg hρ u v hLip hae henergy hw b hr hbr
  change (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball b r,
    Bw (v (e x)) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤ _ at hweighted
  rw [hleft] at hweighted
  apply hweighted.trans
  have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (U n) z :=
    div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hInt (n : ℕ) : IntegrableOn (diskMapEnergyDensity g (U n)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨C, hC⟩ := hLip n
    exact integrable_diskMapEnergyDensity g hC
  have hWInt (n : ℕ) : IntegrableOn
      (fun z => ρ (U n z) * diskMapEnergyDensity g (U n) z) (ball (e b) r) := by
    apply ((hInt n).mono_set hsubC).bdd_mul (c := (1 : ℝ))
      (hρsmooth.continuous.comp ((u n).continuous.comp
        diskRetraction_lipschitz.continuous)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖ρ (U n z)‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hρnonneg _)]
      exact hρle _
  have hmono (n : ℕ) : (∫ z in ball (e b) r,
      ρ (U n z) * diskMapEnergyDensity g (U n) z) ≤
      ∫ z in ball (e b) r, diskMapEnergyDensity g (U n) z := by
    apply integral_mono_ae (hWInt n) ((hInt n).mono_set hsubC)
    exact Eventually.of_forall fun z => mul_le_of_le_one_left (hnonneg n z) (hρle _)
  have hupper (n : ℕ) : (∫ z in ball (e b) r, diskMapEnergyDensity g (U n) z) ≤ A :=
    (setIntegral_mono_set (hInt n) (Eventually.of_forall (hnonneg n))
      (Eventually.of_forall hsubC)).trans (henergy n)
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n =>
      ∫ z in ball (e b) r, ρ (U n z) * diskMapEnergyDensity g (U n) z) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ ∫ z in ball (e b) r,
      ρ (U n z) * diskMapEnergyDensity g (U n) z
    exact Eventually.of_forall fun n => integral_nonneg fun z =>
      mul_nonneg (hρnonneg _) (hnonneg n z)
  exact liminf_le_liminf (Eventually.of_forall hmono) hlo
    (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall hupper))

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem translated_chart_energy_le_liminf_disk_energy
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρle : ∀ p, ρ p ≤ 1)
    (hρ : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A)
    (hw : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm x))) i) (ball 0 1))
    (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hbR : ‖b‖ + R < 1)
    (hρone : ∀ x ∈ ball b R, ρ (v (Complex.orthonormalBasisOneI.repr.symm x)) = 1)
    (hz : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm (b + x)))) i)
      (ball 0 R)) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let z := fun x => L (Φ.symm (v (e (b + x))))
    let ψ := fun p => Φ (L.symm p)
    (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      pullbackMetricCoefficients g ψ (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      liminf (fun n => ∫ y in ball (e b) r,
        diskMapEnergyDensity g (diskExtension (u n)) y) atTop := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let z := fun x => L (Φ.symm (v (e (b + x))))
  let ψ := fun p => Φ (L.symm p)
  let B (p : M) := (pullbackMetricCoefficients g Φ (Φ.symm p)).bilinearComp
    L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hsub : ball b R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
    exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  have hone (x) (hx : x ∈ ball b R) : χ (v (e x)) = 1 ∧ v (e x) ∈ Φ.target := by
    have hne : ρ (v (e x)) ≠ 0 := by rw [hρone x hx]; exact one_ne_zero
    have h := hρ (subset_tsupport _ hne)
    exact ⟨(interior_subset (s := {p : M | χ p = 1})) h.1, h.2⟩
  have hfun (i : Fin m) : (fun x => L (χ (v (e x)) • Φ.symm (v (e x))) i) =ᵐ[
      volume.restrict (ball b R)] (fun x => L (Φ.symm (v (e x))) i) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [(hone x hx).1, one_smul]
  let hz₀ (i : Fin m) := ((hw i).restrict isOpen_ball hsub).congr (hfun i)
  have htranslate : (fun x : EuclideanSpace ℝ (Fin 2) => b + (1 : ℝ) • x) ⁻¹' ball b R =
      ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    ext x
    simp only [mem_preimage, one_smul, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  let ht (i : Fin m) := ((hz₀ i).compAddSmul b (one_ne_zero : (1 : ℝ) ≠ 0)).restrict
    isOpen_ball (by rw [htranslate])
  have hgr (i : Fin m) : (fun x => (hw i).weakGrad (b + x)) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)] (hz i).weakGrad := by
    have heq : (fun x => L (Φ.symm (v (e (b + (1 : ℝ) • x)))) i) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R)] (fun x => z x i) := by
      filter_upwards [] with x
      simp only [one_smul, z]
    have hg := ((ht i).congr heq).ae_eq isOpen_ball (hz i)
    simpa only [ht, DeGiorgi.MemW1pWitness.compAddSmul, one_smul, hz₀,
      DeGiorgi.MemW1pWitness.restrict, DeGiorgi.MemW1pWitness.congr] using hg
  have hcoeff (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
      pullbackMetricCoefficients g ψ (z x) = B (v (e (b + x))) := by
    have hxR : b + x ∈ ball b R := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using
        ball_subset_ball hrR hx
    have hp := (hone (b + x) hxR).2
    have hsrc : Φ.symm (v (e (b + x))) ∈ Φ.source := Φ.toOpenPartialHomeomorph.map_target hp
    have hD : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ψ (z x) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (v (e (b + x))))).comp
          L.symm.toContinuousLinearMap := by
      have hΦ := (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hsrc)).mdifferentiableAt
        (by simp)
      have hL : Differentiable ℝ L.symm := L.symm.differentiable
      have heq : L.symm (z x) = Φ.symm (v (e (b + x))) := L.symm_apply_apply _
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E)
        ((Φ : E → M) ∘ L.symm) (z x) = _
      rw [mfderiv_comp (z x) (heq.symm ▸ hΦ) (hL (z x)).mdifferentiableAt,
        mfderiv_eq_fderiv, L.symm.fderiv, heq]
      rfl
    ext ξ η
    simp only [pullbackMetricCoefficients_apply, hD]
    change g.inner (Φ (L.symm (z x)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (v (e (b + x)))) (L.symm ξ))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (v (e (b + x)))) (L.symm η)) = _
    have heq : L.symm (z x) = Φ.symm (v (e (b + x))) := L.symm_apply_apply _
    rw [heq]
    rfl
  have hleft : (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      pullbackMetricCoefficients g ψ (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in ball b r,
        B (v (e x)) (WithLp.toLp 2 (fun i => (hz₀ i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hz₀ i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    trans ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      B (v (e (b + x))) (WithLp.toLp 2 (fun i => (hw i).weakGrad (b + x) j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad (b + x) j))
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR)
        (ae_all_iff.mpr hgr), ae_restrict_mem measurableSet_ball] with x hx hxB
      have hG : (WithLp.toLp 2 (fun i => (hz i).weakGrad x j) : EuclideanSpace ℝ (Fin m)) =
          WithLp.toLp 2 (fun i => (hw i).weakGrad (b + x) j) := by
        ext i
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) (hx i).symm
      rw [hcoeff x hxB, hG]
    · have hm := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) b
      have h := hm.setIntegral_preimage_emb (MeasurableEquiv.addLeft b).measurableEmbedding
          (fun x => B (v (e x)) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) (ball b r)
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) => b + x) ⁻¹' ball b r = ball 0 r := by
        ext x
        simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
      rw [heq] at h
      exact h
  have hls := chart_energy_le_liminf_disk_energy_on_ball g L Φ χ ρ hχ hχc hχsupport
    hρsmooth hρc hρnonneg hρ u v hLip hae henergy hw b hr (by linarith) hρle
    (fun x hx => hρone x (ball_subset_ball hrR hx))
    (fun i => (hz₀ i).restrict isOpen_ball (ball_subset_ball hrR))
  change (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 r,
    pullbackMetricCoefficients g ψ (z x)
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤ _
  rw [hleft]
  exact hls

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem integral_disk_energy_comp_add_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) {L : ℝ≥0}
    (hu : ∀ z z', riemannianEDistOf g (u z) (u z') ≤ (L : ℝ≥0∞) * edist z z')
    {b : ℂ} {R : ℝ} (hbR : ‖b‖ + R < 1)
    {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) R) :
    (∫ z in S, diskMapEnergyDensity g (fun y => diskExtension u (b + y)) z) ≤
      ∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z := by
  have hchange := integral_diskMapEnergyDensity_comp_affine g (diskExtension u) b
    (one_ne_zero : (1 : ℝ) ≠ 0) S
  simp only [one_smul] at hchange
  rw [hchange]
  apply setIntegral_mono_set (integrable_diskMapEnergyDensity g hu)
    (Eventually.of_forall fun z => div_nonneg
      (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _)) (by norm_num))
  apply Eventually.of_forall
  rintro z ⟨y, hy, rfl⟩
  have hyR := mem_closedBall_zero_iff.mp (hS hy)
  exact mem_closedBall_zero_iff.mpr ((norm_add_le b y).trans
    (by linarith : ‖b‖ + ‖y‖ ≤ 1))

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/LocalLowerSemicontinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLocalization.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_centered_chart_cutoffs_of_continuous_ae_limit
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (hsource : (0 : E) ∈ Φ.source)
    (u : ℕ → C(closedDisk, M)) (V : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (V z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A)
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ < 1)
    (hcenter : Φ 0 = V (Complex.orthonormalBasisOneI.repr.symm b)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ χ ρ : SmoothBumpFunction 𝓘(ℝ, E) (V (e b)),
      tsupport (χ : M → ℝ) ⊆ Φ.target ∧
      tsupport (ρ : M → ℝ) ⊆ interior {p | χ p = 1} ∩ Φ.target ∧
      ∃ (_ : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
          (fun x => L (χ (V (e x)) • Φ.symm (V (e x))) i) (ball 0 1)),
        ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ‖b‖ + R < 1 ∧
          MapsTo L.symm (closedBall (0 : EuclideanSpace ℝ (Fin m)) a) Φ.source ∧
          MapsTo (fun x => V (e x)) (closedBall b R) {p | ρ p = 1} ∧
          MapsTo (fun x => L (Φ.symm (V (e x)))) (closedBall b R) (ball 0 a) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  have htarget : V (e b) ∈ Φ.target := hcenter ▸ Φ.toOpenPartialHomeomorph.map_source hsource
  obtain ⟨χ, _, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (V (e b))).mem_iff.mp
      (Φ.open_target.mem_nhds htarget)
  have hρnb : interior {p : M | χ p = 1} ∩ Φ.target ∈ 𝓝 (V (e b)) :=
    inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one))
      (Φ.open_target.mem_nhds htarget)
  obtain ⟨ρ, _, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (V (e b))).mem_iff.mp hρnb
  obtain ⟨hw, _⟩ := exists_weighted_chart_energy_le_liminf_of_cutoffs
    g L Φ χ ρ χ.contMDiff χ.hasCompactSupport hχ ρ.contMDiff ρ.hasCompactSupport
    (fun _ => ρ.nonneg) hρ u V hLip hae henergy
  have hLn : L.symm ⁻¹' Φ.source ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) := by
    apply L.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [map_zero] using Φ.open_source.mem_nhds hsource
  obtain ⟨a, ha, haS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hLn
  have hVc : ContinuousAt (fun x => V (e x)) b :=
    (hV.continuousAt (isOpen_ball.mem_nhds (by
      simpa only [mem_ball_zero_iff, e.norm_map] using hb))).comp e.continuous.continuousAt
  have hΦ : ContinuousAt (fun p : M => Φ.symm p) (V (e b)) :=
    Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds htarget)
  have hΦV : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => Φ.symm (V (e x))) b :=
    hΦ.comp (f := fun x : EuclideanSpace ℝ (Fin 2) => V (e x)) hVc
  have hcoord : ContinuousAt (fun x => L (Φ.symm (V (e x)))) b :=
    L.continuous.continuousAt.comp hΦV
  have hzero : L (Φ.symm (V (e b))) = 0 := by
    have hi : Φ.symm (Φ 0) = 0 := Φ.toOpenPartialHomeomorph.left_inv hsource
    rw [← hcenter, hi, map_zero]
  have hnear : {x | ρ (V (e x)) = 1 ∧ L (Φ.symm (V (e x))) ∈ ball 0 a} ∈ 𝓝 b :=
    (hVc.eventually ρ.eventuallyEq_one).and
      (hcoord.preimage_mem_nhds (by rw [hzero]; exact ball_mem_nhds _ ha))
  obtain ⟨R₀, hR₀, hnearR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let R := min R₀ ((1 - ‖b‖) / 2)
  refine ⟨χ, ρ, hχ, hρ, hw, a, R, ha, lt_min hR₀ (by linarith), ?_, haS, ?_, ?_⟩
  · have h := min_le_right R₀ ((1 - ‖b‖) / 2)
    dsimp only [R]
    linarith
  · intro x hx
    exact (hnearR (closedBall_subset_closedBall (min_le_left _ _) hx)).1
  · intro x hx
    exact (hnearR (closedBall_subset_closedBall (min_le_left _ _) hx)).2

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLocalization.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartComparison.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_disk_in_convex_chart_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : F → M} {U K : Set F}
    (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → F) (L : ℝ≥0), LipschitzWith L f →
      MapsTo f (closedBall (0 : ℂ) 1) K →
      ∃ w : C(closedDisk, M),
        (∀ z : closedDisk, w z = ψ (f z)) ∧
        (∀ z z', riemannianEDistOf g (w z) (w z') ≤ (C * L : ℝ≥0∞) * edist z z') ∧
        riemannianDiskEnergy g w =
          ∫ z in closedBall (0 : ℂ) 1,
            (pullbackMetricCoefficients g ψ (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
              pullbackMetricCoefficients g ψ (f z)
                (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  let A := pullbackMetricCoefficients g ψ
  have hA : ContinuousOn A K :=
    (contDiffOn_pullback_metric_coefficients g hU hψ).continuousOn.mono hKU
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    ((@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA)
  let C : ℝ≥0 := Real.nnabs (Real.sqrt (max B 0))
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hbound (x : F) (hx : x ∈ K) (ξ : F) :
      Real.sqrt (g.inner (ψ x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x ξ)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x ξ)) ≤ C * ‖ξ‖ := by
    have hxB : ‖A x‖ ≤ max B 0 := (hB (mem_image_of_mem (fun x => ‖A x‖) hx)).trans
      (le_max_left _ _)
    have hquad : A x ξ ξ ≤ max B 0 * ‖ξ‖ ^ 2 := by
      calc
        _ ≤ ‖A x ξ ξ‖ := le_abs_self _
        _ ≤ ‖A x‖ * ‖ξ‖ * ‖ξ‖ := (A x).le_opNorm₂ ξ ξ
        _ ≤ max B 0 * ‖ξ‖ * ‖ξ‖ := by gcongr
        _ = max B 0 * ‖ξ‖ ^ 2 := by ring
    have hs := Real.sqrt_le_sqrt hquad
    simpa only [Real.sqrt_mul hB0, Real.sqrt_sq_eq_abs, abs_norm, C,
      Real.coe_nnabs, abs_of_nonneg (Real.sqrt_nonneg _), A,
      pullbackMetricCoefficients_apply] using hs
  have hψLip (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      riemannianEDistOf g (ψ x) (ψ y) ≤ (C : ℝ≥0∞) * edist x y :=
    riemannian_edist_le_on_convex_source g hU (hψ.of_le (by simp)) hKU hKconv hbound hx hy
  refine ⟨C, ?_⟩
  intro f L hf hfK
  let w : C(closedDisk, M) := ⟨fun z => ψ (f z),
    hψ.continuousOn.comp_continuous (hf.continuous.comp continuous_subtype_val)
      (fun z => hKU (hfK z.property))⟩
  refine ⟨w, fun _ => rfl, ?_, ?_⟩
  · intro z z'
    exact (hψLip (f z) (hfK z.property) (f z') (hfK z'.property)).trans
      ((mul_le_mul_right (hf z z') (C : ℝ≥0∞)).trans_eq (by rw [mul_assoc]; rfl))
  · apply integral_congr_ae
    filter_upwards [ae_disk_interior, ae_restrict_of_ae hf.ae_differentiableAt] with z hz hdf
    have hψz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ψ (f z) :=
      (hψ.contMDiffAt (hU.mem_nhds (hKU (hfK (ball_subset_closedBall hz))))).mdifferentiableAt
        (by simp)
    have heq : diskExtension w =ᶠ[𝓝 z] ψ ∘ f := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact diskExtension_coe w ⟨y, ball_subset_closedBall hy⟩
    have hD : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (ψ ∘ f) z =
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ (f z)).comp (fderiv ℝ f z) := by
      rw [mfderiv_comp z hψz hdf.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    unfold diskMapEnergyDensity diskMapPartial
    rw [heq.mfderiv_eq, heq.eq_of_nhds, hD]
    rfl

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem disk_energy_le_chart_filling_add_minimizing_defect
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : F → M} {U K : Set F}
    (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hKU : K ⊆ U)
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : u ∈ weaklyMonotoneDiskCompetitors g γ)
    {f : ℂ → F} {L : ℝ≥0} (hf : LipschitzWith L f)
    {b : ℂ} {R : ℝ} (hR : 0 < R) (hbR : ‖b‖ + R < 1)
    (hfK : MapsTo f (closedBall (0 : ℂ) R) K)
    (hboundary : ∀ z ∈ sphere (0 : ℂ) R, ψ (f z) = diskExtension u (b + z)) :
    (∫ z in closedBall b R, diskMapEnergyDensity g (diskExtension u) z) ≤
      (∫ z in closedBall (0 : ℂ) R,
        (pullbackMetricCoefficients g ψ (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          pullbackMetricCoefficients g ψ (f z)
            (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) +
        (riemannianDiskEnergy g u -
          sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  let F₀ : ℂ → F := fun z => f (R • z)
  have hF : LipschitzWith (L * Real.nnabs R) F₀ := hf.comp (lipschitzWith_smul R)
  have hFK : MapsTo F₀ (closedBall (0 : ℂ) 1) K := by
    intro z hz
    apply hfK
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hR.le).trans_eq (mul_one R)
  obtain ⟨C, hC⟩ := exists_disk_in_convex_chart_of_lipschitz g hU hψ hK hKconv hKU
  obtain ⟨w, hw, hwLip, hwE⟩ := hC F₀ (L * Real.nnabs R) hF hFK
  have hboundaryw (z : closedDisk) (hz : ‖(z : ℂ)‖ = 1) :
      w z = diskExtension u (b + R • (z : ℂ)) := by
    rw [hw]
    exact hboundary _ (by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one])
  obtain ⟨v, hv, _, _, _, hvE⟩ :=
    exists_disk_replacement_from_unit_filling g hu w hwLip hR hbR hboundaryw
  have hbounded : BddBelow ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro e ⟨v, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g v
  have hInf := csInf_le hbounded (mem_image_of_mem
    (fun v : C(closedDisk, M) => riemannianDiskEnergy g v) hv)
  have hscale := Analysis.integral_quadratic_fderiv_comp_smul_closedBall
    (pullbackMetricCoefficients g ψ) f (by norm_num : (0 : ℝ) < 1) hR
  simp only [div_one] at hscale
  have henergy : riemannianDiskEnergy g w =
      ∫ z in closedBall (0 : ℂ) R,
        (pullbackMetricCoefficients g ψ (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          pullbackMetricCoefficients g ψ (f z)
            (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := hwE.trans hscale
  rw [henergy] at hvE
  linarith

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_local_chart_comparison_error_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : F → M} {U K : Set F}
    (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hKU : K ⊆ U)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (p q : ℕ → ℂ → F) (Kp Kq : ℕ → ℝ≥0)
    (hp : ∀ n, LipschitzWith (Kp n) (p n)) (hq : ∀ n, LipschitzWith (Kq n) (q n))
    {b : ℂ} {R : ℝ} (hR : 0 < R) (hbR : ‖b‖ + R < 1)
    (hgap : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
      ‖q n (circleMap 0 R (2 * Real.pi * t - Real.pi)) -
        p n (circleMap 0 R (2 * Real.pi * t - Real.pi))‖ ^ 2) atTop (𝓝 0))
    {D : ℝ} (hder : ∀ n, (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun t => q n (circleMap 0 R (2 * Real.pi * t - Real.pi))) t‖ ^ 2 +
        ‖deriv (fun t => p n (circleMap 0 R (2 * Real.pi * t - Real.pi))) t‖ ^ 2) ≤ D)
    (hpK : ∀ᶠ n in atTop, MapsTo (p n) (sphere (0 : ℂ) R) K)
    (hqK : ∀ n, MapsTo (q n) (closedBall (0 : ℂ) R) K)
    (hboundary : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) R,
      ψ (p n z) = diskExtension (u n) (b + z)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (∫ z in closedBall b R, diskMapEnergyDensity g (diskExtension (u n)) z) ≤
        (∫ z in closedBall (0 : ℂ) R,
          (pullbackMetricCoefficients g ψ (q n z) (fderiv ℝ (q n) z 1) (fderiv ℝ (q n) z 1) +
            pullbackMetricCoefficients g ψ (q n z)
              (fderiv ℝ (q n) z Complex.I) (fderiv ℝ (q n) z Complex.I)) / 2) + ε n := by
  let A := pullbackMetricCoefficients g ψ
  let energy (f : ℂ → F) (z : ℂ) :=
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  have hA : ContinuousOn A K :=
    (contDiffOn_pullback_metric_coefficients g hU hψ).continuousOn.mono hKU
  obtain ⟨h, hh, _, hgood, houter, hconverge⟩ :=
    Analysis.exists_convex_thin_annulus_tendsto_quadratic_energy
      p q Kp Kq hp hq hR hgap hder hK hKconv hpK hqK
  let f (n : ℕ) := attachThinAnnulus (p n) (q n) id R (h n)
  let ε (n : ℕ) := ((∫ z in closedBall (0 : ℂ) R, energy (f n) z) -
    (∫ z in closedBall (0 : ℂ) R, energy (q n) z)) +
    (riemannianDiskEnergy g (u n) -
      sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))
  refine ⟨ε, ?_, ?_⟩
  · have hδ := hmin.sub_const
      (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))
    simpa only [sub_self, add_zero, A, energy, f, ε] using (hconverge A hA).add hδ
  · filter_upwards [hgood, hboundary] with n hn hnb
    obtain ⟨C, hC⟩ := hn.2.1
    have hmatch (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
        ψ (f n z) = diskExtension (u n) (b + z) := by
      rw [show f n z = p n z from houter n z (by
        have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        exact hz'.ge)]
      exact hnb z hz
    have hle := disk_energy_le_chart_filling_add_minimizing_defect
      g hU hψ hK hKconv hKU (hu n) hC hR hbR hn.2.2 hmatch
    change (∫ z in closedBall b R, diskMapEnergyDensity g (diskExtension (u n)) z) ≤
      (∫ z in closedBall (0 : ℂ) R, energy (f n) z) + _ at hle
    change (∫ z in closedBall b R, diskMapEnergyDensity g (diskExtension (u n)) z) ≤
      (∫ z in closedBall (0 : ℂ) R, energy (q n) z) + ε n
    dsimp only [ε]
    linarith

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]

theorem exists_original_energy_comparison_of_sobolev_collar_competitor
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    {P : M → EuclideanSpace ℝ (Fin m)}
    (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 P)
    (hPc : HasCompactSupport P)
    {ψ : EuclideanSpace ℝ (Fin m) → M} {U K : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ ψ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ K)
    (hKU : K ⊆ U) {O : Set X} (hO : IsOpen O)
    (hleft : ∀ x ∈ O, ψ (P (ι x)) = ι x)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (uX : ℕ → ℂ → X) (V : ℂ → X) (b : ℂ)
    (huX : ∀ n z, ι (uX n z) = diskExtension (u n) (b + z))
    (huLip : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (uX n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hbR : ‖b‖ + R < 1)
    (hV : ContinuousOn V {z : ℂ | ‖z‖ ∈ Icc r R})
    (hVO : MapsTo V {z : ℂ | ‖z‖ ∈ Icc r R} O)
    (hVK : MapsTo (fun z => P (ι (V z))) {z : ℂ | ‖z‖ ∈ Icc r R} (interior K))
    (huae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => uX n z) atTop (𝓝 (V z)))
    (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      diskMapEnergyDensity g (ι ∘ uX n) z) ≤ B)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ Ω)
    (hcollar : ∀ z : ℂ, ‖z‖ ∈ Icc r R →
      f (Complex.orthonormalBasisOneI.repr z) = P (ι (V z))) :
    ∃ ρ ∈ Icc r R, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          (∫ z in closedBall b ρ, diskMapEnergyDensity g (diskExtension (u (σ n))) z) ≤
            (1 / 2 : ℝ) * (∑ j : Fin 2,
              ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ,
                pullbackMetricCoefficients g ψ (f x)
                  (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
                  (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) + ε n := by
  obtain ⟨q, Lq, D, _, hq, hqLip, hqK, hqBound, hqae, hqEnergy⟩ :=
    Analysis.Sobolev.Euclidean.exists_smooth_lipschitz_complex_convex_approximation_tendsto_energy
      hK hKconv h0 hΩ hf hfK hball
  have hAnn : {z : ℂ | ‖z‖ ∈ Icc r R} ⊆ closedBall (0 : ℂ) R :=
    fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hqae' : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => q n z) atTop (𝓝 (P (ι (V z)))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAnn hqae,
      ae_restrict_mem (measurableSet_Icc.preimage continuous_norm.measurable)] with z hz hzA
    simpa only [zero_add, hcollar z hzA] using hz
  have hqAnn (n : ℕ) : (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖fderiv ℝ (q n) z‖ ^ 2) ≤ 2 * D := by
    have hi : IntegrableOn (fun z => ‖fderiv ℝ (q n) z‖ ^ 2) (closedBall (0 : ℂ) R) :=
      (((hq n).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) R)
    exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hAnn)).trans (hqBound n)
  obtain ⟨ρ, hρ, σ, hσ, Kp, hpLip, hgap, ⟨Dp, hpder⟩, hpK, hboundary⟩ :=
    exists_compact_probe_circle_recovery_data g ι hι hP hPc ψ hO hleft
      uX V q huLip (fun n => ⟨Lq n, hqLip n⟩) hr hrR hV hVO hVK huae hqae'
      (fun n => add_le_add (henergy n) (hqAnn n))
  let p : ℕ → ℂ → EuclideanSpace ℝ (Fin m) := fun n z => P (ι (uX (σ n) z))
  have hboundary' : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) ρ,
      ψ (p n z) = diskExtension (u (σ n)) (b + z) := by
    filter_upwards [hboundary] with n hn z hz
    exact (hn z hz).trans (huX (σ n) z)
  have hminσ := hmin.comp hσ.tendsto_atTop
  obtain ⟨ε₀, hε₀, hcompare⟩ := exists_local_chart_comparison_error_of_minimizing_sequence
    g hU hψ hK hKconv hKU (u ∘ σ) (fun n => hu (σ n)) hminσ
    p (q ∘ σ) Kp (Lq ∘ σ) hpLip (fun n => hqLip (σ n))
    (hr.trans_le hρ.1) (by linarith [hρ.2]) hgap hpder hpK
    (fun n z _ => hqK (σ n) z) hboundary'
  let J : ℝ := (1 / 2 : ℝ) * (∑ j : Fin 2,
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ,
      pullbackMetricCoefficients g ψ (f x)
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)))
  let energy (n : ℕ) : ℝ := ∫ z in closedBall (0 : ℂ) ρ,
    (pullbackMetricCoefficients g ψ (q (σ n) z)
        (fderiv ℝ (q (σ n)) z 1) (fderiv ℝ (q (σ n)) z 1) +
      pullbackMetricCoefficients g ψ (q (σ n) z)
        (fderiv ℝ (q (σ n)) z Complex.I) (fderiv ℝ (q (σ n)) z Complex.I)) / 2
  have hA : ContinuousOn (pullbackMetricCoefficients g ψ) K :=
    (contDiffOn_pullback_metric_coefficients g hU hψ).continuousOn.mono hKU
  have hE : Tendsto energy atTop (𝓝 J) :=
    (hqEnergy ρ hρ.2 (pullbackMetricCoefficients g ψ) hA).comp hσ.tendsto_atTop
  let ε (n : ℕ) := energy n - J + ε₀ n
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, sub_self, zero_add] using (hE.sub_const J).add hε₀
  refine ⟨ρ, hρ, σ, hσ, ε, hε, ?_⟩
  filter_upwards [hcompare] with n hn
  change (∫ z in closedBall b ρ, diskMapEnergyDensity g (diskExtension (u (σ n))) z) ≤
    energy n + ε₀ n at hn
  change (∫ z in closedBall b ρ, diskMapEnergyDensity g (diskExtension (u (σ n))) z) ≤ J + ε n
  dsimp only [ε]
  linarith

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartMinimality.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [PseudoMetricSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem local_chart_energy_le_of_memW01p_sub
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hιcont : Continuous ι)
    (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (χ ρ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Φ.target)
    (hρsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρle : ∀ p, ρ p ≤ 1)
    (hρsupport : tsupport ρ ⊆ interior {p | χ p = 1} ∩ Φ.target)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) (v : ℂ → M)
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (hw : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm x))) i) (ball 0 1))
    (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hbR : ‖b‖ + R < 1)
    (hρone : ∀ x ∈ ball b R, ρ (v (Complex.orthonormalBasisOneI.repr.symm x)) = 1)
    (uX : ℕ → ℂ → X) (V : ℂ → X)
    (huX : ∀ n z, ι (uX n z) = diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm b + z))
    (hVeq : ∀ z, ι (V z) = v (Complex.orthonormalBasisOneI.repr.symm b + z))
    (huLip : ∀ n, ∃ C : ℝ≥0, LipschitzWith C (uX n))
    (hV : ContinuousOn V (ball (0 : ℂ) R))
    (huV : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R),
      Tendsto (fun n => uX n z) atTop (𝓝 (V z)))
    {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsCompact K) (hKconv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ K)
    (hKsource : MapsTo L.symm K Φ.source)
    (hzK : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm (b + x)))) ∈ interior K)
    (hz : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm (b + x)))) i) (ball 0 R))
    {s : ℝ} (hs : 0 < s) (hsR : s < R)
    (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball 0 s))
    (hqz : ∀ i, DeGiorgi.MemW01p 2 (fun x => q x i -
      L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm (b + x)))) i) (ball 0 s))
    (hqK : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) s), q x ∈ K) :
    let ψ := fun p => Φ (L.symm p)
    let z := fun x => L (Φ.symm (v (Complex.orthonormalBasisOneI.repr.symm (b + x))))
    (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
      pullbackMetricCoefficients g ψ (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
        pullbackMetricCoefficients g ψ (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let ψ := fun p => Φ (L.symm p)
  let z := fun x => L (Φ.symm (v (e (b + x))))
  let P : M → EuclideanSpace ℝ (Fin m) := fun p => L (χ p • Φ.symm p)
  let U := L.symm ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage L.symm.continuous
  have hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ ψ U :=
    Φ.contMDiffOn_toFun.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hPsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 P := by
    have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p => χ p • Φ.symm p) := by
      refine contMDiff_of_tsupport fun p hp => ?_
      have hpt := hχsupport (tsupport_smul_subset_left χ (fun p => Φ.symm p) hp)
      exact hχ.contMDiffAt.smul
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hpt))
    exact L.toContinuousLinearMap.contMDiff.comp (hF.of_le (by simp))
  have hPc : HasCompactSupport P :=
    (hχc.mono (Function.support_smul_subset_left χ (fun p => Φ.symm p))).comp_left L.map_zero
  have hzKae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) R), z x ∈ K := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact interior_subset (hzK x hx)
  obtain ⟨f, hf, hfq, hfz, hfK, hgradfq⟩ :=
    exists_weak_extension_mem_set_of_memW01p_sub isOpen_ball isOpen_ball
      (ball_subset_ball hsR.le) hz hq hqz hzKae hqK
  obtain ⟨r, hsr, hrR⟩ := exists_between hsR
  obtain ⟨R₁, hrR₁, hR₁R⟩ := exists_between hrR
  have hr : 0 < r := hs.trans hsr
  let S := {y : ℂ | ‖y‖ ∈ Icc r R₁}
  have hS : S ⊆ ball (0 : ℂ) R := fun y hy =>
    mem_ball_zero_iff.mpr (hy.2.trans_lt hR₁R)
  have hplane (y : ℂ) (hy : y ∈ ball (0 : ℂ) R) :
      b + e.symm y ∈ ball b R := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, e.symm.norm_map,
      dist_zero_right, sub_zero] using hy
  have hone (y : ℂ) (hy : y ∈ ball (0 : ℂ) R) :
      ι (V y) ∈ interior {p | χ p = 1} ∩ Φ.target := by
    have he : e (b + e.symm y) = e b + y := by rw [map_add, e.apply_symm_apply]
    have h1raw : ρ (v (e (b + e.symm y))) = 1 := hρone _ (hplane y hy)
    rw [he] at h1raw
    have h1 : ρ (ι (V y)) = 1 := (congrArg ρ (hVeq y)).trans h1raw
    have hne : ρ (ι (V y)) ≠ 0 := by rw [h1]; exact one_ne_zero
    exact hρsupport (subset_tsupport _ hne)
  let O := ι ⁻¹' (interior {p | χ p = 1} ∩ Φ.target)
  have hO : IsOpen O := (isOpen_interior.inter Φ.open_target).preimage hιcont
  have hleft (x : X) (hx : x ∈ O) : ψ (P (ι x)) = ι x := by
    have h1 : χ (ι x) = 1 := (interior_subset (s := {p : M | χ p = 1})) hx.1
    change Φ (L.symm (L (χ (ι x) • Φ.symm (ι x)))) = ι x
    rw [L.symm_apply_apply, h1, one_smul]
    exact Φ.toOpenPartialHomeomorph.right_inv hx.2
  have hcoords (y : ℂ) (hy : y ∈ ball (0 : ℂ) R) : P (ι (V y)) = z (e.symm y) := by
    have h1 : χ (ι (V y)) = 1 :=
      (interior_subset (s := {p : M | χ p = 1})) (hone y hy).1
    change L (χ (ι (V y)) • Φ.symm (ι (V y))) = z (e.symm y)
    rw [h1, one_smul]
    change L (Φ.symm (ι (V y))) = L (Φ.symm (v (e (b + e.symm y))))
    rw [hVeq y, map_add, e.apply_symm_apply]
  have hfCollar (y : ℂ) (hy : y ∈ S) : f (e.symm y) = P (ι (V y)) := by
    rw [hfz (by
      change e.symm y ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) s
      simp only [mem_ball_zero_iff, e.symm.norm_map, not_lt]
      exact hsr.le.trans hy.1), hcoords y (hS hy)]
  obtain ⟨A, hA⟩ := hmin.isBoundedUnder_le.bddAbove_range
  have henergy (n : ℕ) : riemannianDiskEnergy g (u n) ≤ A := hA (mem_range_self n)
  have htranslated (n : ℕ) : (∫ y in S, diskMapEnergyDensity g (ι ∘ uX n) y) ≤ A := by
    have heq : (ι ∘ uX n) = fun y => diskExtension (u n) (e b + y) := funext (huX n)
    rw [heq]
    obtain ⟨C, hC⟩ := (hu n).2
    exact (integral_disk_energy_comp_add_le g (u n) hC
      (by simpa only [e.norm_map] using hbR) (hS.trans ball_subset_closedBall)).trans (henergy n)
  obtain ⟨ρ₀, hρ₀, σ, hσ, ε, hε, hcompare⟩ :=
    exists_original_energy_comparison_of_sobolev_collar_competitor g ι hι hPsmooth hPc
      hU hψ hK hKconv h0 hKsource hO hleft u hu hmin uX V (e b) huX huLip
      hr hrR₁ (by rw [e.norm_map]; linarith) (hV.mono hS) (fun y hy => hone y (hS hy))
      (fun y hy => by
        change P (ι (V y)) ∈ interior K
        rw [hcoords y (hS hy)]
        exact hzK _ (by simpa only [mem_ball_zero_iff, e.symm.norm_map] using hS hy))
      (ae_restrict_of_ae_restrict_of_subset hS huV) htranslated isOpen_ball hf hfK
      (closedBall_subset_ball hR₁R) hfCollar
  have hρpos : 0 < ρ₀ := hr.trans_le hρ₀.1
  have hρR : ρ₀ ≤ R := hρ₀.2.trans hR₁R.le
  have hAcont : ContinuousOn (pullbackMetricCoefficients g ψ) K :=
    (contDiffOn_pullback_metric_coefficients g hU hψ).continuousOn.mono hKsource
  have hls := translated_chart_energy_le_liminf_disk_energy g L Φ χ ρ hχ hχc hχsupport
    hρsmooth hρc hρnonneg hρle hρsupport (u ∘ σ) v (fun n => (hu (σ n)).2)
    (hae.mono fun y hy => hy.comp hσ.tendsto_atTop) (fun n => henergy (σ n)) hw b hbR
    hρone hz hρpos hρR
  let J := (1 / 2 : ℝ) * (∑ j : Fin 2,
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀,
      pullbackMetricCoefficients g ψ (f x)
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)))
  have hupper : Tendsto (fun n => J + ε n) atTop (𝓝 J) := by
    simpa only [add_zero] using hε.const_add J
  have hrawlo : IsBoundedUnder (· ≥ ·) atTop (fun n =>
      ∫ y in ball (e b) ρ₀, diskMapEnergyDensity g (diskExtension (u (σ n))) y) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ ∫ y in ball (e b) ρ₀,
      diskMapEnergyDensity g (diskExtension (u (σ n))) y
    exact Eventually.of_forall fun n => integral_nonneg fun y =>
      div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
        (by norm_num)
  have hrawle : ∀ᶠ n in atTop,
      (∫ y in ball (e b) ρ₀, diskMapEnergyDensity g (diskExtension (u (σ n))) y) ≤ J + ε n := by
    filter_upwards [hcompare] with n hn
    obtain ⟨C, hC⟩ := (hu (σ n)).2
    let : IsFiniteMeasure (volume.restrict (closedBall (e b) ρ₀)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (e b) ρ₀).measure_ne_top
    have hi := integrableOn_diskMapEnergyDensity_of_lipschitz g
      (diskExtension_riemannian_lipschitz g hC) (closedBall (e b) ρ₀) (μ := volume)
    exact (setIntegral_mono_set hi (Eventually.of_forall fun y =>
      div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
        (by norm_num)) (Eventually.of_forall ball_subset_closedBall)).trans hn
  have hclosed := hls.trans ((liminf_le_liminf hrawle hrawlo
    hupper.isCoboundedUnder_ge).trans_eq hupper.liminf_eq)
  have hrestrict : volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) =
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) := by
    have hh := Measure.restrict_eq_self_of_ae_mem
      (ae_mem_ball_of_measure_sphere_eq_zero (Measure.addHaar_sphere volume
        (0 : EuclideanSpace ℝ (Fin 2)) ρ₀))
    rwa [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr ball_subset_closedBall] at hh
  have hleball : (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ₀,
      pullbackMetricCoefficients g ψ (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) ρ₀,
        pullbackMetricCoefficients g ψ (f x)
          (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) := by
    simpa only [J, ← hrestrict] using hclosed
  have hfg : z =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin 2)) ρ₀ \ closedBall 0 s)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_closedBall)] with x hx
    exact (hfz (notMem_subset ball_subset_closedBall hx.2)).symm
  have hle := quadratic_weakGrad_energy_le_on_ball_of_ae_eq_on_annulus hz hf hK hzKae hfK
    (pullbackMetricCoefficients g ψ) hAcont (hsr.le.trans hρ₀.1)
    (ball_subset_ball hρR) hfg hleball
  have hqeq : (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
      pullbackMetricCoefficients g ψ (f x)
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
        pullbackMetricCoefficients g ψ (q x)
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_all_iff.mpr hgradfq] with x hx hgrad
    have hG : (WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 (fun i => (hq i).weakGrad x j) := by
      ext i
      exact congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y j) (hgrad i)
    rw [hfq hx, hG]
  rw [hqeq] at hle
  exact hle

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [PseudoMetricSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_local_chart_minimality_in_centered_chart
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hιcont : Continuous ι)
    (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (uX : ℕ → ℂ → X) (V : ℂ → X)
    (huX : ∀ n y, ι (uX n y) = diskExtension (u n) y)
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (huV : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => uX n y) atTop (𝓝 (V y)))
    (b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ < 1)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (hΦsource : (0 : E) ∈ Φ.source)
    (hΦcenter : Φ 0 = ι (V (Complex.orthonormalBasisOneI.repr.symm b))) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ‖b‖ + R < 1 ∧
        MapsTo L.symm (closedBall (0 : EuclideanSpace ℝ (Fin m)) a) Φ.source ∧
        let ψ := fun p => Φ (L.symm p)
        let z := fun x => L (Φ.symm (ι (V (e (b + x)))))
        MapsTo z (ball (0 : EuclideanSpace ℝ (Fin 2)) R) (ball 0 a) ∧
        ∃ hz : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball 0 R),
          ∀ (s : ℝ), 0 < s → s < R →
            ∀ (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
              (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball 0 s)),
              (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball 0 s)) →
              (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) s),
                q x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) a) →
              (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
                pullbackMetricCoefficients g ψ (z x)
                  (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
                  (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
                (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
                  pullbackMetricCoefficients g ψ (q x)
                    (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
                    (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let v : ℂ → M := ι ∘ V
  have hv : ContinuousOn v (ball (0 : ℂ) 1) := hιcont.comp_continuousOn hV
  have hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (v y)) := by
    filter_upwards [huV] with y hy
    have h : Tendsto (fun n => ι (uX n y)) atTop (𝓝 (ι (V y))) :=
      (hιcont.tendsto (V y)).comp hy
    simpa only [huX, v, Function.comp_apply] using h
  obtain ⟨A, hA⟩ := hmin.isBoundedUnder_le.bddAbove_range
  have henergy (n : ℕ) : riemannianDiskEnergy g (u n) ≤ A := hA (mem_range_self n)
  obtain ⟨χ, ρ, hχsupport, hρsupport, hw, a, R, ha, hR, hbR, hKsource, hρone, hzball⟩ :=
    exists_centered_chart_cutoffs_of_continuous_ae_limit g L Φ hΦsource
      u v (fun n => (hu n).2) hae henergy hv b hb hΦcenter
  have hρone' (x) (hx : x ∈ ball b R) : ρ (v (e x)) = 1 :=
    hρone (ball_subset_closedBall hx)
  have hχone (x) (hx : x ∈ ball b R) : χ (v (e x)) = 1 := by
    have hne : ρ (v (e x)) ≠ 0 := by rw [hρone' x hx]; exact one_ne_zero
    exact (interior_subset (s := {p : M | χ p = 1})) (hρsupport (subset_tsupport _ hne)).1
  have hball : ball b R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
    exact mem_ball_zero_iff.mpr (by have hd := mem_ball.mp hx; linarith)
  have heq : EqOn (fun x => L (χ (v (e x)) • Φ.symm (v (e x))))
      (fun x => L (Φ.symm (v (e x)))) (ball b R) := by
    intro x hx
    change L (χ (v (e x)) • Φ.symm (v (e x))) = L (Φ.symm (v (e x)))
    rw [hχone x hx, one_smul]
  obtain ⟨hz, _⟩ := exists_translated_memW1pWitness_of_eqOn hw hball heq
  let z := fun x => L (Φ.symm (v (e (b + x))))
  have hzK (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R) : z x ∈ ball 0 a := by
    apply hzball
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx
  let UX : ℕ → ℂ → X := fun n y => uX n (e b + y)
  let VX : ℂ → X := fun y => V (e b + y)
  have hmap : MapsTo (fun y : ℂ => e b + y) (ball (0 : ℂ) R) (ball (0 : ℂ) 1) := by
    intro y hy
    have hyn := mem_ball_zero_iff.mp hy
    exact mem_ball_zero_iff.mpr ((norm_add_le (e b) y).trans_lt (by rw [e.norm_map]; linarith))
  have hVX : ContinuousOn VX (ball (0 : ℂ) R) :=
    hV.comp (continuous_const.add continuous_id).continuousOn hmap
  have hUXLip (n : ℕ) : ∃ C : ℝ≥0, LipschitzWith C (UX n) := by
    obtain ⟨C, hC⟩ := (hu n).2
    refine ⟨C, fun y y' => ?_⟩
    rw [hι, huX, huX]
    exact (diskExtension_riemannian_lipschitz g hC (e b + y) (e b + y')).trans_eq (by
      rw [edist_add_left])
  have hUXae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) R),
      Tendsto (fun n => UX n y) atTop (𝓝 (VX y)) := by
    have hm := (measurePreserving_add_left (volume : Measure ℂ) (e b)).quasiMeasurePreserving
    exact (hm.restrict hmap).ae huV
  refine ⟨a, R, ha, hR, hbR, hKsource, hzK, hz, ?_⟩
  intro s hs hsR q hq hqz hqK
  exact local_chart_energy_le_of_memW01p_sub g ι hιcont hι L Φ χ ρ
    χ.contMDiff χ.hasCompactSupport hχsupport ρ.contMDiff ρ.hasCompactSupport
    (fun _ => ρ.nonneg) (fun _ => ρ.le_one) hρsupport γ u v hu hmin hae hw b hbR
    hρone' UX VX (fun n y => huX n (e b + y)) (fun _ => rfl) hUXLip hVX hUXae
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) a) (convex_closedBall 0 a)
    (mem_closedBall_self ha.le) hKsource
    (fun x hx => (interior_maximal ball_subset_closedBall isOpen_ball) (hzK x hx))
    hz hs hsR q hq hqz hqK

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_local_chart_minimality_in_centered_chart_of_component_limit
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M)))
    (b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ < 1)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (hΦsource : (0 : E) ∈ Φ.source)
    (hΦcenter : Φ 0 = (V (Complex.orthonormalBasisOneI.repr.symm b) : M)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ‖b‖ + R < 1 ∧
        MapsTo L.symm (closedBall (0 : EuclideanSpace ℝ (Fin m)) a) Φ.source ∧
        let ψ := fun p => Φ (L.symm p)
        let z := fun x => L (Φ.symm (V (e (b + x)) : M))
        MapsTo z (ball (0 : EuclideanSpace ℝ (Fin 2)) R) (ball 0 a) ∧
        ∃ hz : ∀ i : Fin m, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball 0 R),
          ∀ (s : ℝ), 0 < s → s < R →
            ∀ (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
              (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball 0 s)),
              (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball 0 s)) →
              (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) s),
                q x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) a) →
              (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
                pullbackMetricCoefficients g ψ (z x)
                  (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
                  (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
                (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) s,
                  pullbackMetricCoefficients g ψ (q x)
                    (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
                    (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) := by
  classical
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  let : IsManifold 𝓘(ℝ, E) 1 C := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) := ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : EMetricSpace C := eC
  let mC : MetricSpace C := EMetricSpace.toMetricSpace
    (fun x y : C => DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y)
  let : MetricSpace C := mC
  have hdist (x y : C) : edist x y = riemannianEDistOf g (x : M) (y : M) :=
    Metric.edistOf_restrictOpen_connCompOpen g (γ 0) x y
  have htrace (n : ℕ) : ∃ τ : C(loopCircle, loopCircle), diskTrace (u n) = γ.comp τ := by
    obtain ⟨τ, _, hτ⟩ := (hu n).1
    exact ⟨τ, hτ⟩
  choose τ hτ using htrace
  let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (τ n) (u n) (hτ n)
  let uX : ℕ → ℂ → C := fun n => diskExtension (uC n)
  have hUX (n : ℕ) (y : ℂ) : (uX n y : M) = diskExtension (u n) y := rfl
  have huV : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => uX n y) atTop (𝓝 (V y)) := by
    filter_upwards [hae] with y hy
    apply tendsto_subtype_rng.mpr
    exact hy
  exact exists_local_chart_minimality_in_centered_chart
    g (Subtype.val : C → M) continuous_subtype_val hdist L γ u hu hmin uX V hUX hV huV b hb
    Φ hΦsource hΦcenter

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartMinimality.lean ======
