-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Identification.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetDifferential.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/OpenTarget.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartDensity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ComponentCompactness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Manifold.ChartEnergy.Density
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.Geometry.Connection.OpenTarget
import Submission.DG.Geometry.Measure.Area.OpenTarget
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Analysis.Integration.Measure.EuclideanPlane
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MetricTargetCompactness
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ChartLowerSemicontinuity
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Normalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Identification.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {d m : ℕ}

theorem weakChartEnergyDensity_ae_eq_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : M → ℝ)
    {O : Set M} (hO : IsOpen O) (hOT : O ⊆ Φ.target) (hχ : ∀ p ∈ O, χ p = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v U : EuclideanSpace ℝ (Fin d) → M}
    (hU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I 1 U Ω)
    (hvU : v =ᵐ[volume.restrict Ω] U)
    (hw : ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ (v x) • Φ.symm (v x)) k) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, U x ∈ O →
      weakChartEnergyDensity g L Φ χ v hw x =
        (1 / 2 : ℝ) * ∑ j : Fin d, g.inner (U x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1)) := by
  let S := Ω ∩ U ⁻¹' O
  have hS : IsOpen S := hU.continuousOn.isOpen_inter_preimage hΩ hO
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun x => L (Φ.symm (U x))
  have hX : ContDiffOn ℝ 1 X S :=
    L.contDiff.comp_contDiffOn
      (((Φ.contMDiffOn_invFun.of_le (by simp)).comp
        (hU.mono inter_subset_left) (fun _ hx => hOT hx.2)).contDiffOn)
  have heq (k : Fin m) :
      (fun x => L (χ (v x) • Φ.symm (v x)) k) =ᵐ[volume.restrict S]
        (fun x => X x k) := by
    filter_upwards [hvU.filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left)),
      ae_restrict_mem hS.measurableSet] with x hx hxS
    rw [hx, hχ _ hxS.2, one_smul]
  let hs (k : Fin m) : DeGiorgi.MemW1pWitness 2 (fun x => X x k) S :=
    ((hw k).restrict hS inter_subset_left).congr (heq k)
  have hgrad (k : Fin m) := (hs k).weakGrad_ae_eq_smoothGradField (by norm_num) hS
    ((contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hX)
  have hlocal : ∀ᵐ x ∂volume.restrict S,
      weakChartEnergyDensity g L Φ χ v hw x =
        (1 / 2 : ℝ) * ∑ j : Fin d, g.inner (U x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1)) := by
    filter_upwards [ae_all_iff.mpr hgrad, ae_restrict_mem hS.measurableSet,
      hvU.filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left))]
      with x hx hxS hvx
    have hdX : DifferentiableAt ℝ X x :=
      (hX.contDiffAt (hS.mem_nhds hxS)).differentiableAt one_ne_zero
    have hdU : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x :=
      (hU.contMDiffAt (hΩ.mem_nhds hxS.1)).mdifferentiableAt one_ne_zero
    have hcoord : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E)
        (Φ.symm ∘ U) x :=
      ((Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds (hOT hxS.2))).mdifferentiableAt (by simp)).comp x hdU
    have hcols (j : Fin d) :
        WithLp.toLp 2 (fun k => (hw k).weakGrad x j) =
          fderiv ℝ X x (EuclideanSpace.single j 1) := by
      ext k
      have hh := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hdX.hasFDerivAt
      change (hs k).weakGrad x j = (fderiv ℝ X x (EuclideanSpace.single j 1)) k
      rw [hx k]
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ X) x
        (EuclideanSpace.single j 1) = _
      rw [hh.fderiv]
      rfl
    have hL (j : Fin d) :
        L.symm (WithLp.toLp 2 (fun k => (hw k).weakGrad x j)) =
          fderiv ℝ (Φ.symm ∘ U) x (EuclideanSpace.single j 1) := by
      rw [hcols]
      have hh := L.hasFDerivAt.comp x hcoord.differentiableAt.hasFDerivAt
      change L.symm (fderiv ℝ (L ∘ (Φ.symm ∘ U)) x (EuclideanSpace.single j 1)) = _
      rw [hh.fderiv]
      exact L.symm_apply_apply _
    unfold weakChartEnergyDensity
    rw [hvx]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hL j]
    exact pullbackMetricCoefficients_fderiv_symm g Φ hdU (hOT hxS.2) _ _
  rw [ae_restrict_iff' hΩ.measurableSet]
  have hh := (ae_restrict_iff' hS.measurableSet).mp hlocal
  filter_upwards [hh] with x hx hxΩ hxO
  exact hx ⟨hxΩ, hxO⟩

theorem chartPartitionEnergyDensity_ae_eq_of_contMDiffOn
    {ι : Type*} [Countable ι]
    (g : SmoothRiemannianMetric I M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {v U : EuclideanSpace ℝ (Fin d) → M}
    (hU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I 1 U Ω)
    (hvU : v =ᵐ[volume.restrict Ω] U)
    (hw : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) Ω) :
    chartPartitionEnergyDensity g L Φ χ ρ v hw =ᵐ[volume.restrict Ω]
      (fun x => (1 / 2 : ℝ) * ∑ j : Fin d, g.inner (U x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I U x (EuclideanSpace.single j 1))) := by
  have hi (i : ι) := weakChartEnergyDensity_ae_eq_of_contMDiffOn g L (Φ i) (χ i)
    (O := interior {p | χ i p = 1} ∩ (Φ i).target)
    (isOpen_interior.inter (Φ i).open_target) inter_subset_right
    (fun p hp => (interior_subset : interior {p : M | χ i p = 1} ⊆ _) hp.1)
    hΩ hU hvU (hw i)
  filter_upwards [ae_all_iff.mpr hi, hvU] with x hx hvx
  apply ρ.tsum_mul_eq_of_eq_on_support
  intro i hix
  apply hx i
  rw [← hvx]
  exact hρ i (subset_closure hix)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/ChartEnergy/Identification.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetDifferential.lean ======
section









open Bundle Manifold DifferentialGeometry Set
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskMapPartial_open_inclusion (N : TopologicalSpace.Opens M)
    (U : ℂ → N) (z v : ℂ) :
    diskMapPartial (E := E) (Subtype.val ∘ U) z v = diskMapPartial (E := E) U z v := by
  unfold diskMapPartial
  have h := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) N U z
  exact DFunLike.congr_fun h v


theorem diskMapConformalAt_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (U : ℂ → N) (z : ℂ) :
    DiskMapConformalAt (g.restrictOpen N) U z ↔
      DiskMapConformalAt g (Subtype.val ∘ U) z := by
  unfold DiskMapConformalAt
  simp only [diskMapPartial_open_inclusion, SmoothRiemannianMetric.restrictOpen_inner]
  rfl


theorem diskMapEnergyDensity_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (U : ℂ → N) (z : ℂ) :
    diskMapEnergyDensity (g.restrictOpen N) U z =
      diskMapEnergyDensity g (Subtype.val ∘ U) z := by
  unfold diskMapEnergyDensity
  simp only [diskMapPartial_open_inclusion, SmoothRiemannianMetric.restrictOpen_inner]
  rfl



theorem diskMapCovariantPartial_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (U : ℂ → N) (z v w : ℂ)
    (hU : ContinuousAt U z) :
    diskMapCovariantPartial (g.restrictOpen N) U z v w =
      diskMapCovariantPartial g (Subtype.val ∘ U) z v w := by
  have hc : ContinuousAt (fun t : ℝ => U (z + t • v)) 0 := by
    exact hU.comp_of_eq
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)) (by simp)
  unfold diskMapCovariantPartial
  simp only [diskMapPartial_open_inclusion]
  exact covDerivAlong_restrictOpen g N _ _ 0 hc



theorem diskMapTension_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (U : ℂ → N) (z : ℂ)
    (hU : ContinuousAt U z) :
    diskMapTension (g.restrictOpen N) U z = diskMapTension g (Subtype.val ∘ U) z := by
  unfold diskMapTension
  rw [diskMapCovariantPartial_restrictOpen g N U z 1 1 hU,
    diskMapCovariantPartial_restrictOpen g N U z Complex.I Complex.I hU]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskSmoothUpToBoundary_open_inclusion_iff (N : TopologicalSpace.Opens M)
    (u : C(closedDisk, N)) :
    DiskSmoothUpToBoundary (E := E) ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, M)).comp u) ↔
      DiskSmoothUpToBoundary (E := E) u := by
  change (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (Subtype.val ∘ diskExtension u)
      (Metric.closedBall 0 1) z) ↔ _
  simp only [contMDiffWithinAt_subtypeVal_comp_iff]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskSmoothInterior_open_inclusion_iff (N : TopologicalSpace.Opens M)
    (u : C(closedDisk, N)) :
    DiskSmoothInterior (E := E) ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, M)).comp u) ↔
      DiskSmoothInterior (E := E) u := by
  change (∀ z ∈ Metric.ball (0 : ℂ) 1,
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (Subtype.val ∘ diskExtension u)
      (Metric.ball 0 1) z) ↔ _
  simp only [contMDiffWithinAt_subtypeVal_comp_iff]
  rfl

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetDifferential.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/OpenTarget.lean ======
section


section

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianDiskEnergy_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (q : closedDisk → N) :
    riemannianDiskEnergy (g.restrictOpen N) q =
      riemannianDiskEnergy g (Subtype.val ∘ q) := by
  unfold riemannianDiskEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => diskMapEnergyDensity_restrictOpen g N _ z

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/OpenTarget.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartDensity.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {m : ℕ} {ι : Type*} [Countable ι]

theorem integrable_diskMapEnergyDensity_and_energy_eq_chartPartitionEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (χ : ι → M → ℝ)
    (ρ : PartitionOfUnity ι M univ)
    (hρ : ∀ i, tsupport (ρ i : M → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    (v : EuclideanSpace ℝ (Fin 2) → M)
    (hw : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v x) • (Φ i).symm (v x)) k) (Metric.ball 0 1))
    (q : C(closedDisk, M))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball 0 1))
    (hvq : v =ᵐ[volume.restrict (Metric.ball 0 1)]
      (diskExtension q ∘ Complex.orthonormalBasisOneI.repr.symm))
    (hD : Integrable (chartPartitionEnergyDensity g L Φ χ ρ v hw)
      (volume.restrict (Metric.ball 0 1))) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension q))
        (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g q =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          chartPartitionEnergyDensity g L Φ χ ρ v hw x := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let U : EuclideanSpace ℝ (Fin 2) → M := diskExtension q ∘ e
  let D := chartPartitionEnergyDensity g L Φ χ ρ v hw
  have heBall {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 1) :
      e x ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hx
  have hU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) 1 U
      (Metric.ball 0 1) :=
    hq.comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn (fun _ hx => heBall hx)
  have hident := chartPartitionEnergyDensity_ae_eq_of_contMDiffOn
    g L Φ χ ρ hρ Metric.isOpen_ball hU hvq hw
  have hactual : D =ᵐ[volume.restrict (Metric.ball 0 1)]
      (fun x => diskMapEnergyDensity g (diskExtension q) (e x)) := by
    filter_upwards [hident, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
    dsimp only [D]
    rw [hx]
    have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (e x) :=
      (hq.contMDiffAt (Metric.isOpen_ball.mem_nhds (heBall hxB))).mdifferentiableAt one_ne_zero
    have hd := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) x hqd e.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, e.hasFDerivAt.fderiv] at hd
    have hdj (j : Fin 2) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) U x
          (EuclideanSpace.single j 1) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (e x)
          (e (EuclideanSpace.single j 1)) :=
      congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
        A (EuclideanSpace.single j 1)) hd
    have h0 : e (EuclideanSpace.single 0 (1 : ℝ)) = (1 : ℂ) := by simp [e]
    have h1 : e (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I := by simp [e]
    simp only [Fin.sum_univ_two, hdj, h0, h1, diskMapEnergyDensity, diskMapPartial, U,
      Function.comp_apply]
    ring
  have hepre : e ⁻¹' Metric.ball (0 : ℂ) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hemp : MeasurePreserving e
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hh := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : ℂ) 1)
      Metric.isOpen_ball.measurableSet
    rwa [hepre] at hh
  have hcomp : Integrable (fun x => diskMapEnergyDensity g (diskExtension q) (e x))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := hD.congr hactual
  have hi : Integrable (diskMapEnergyDensity g (diskExtension q))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (hemp.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding).mp hcomp
  have hball := Analysis.Sobolev.Euclidean.restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)
  refine ⟨by simpa only [IntegrableOn, ← hball] using hi, ?_⟩
  change (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension q) z) = _
  rw [← hball, integral_congr_ae hactual]
  exact (hemp.integral_comp e.toMeasurableEquiv.measurableEmbedding _).symm

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {m : ℕ} {ι : Type*} [Countable ι]

theorem integrable_diskMapEnergyDensity_and_energy_eq_chartPartitionEnergyDensity_of_ae_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N]
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E N ∞) (χ : ι → N → ℝ)
    (ρ : PartitionOfUnity ι N univ)
    (hρ : ∀ i, tsupport (ρ i : N → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    (v : ℂ → N)
    (hw : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        (Φ i).symm (v (Complex.orthonormalBasisOneI.repr.symm x))) k) (Metric.ball 0 1))
    (q : C(closedDisk, N))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball 0 1))
    (hvq : v =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] diskExtension q)
    (hD : Integrable (chartPartitionEnergyDensity (g.restrictOpen N) L Φ χ ρ
      (v ∘ Complex.orthonormalBasisOneI.repr.symm) hw)
      (volume.restrict (Metric.ball 0 1))) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension (Subtype.val ∘ q)))
        (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g (Subtype.val ∘ q) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          chartPartitionEnergyDensity (g.restrictOpen N) L Φ χ ρ
            (v ∘ Complex.orthonormalBasisOneI.repr.symm) hw x := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hepre : e ⁻¹' Metric.ball (0 : ℂ) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hemp : MeasurePreserving e
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hh := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : ℂ) 1)
      Metric.isOpen_ball.measurableSet
    rwa [hepre] at hh
  have hvqe : v ∘ e =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      diskExtension q ∘ e := hemp.quasiMeasurePreserving.ae_eq_comp hvq
  obtain ⟨henergy, heq⟩ :=
    integrable_diskMapEnergyDensity_and_energy_eq_chartPartitionEnergyDensity
      (g.restrictOpen N) L Φ χ ρ hρ (v ∘ e) hw q hq hvqe hD
  have hdensity : diskMapEnergyDensity (g.restrictOpen N) (diskExtension q) =
      diskMapEnergyDensity g (diskExtension (Subtype.val ∘ q)) := by
    funext z
    exact diskMapEnergyDensity_restrictOpen g N _ z
  refine ⟨by rwa [hdensity] at henergy, ?_⟩
  rw [← riemannianDiskEnergy_restrictOpen g N q]
  exact heq

theorem riemannianDiskEnergy_le_inf_of_component_chartPartitionEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N]
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E N ∞) (χ : ι → N → ℝ)
    (ρ : PartitionOfUnity ι N univ)
    (hρ : ∀ i, tsupport (ρ i : N → ℝ) ⊆ interior {p | χ i p = 1} ∩ (Φ i).target)
    (v : ℂ → N)
    (hw : ∀ i, ∀ k : Fin m, DeGiorgi.MemW1pWitness 2
      (fun x => L (χ i (v (Complex.orthonormalBasisOneI.repr.symm x)) •
        (Φ i).symm (v (Complex.orthonormalBasisOneI.repr.symm x))) k) (Metric.ball 0 1))
    (q : C(closedDisk, N))
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball 0 1))
    (hvq : v =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] diskExtension q)
    (hD : Integrable (chartPartitionEnergyDensity (g.restrictOpen N) L Φ χ ρ
      (v ∘ Complex.orthonormalBasisOneI.repr.symm) hw)
      (volume.restrict (Metric.ball 0 1)))
    (γ : freeLoop M)
    (hbound : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      chartPartitionEnergyDensity (g.restrictOpen N) L Φ χ ρ
        (v ∘ Complex.orthonormalBasisOneI.repr.symm) hw x) ≤
      sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ)) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension (Subtype.val ∘ q)))
        (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g (Subtype.val ∘ q) ≤
        sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
          weaklyMonotoneDiskCompetitors g γ) := by
  obtain ⟨hi, heq⟩ :=
    integrable_diskMapEnergyDensity_and_energy_eq_chartPartitionEnergyDensity_of_ae_eq
      g N L Φ χ ρ hρ v hw q hq hvq hD
  exact ⟨hi, heq.le.trans hbound⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ComponentCompactness.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_component_ae_limit_chart_energy_density_le
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) (τ : ℕ → C(loopCircle, loopCircle))
    (htrace : ∀ n, diskTrace (u n) = γ.comp (τ n)) {b : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (henergyLim : Tendsto (fun n => ∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) atTop (𝓝 b)) :
    let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
    let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
    let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (τ n) (u n) (htrace n)
    let : MeasurableSpace C := borel C
    ∃ (φ : ℕ → ℕ) (v : ℂ → C), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
      (∀ n z, ((diskExtension (uC n) z : C) : M) = diskExtension (u n) z) ∧
      (∀ n z, diskMapEnergyDensity gC (diskExtension (uC n)) z =
        diskMapEnergyDensity g (diskExtension (u n)) z) ∧
      (∀ n, diskTrace (uC (φ n)) = (loopInComponent γ).comp (τ (φ n))) ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => diskExtension (uC (φ n)) z) atTop (𝓝 (v z))) ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => diskExtension (u (φ n)) z) atTop (𝓝 (v z : M))) ∧
      ∃ (ι : Type u), Countable ι ∧ ∃ (center : ι → C)
        (χ : ∀ i, SmoothBumpFunction 𝓘(ℝ, E) (center i))
        (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) C univ),
        (∀ i, HasCompactSupport (ρ i : C → ℝ)) ∧
        (∀ i, tsupport (ρ i : C → ℝ) ⊆
          interior {p | χ i p = 1} ∩ (extChartAt 𝓘(ℝ, E) (center i)).source) ∧
        let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E C ∞ :=
          (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
        let P (i : ι) (p : C) : EuclideanSpace ℝ (Fin m) := L (χ i p • (Φ i).symm p)
        let e := Complex.orthonormalBasisOneI.repr.symm
        ∃ hw : ∀ i, ∀ k : Fin m,
            DeGiorgi.MemW1pWitness 2 (fun x => P i (v (e x)) k) (ball 0 1),
          let D := chartPartitionEnergyDensity gC L Φ (fun i => χ i)
            ρ.toPartitionOfUnity (fun x => v (e x)) hw
          (∀ x, 0 ≤ D x) ∧ Integrable D (volume.restrict (ball 0 1)) ∧
            (∫ x in ball 0 1, D x) ≤ b := by
  classical
  obtain ⟨A, hA⟩ := henergyLim.isBoundedUnder_le.bddAbove_range
  have henergy (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A := hA (mem_range_self n)
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (τ n) (u n) (htrace n)
  let : MeasurableSpace C := borel C
  let : SigmaCompactSpace C := sigmaCompactSpace_connectedComponent_of_riemannianMetric g (γ 0)
  have hgC : RiemannianMetricComplete gC := hg.restrict_connectedComponent g (γ 0)
  have hUC (n : ℕ) (z : ℂ) : ((diskExtension (uC n) z : C) : M) = diskExtension (u n) z := rfl
  have hLipC (n : ℕ) : ∃ K : ℝ≥0, ∀ z w,
      riemannianEDistOf gC (uC n z) (uC n w) ≤ (K : ℝ≥0∞) * edist z w := by
    obtain ⟨K, hK⟩ := hLip n
    refine ⟨K, fun z w => ?_⟩
    rw [Metric.edistOf_restrictOpen_connCompOpen g (γ 0)]
    exact hK z w
  have htraceC (n : ℕ) : diskTrace (uC n) = (loopInComponent γ).comp (τ n) :=
    diskInLoopComponent_trace γ (τ n) (u n) (htrace n)
  have hEC (n : ℕ) (z : ℂ) : diskMapEnergyDensity gC (diskExtension (uC n)) z =
      diskMapEnergyDensity g (diskExtension (u n)) z :=
    diskMapEnergyDensity_restrictOpen g C (diskExtension (uC n)) z
  have hEInt (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity gC (diskExtension (uC n)) z) =
      ∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension (u n)) z :=
    integral_congr_ae (Eventually.of_forall (hEC n))
  have henergyC (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity gC (diskExtension (uC n)) z) ≤ A := by
    rw [hEInt n]
    exact henergy n
  obtain ⟨φ, v, hφ, hvm, hv⟩ :=
    exists_aemeasurable_ae_tendsto_subseq_of_disk_energy_bounded gC hgC (loopInComponent γ)
      uC hLipC (fun n => ⟨τ n, htraceC n⟩) henergyC
  obtain ⟨ι, hι, center, χ, ρ, hρc, hρsupport, hw, hD0, hDInt, hDle⟩ :=
    exists_chart_partition_energy_density_le_liminf gC L (fun n => uC (φ n)) v
      (fun n => hLipC (φ n)) hv (fun n => henergyC (φ n))
  have hlim : Tendsto (fun n => ∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity gC (diskExtension (uC (φ n))) z) atTop (𝓝 b) := by
    simpa only [Function.comp_def, hEInt] using henergyLim.comp hφ.tendsto_atTop
  rw [hlim.liminf_eq] at hDle
  refine ⟨φ, v, hφ, hvm, hUC, hEC, fun n => htraceC (φ n), hv, ?_,
    ι, hι, center, χ, ρ, hρc, hρsupport, hw, hD0, hDInt, hDle⟩
  filter_upwards [hv] with z hz
  exact (continuous_subtype_val.tendsto (v z)).comp hz

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ComponentCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactLimit.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_normalized_minimizing_component_ae_limit_chart_energy_density
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    let b := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
    ∃ u : ℕ → C(closedDisk, M), (∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Antitone (fun n => riemannianDiskEnergy g (u n)) ∧
      Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop (𝓝 b) ∧
      ∃ (τ : ℕ → C(loopCircle, loopCircle))
        (htrace : ∀ n, diskTrace (u n) = γ.comp (τ n)),
        (∀ n, IsWeaklyMonotoneOnce (τ n)) ∧
        (∀ n, τ n 0 = 0) ∧
        (∀ n, τ n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle)) ∧
        (∀ n, τ n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
          let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
          let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
          let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (τ n) (u n) (htrace n)
          let : MeasurableSpace C := borel C
          ∃ (φ : ℕ → ℕ) (v : ℂ → C), StrictMono φ ∧
            AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
            (∀ n z, ((diskExtension (uC n) z : C) : M) = diskExtension (u n) z) ∧
            (∀ n z, diskMapEnergyDensity gC (diskExtension (uC n)) z =
              diskMapEnergyDensity g (diskExtension (u n)) z) ∧
            (∀ n, diskTrace (uC (φ n)) = (loopInComponent γ).comp (τ (φ n))) ∧
            (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
              Tendsto (fun n => diskExtension (uC (φ n)) z) atTop (𝓝 (v z))) ∧
            (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
              Tendsto (fun n => diskExtension (u (φ n)) z) atTop (𝓝 (v z : M))) ∧
            ∃ (ι : Type u), Countable ι ∧ ∃ (center : ι → C)
              (χ : ∀ i, SmoothBumpFunction 𝓘(ℝ, E) (center i))
              (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) C univ),
              (∀ i, HasCompactSupport (ρ i : C → ℝ)) ∧
              (∀ i, tsupport (ρ i : C → ℝ) ⊆
                interior {p | χ i p = 1} ∩ (extChartAt 𝓘(ℝ, E) (center i)).source) ∧
              let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E C ∞ :=
                (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
              let P (i : ι) (p : C) : EuclideanSpace ℝ (Fin m) := L (χ i p • (Φ i).symm p)
              let e := Complex.orthonormalBasisOneI.repr.symm
              ∃ hw : ∀ i, ∀ k : Fin m,
                  DeGiorgi.MemW1pWitness 2 (fun x => P i (v (e x)) k) (ball 0 1),
                let D := chartPartitionEnergyDensity gC L Φ (fun i => χ i)
                  ρ.toPartitionOfUnity (fun x => v (e x)) hw
                (∀ x, 0 ≤ D x) ∧ Integrable D (volume.restrict (ball 0 1)) ∧
                  (∫ x in ball 0 1, D x) ≤ b := by
  classical
  have hnonempty : (weaklyMonotoneDiskCompetitors g γ).Nonempty :=
    hfinite.mono (spanningDiskCompetitors_subset_weaklyMonotoneDiskCompetitors g γ)
  obtain ⟨u, τ, hu, hτ, htrace, h0, h1, h2, hanti, hlim⟩ :=
    exists_three_point_normalized_disk_energy_minimizing_sequence g γ hnonempty
      (p := (1 / 3 : ℝ)) (q := (2 / 3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, hu, hanti, hlim, τ, htrace, hτ, h0, h1, h2, ?_⟩
  exact exists_component_ae_limit_chart_energy_density_le g hg L γ u τ htrace
    (fun n => (hu n).2) hlim

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_normalized_minimizing_component_ae_limit_energy_bound
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    let b := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
    ∃ u : ℕ → C(closedDisk, M), (∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Antitone (fun n => riemannianDiskEnergy g (u n)) ∧
      Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop (𝓝 b) ∧
      ∃ (τ : ℕ → C(loopCircle, loopCircle))
        (htrace : ∀ n, diskTrace (u n) = γ.comp (τ n)),
        (∀ n, IsWeaklyMonotoneOnce (τ n)) ∧
        (∀ n, τ n 0 = 0) ∧
        (∀ n, τ n ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle)) ∧
        (∀ n, τ n ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle)) ∧
          let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
          let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
          let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (τ n) (u n) (htrace n)
          let : MeasurableSpace C := borel C
          ∃ (φ : ℕ → ℕ) (v : ℂ → C), StrictMono φ ∧
            AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
            (∀ n z, ((diskExtension (uC n) z : C) : M) = diskExtension (u n) z) ∧
            (∀ n z, diskMapEnergyDensity gC (diskExtension (uC n)) z =
              diskMapEnergyDensity g (diskExtension (u n)) z) ∧
            (∀ n, diskTrace (uC (φ n)) = (loopInComponent γ).comp (τ (φ n))) ∧
            (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
              Tendsto (fun n => diskExtension (uC (φ n)) z) atTop (𝓝 (v z))) ∧
            (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
              Tendsto (fun n => diskExtension (u (φ n)) z) atTop (𝓝 (v z : M))) ∧
            ∀ q : C(closedDisk, C),
              ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (ball 0 1) →
              v =ᵐ[volume.restrict (ball (0 : ℂ) 1)] diskExtension q →
              IntegrableOn (diskMapEnergyDensity g (diskExtension (Subtype.val ∘ q)))
                  (closedBall (0 : ℂ) 1) ∧
                riemannianDiskEnergy g (Subtype.val ∘ q) ≤ b := by
  classical
  obtain ⟨u, hu, hanti, hlim, τ, htrace, hτ, h0, h1, h2, φ, v, hφ, hvm,
      hcoe, hdensity, htraceC, haeC, haeM, ι, hι, center, χ, ρ,
      _, hρsupport, hw, _, hD, hbound⟩ :=
    exists_normalized_minimizing_component_ae_limit_chart_energy_density g hg L γ hfinite
  let : Countable ι := hι
  refine ⟨u, hu, hanti, hlim, τ, htrace, hτ, h0, h1, h2, φ, v, hφ, hvm,
    hcoe, hdensity, htraceC, haeC, haeM, ?_⟩
  intro q hq hvq
  exact riemannianDiskEnergy_le_inf_of_component_chartPartitionEnergyDensity
    g (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)) L
    (fun i => (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm)
    (fun i => χ i) ρ.toPartitionOfUnity hρsupport v hw q hq hvq hD γ hbound

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactLimit.lean ======
