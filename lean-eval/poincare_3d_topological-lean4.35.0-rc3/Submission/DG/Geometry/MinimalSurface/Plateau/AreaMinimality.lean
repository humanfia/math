-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/HolomorphicBoundaryRegularity.lean, DifferentialGeometry/Analysis/Complex/SmoothImageCircle.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/InverseBoundary.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanHomeomorphism.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Locality.lean, DifferentialGeometry/Topology/LoopSpace/DiskBoundaryHomeomorphism.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/AreaEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/AreaMinimality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Submission.DG.Geometry.HarmonicMap.DiskBoundaryRegularity
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Submission.DG.Analysis.Complex.RiemannMapping.BoundaryHomeomorphism
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk
import Submission.DG.Topology.LoopSpace.HomeomorphismOrientation
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Analysis.Complex.RiemannMapping.LipschitzExtension
import Submission.DG.Topology.LoopSpace.RadialHomeomorphism
import Submission.DG.Geometry.MinimalSurface.Plateau.Reparametrization.Interior
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.RadialStationarity
import Submission.DG.Geometry.MinimalSurface.Plateau.WeakJordanDensity
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalEnergy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/HolomorphicBoundaryRegularity.lean ======
section


section

noncomputable section

open Set Filter Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold

namespace Complex

private theorem planarTension_euclideanMetric_eq_zero_of_analyticAt
    {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) :
    planarTension (euclideanMetric (E := ℂ)) F z = 0 := by
  have hFr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 F z :=
    (hF.contDiffAt.restrict_scalars ℝ).contMDiffAt
  have h := chart_planarTension (euclideanMetric (E := ℂ)) hFr
    (a := F z) (mem_chart_source ℂ (F z))
  simp only [TangentBundle.continuousLinearMapAt_model_space,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    DifferentialGeometry.Geometry.Connection.chartChristoffelContraction_euclideanMetric,
    add_zero] at h
  exact h.trans (hF.harmonicAt.2.eq_of_nhds)

theorem contDiffOn_closedDisk_of_differentiableOn_of_embedded_loop
    {T : ℝ} (hT : 0 < T) {γ : AddCircle T → ℂ}
    (hγ : Topology.IsEmbedding γ)
    (hγc : ContDiff ℝ ∞ (fun s : ℝ => γ (s : AddCircle T)))
    (hγv : ∀ θ : ℝ, deriv (fun s : ℝ => γ (s : AddCircle T)) θ ≠ 0)
    {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    (hFi : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (htrace : ∀ z : ℂ, ‖z‖ = 1 → F z ∈ range γ) :
    ContDiffOn ℝ ∞ F (Metric.closedBall (0 : ℂ) 1) := by
  have hFa (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : AnalyticAt ℂ F z :=
    hFi.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hFs : ContDiffOn ℝ ∞ F (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    exact ((hFa z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hconf (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (euclideanMetric (E := ℂ)).inner (F z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z Complex.I) = 0 ∧
        (euclideanMetric (E := ℂ)).inner (F z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (1 : ℂ)) =
        (euclideanMetric (E := ℂ)).inner (F z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z Complex.I) := by
    apply conformal_mfderiv_comp_complex (euclideanMetric (E := ℂ))
      (U := id) mdifferentiableAt_id (hFa z hz).differentiableAt
    · simp only [mfderiv_id, euclideanMetric_inner]
      change inner ℝ (1 : ℂ) Complex.I = 0
      norm_num
    · simp only [mfderiv_id, euclideanMetric_inner]
      change inner ℝ (1 : ℂ) (1 : ℂ) = inner ℝ Complex.I Complex.I
      simp only [real_inner_self_eq_norm_sq, norm_one, Complex.norm_I]
  have h := contMDiffOn_closedDisk_of_embedded_loop (euclideanMetric (E := ℂ))
    hT hγ hγc.contMDiff
    (fun θ => by simpa only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hγv θ)
    hF hFs.contMDiffOn htrace (fun z hz => (hconf z hz).1) (fun z hz => (hconf z hz).2)
    (fun z hz => planarTension_euclideanMetric_eq_zero_of_analyticAt (hFa z hz))
  exact h.contDiffOn

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/HolomorphicBoundaryRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/SmoothImageCircle.lean ======
section


section

noncomputable section

open Set Metric
open scoped ContDiff

namespace Complex

theorem exists_regular_parametrization_image_circle
    (W : OpenPartialHomeomorph ℂ ℂ)
    (hsource : sphere (0 : ℂ) 1 ⊆ W.source)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : DifferentiableOn ℝ W.symm W.target) :
    ∃ γ : AddCircle (2 * Real.pi) → ℂ,
      Topology.IsEmbedding γ ∧
      ContDiff ℝ ∞ (fun t : ℝ => γ (t : AddCircle (2 * Real.pi))) ∧
      (∀ θ : ℝ, deriv (fun t : ℝ => γ (t : AddCircle (2 * Real.pi))) θ ≠ 0) ∧
      range γ = W '' sphere (0 : ℂ) 1 := by
  let γ : AddCircle (2 * Real.pi) → ℂ := fun θ => W (AddCircle.homeomorphCircle' θ)
  let J := W.homeomorphOfImageSubsetSource hsource rfl
  have hemb : Topology.IsEmbedding γ :=
    Topology.IsEmbedding.subtypeVal.comp (J.isEmbedding.comp
      AddCircle.homeomorphCircle'.isEmbedding)
  have heq : (fun t : ℝ => γ (t : AddCircle (2 * Real.pi))) = W ∘ circleMap 0 1 := by
    ext t
    simp only [γ, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, circleMap,
      ofReal_one, one_mul, zero_add, Function.comp_apply]
  have hcircle (t : ℝ) : circleMap 0 1 t ∈ W.source :=
    hsource (circleMap_mem_sphere 0 zero_le_one t)
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => γ (t : AddCircle (2 * Real.pi))) := by
    rw [heq]
    exact hW.comp_contDiff (contDiff_circleMap 0 1) hcircle
  refine ⟨γ, hemb, hsmooth, ?_, ?_⟩
  · intro θ hzero
    have hvalue : γ (θ : AddCircle (2 * Real.pi)) = W (circleMap 0 1 θ) := congrFun heq θ
    have hinv : DifferentiableAt ℝ W.symm (γ (θ : AddCircle (2 * Real.pi))) := by
      rw [hvalue]
      exact (hWi _ (W.map_source (hcircle θ))).differentiableAt
        (W.open_target.mem_nhds (W.map_source (hcircle θ)))
    have hcomp := hinv.hasFDerivAt.comp_hasDerivAt θ
      (hsmooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hleft : (fun t : ℝ => W.symm (γ (t : AddCircle (2 * Real.pi)))) = circleMap 0 1 := by
      ext t
      rw [congrFun heq t]
      exact W.left_inv (hcircle t)
    have hderiv : deriv (circleMap 0 1) θ =
        (fderiv ℝ W.symm (γ (θ : AddCircle (2 * Real.pi))))
          (deriv (fun t : ℝ => γ (t : AddCircle (2 * Real.pi))) θ) := by
      have hh := hcomp.deriv
      simpa only [Function.comp_def, hleft] using hh
    rw [hzero, map_zero] at hderiv
    exact deriv_circleMap_ne_zero one_ne_zero hderiv
  · ext z
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨AddCircle.homeomorphCircle' θ, (AddCircle.homeomorphCircle' θ).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨θ, hθ⟩ := AddCircle.homeomorphCircle'.surjective ⟨w, hw⟩
      refine ⟨θ, ?_⟩
      change W (AddCircle.homeomorphCircle' θ) = W w
      rw [hθ]

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/SmoothImageCircle.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/InverseBoundary.lean ======
section


section

noncomputable section

open Set Metric
open DifferentialGeometry.Geometry
open scoped ContDiff NNReal

namespace Complex

theorem exists_bilipschitz_riemann_map_comp_extension_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ (C D : ℝ≥0) (H : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1),
      LipschitzWith C H ∧ LipschitzWith D H.symm ∧
      ContDiffOn ℝ ∞ (fun z => (H.symm (diskRetraction z) : ℂ)) (closedBall (0 : ℂ) 1) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (H ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f (W z)) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (H.symm ⟨z, ball_subset_closedBall hz⟩ : ℂ) = W.symm (f.symm z)) := by
  obtain ⟨C, H, hHLip, hH, hHi⟩ :=
    exists_lipschitz_homeomorph_riemann_map_comp_of_buffered_disk
      W f hr hWsource hW hWi hfsource hftarget hf
  have hclosed : closedBall (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact closedBall_subset_ball hr
  let v : ℂ → ℂ := fun z => (H.symm (diskRetraction z) : ℂ)
  let U : ℂ → ℂ := W ∘ v
  have hvc : Continuous v := continuous_subtype_val.comp
    (H.symm.continuous.comp diskRetraction_lipschitz.continuous)
  have hvsource (z : ℂ) : v z ∈ W.source := hclosed (H.symm (diskRetraction z)).property
  have hUc : Continuous U := W.continuousOn.comp_continuous hvc hvsource
  have hUeq (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : U z = f.symm z := by
    change W (H.symm (diskRetraction z)) = f.symm z
    rw [diskRetraction_coe ⟨z, ball_subset_closedBall hz⟩, hHi z hz]
    apply W.right_inv
    obtain ⟨x, hx, hxf⟩ := hfsource ▸ f.map_target (hftarget ▸ hz)
    rw [← hxf]
    exact W.map_source (hclosed (ball_subset_closedBall hx))
  have hUi : DifferentiableOn ℂ U (ball (0 : ℂ) 1) := by
    have hi := differentiableOn_symm_of_differentiableOn f hf
    rw [hftarget] at hi
    exact hi.congr hUeq
  obtain ⟨γ, hγ, hγs, hγd, hγrange⟩ := exists_regular_parametrization_image_circle
    W (sphere_subset_closedBall.trans hclosed) hW (hWi.differentiableOn (by simp))
  have htrace (z : ℂ) (hz : ‖z‖ = 1) : U z ∈ range γ := by
    rw [hγrange]
    refine ⟨v z, ?_, rfl⟩
    apply mem_sphere_zero_iff_norm.mpr
    apply le_antisymm (mem_closedBall_zero_iff.mp (H.symm (diskRetraction z)).property)
    by_contra! hlt
    have hvi : v z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
    have hh : (H (H.symm (diskRetraction z)) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [hH _ hvi]
      exact hftarget ▸ f.map_source (hfsource ▸ mem_image_of_mem W hvi)
    have hzcl : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hz.le
    rw [H.apply_symm_apply, diskRetraction_coe ⟨z, hzcl⟩] at hh
    exact (ne_of_lt (mem_ball_zero_iff.mp hh)) hz
  have hUs : ContDiffOn ℝ ∞ U (closedBall (0 : ℂ) 1) :=
    contDiffOn_closedDisk_of_differentiableOn_of_embedded_loop
      Real.two_pi_pos hγ hγs hγd hUc.continuousOn hUi htrace
  have hvs : ContDiffOn ℝ ∞ v (closedBall (0 : ℂ) 1) :=
    (hWi.comp hUs (fun z _ => W.map_source (hvsource z))).congr
      (fun z _ => (W.left_inv (hvsource z)).symm)
  obtain ⟨D, hD⟩ := hvs.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 1)
  have hDLip : LipschitzWith D H.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (H.symm x : ℂ) (H.symm y : ℂ) ≤ (D : ℝ) * dist (x : ℂ) (y : ℂ)
    simpa only [v, diskRetraction_coe] using hD.dist_le_mul x x.2 y y.2
  exact ⟨C, D, H, hHLip, hDLip, hvs, hH, hHi⟩

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/InverseBoundary.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanHomeomorphism.lean ======
section


section

noncomputable section

open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

theorem isWeaklyMonotoneOnce_homeomorph (e : loopCircle ≃ₜ loopCircle) :
    IsWeaklyMonotoneOnce (⟨e, e.continuous⟩ : C(loopCircle, loopCircle)) := by
  rcases circleHomeomorph_affineLift_or_neg e with ⟨F, hp, hm, he⟩ | ⟨F, hp, hm, he⟩
  · refine ⟨F, F.continuous, ?_, Or.inl ⟨hm.monotone, hp⟩⟩
    intro t
    exact (he (t : loopCircle)).symm
  · refine ⟨fun t => -F t, F.continuous.neg, ?_, Or.inr ⟨hm.monotone.neg, ?_⟩⟩
    · intro t
      change ((-F t : ℝ) : loopCircle) = e (t : loopCircle)
      rw [QuotientAddGroup.mk_neg, he, affineCircleMap_coe]
    · intro t
      change -F (t + 1) = -F t - 1
      rw [hp]
      ring

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Locality.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapEnergyDensity_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U W : ℂ → M} {z : ℂ}
    (h : U =ᶠ[𝓝 z] W) : diskMapEnergyDensity g U z = diskMapEnergyDensity g W z := by
  unfold diskMapEnergyDensity diskMapPartial
  erw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

theorem riemannianDiskEnergy_eq_integral_of_eqOn_openDisk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {U : ℂ → M}
    (heq : EqOn (diskExtension u) U (Metric.ball (0 : ℂ) 1)) :
    riemannianDiskEnergy g u = ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g U z := by
  unfold riemannianDiskEnergy
  apply integral_congr_ae
  filter_upwards [ae_disk_interior] with z hz
  apply diskMapEnergyDensity_congr_of_eventuallyEq g
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact heq hw


theorem riemannianDiskEnergy_comp_eq_of_extensions
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : ∀ z : closedDisk, U z = u z) (φ : C(closedDisk, closedDisk)) {Φ : ℂ → ℂ}
    (hφ : ∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1),
      (φ ⟨z, Metric.ball_subset_closedBall hz⟩ : ℂ) = Φ z) :
    riemannianDiskEnergy g (u.comp φ) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (U ∘ Φ) z := by
  apply riemannianDiskEnergy_eq_integral_of_eqOn_openDisk g
  intro z hz
  rw [show diskExtension (u.comp φ) z = u (φ ⟨z, Metric.ball_subset_closedBall hz⟩) from
    diskExtension_coe (u.comp φ) ⟨z, Metric.ball_subset_closedBall hz⟩]
  rw [← hu (φ ⟨z, Metric.ball_subset_closedBall hz⟩), hφ z hz]
  rfl

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Locality.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/DiskBoundaryHomeomorphism.lean ======
section


section

noncomputable section
open Set
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

theorem exists_circle_homeomorph_of_disk_homeomorph_extension
    (H : closedDisk ≃ₜ closedDisk) (ψ : OpenPartialHomeomorph ℂ ℂ)
    (hψs : ψ.source = Metric.ball (0 : ℂ) 1) (hψt : ψ.target = Metric.ball (0 : ℂ) 1)
    (hH : ∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1),
      (H ⟨z, Metric.ball_subset_closedBall hz⟩ : ℂ) = ψ z) :
    ∃ δ : loopCircle ≃ₜ loopCircle, ∀ θ, H (diskBoundary θ) = diskBoundary (δ θ) := by
  have hHi (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (H.symm ⟨z, Metric.ball_subset_closedBall hz⟩ : ℂ) = ψ.symm z := by
    have hzt : z ∈ ψ.target := hψt.symm ▸ hz
    have hxs : ψ.symm z ∈ Metric.ball (0 : ℂ) 1 := hψs ▸ ψ.map_target hzt
    have heq : H ⟨ψ.symm z, Metric.ball_subset_closedBall hxs⟩ =
        ⟨z, Metric.ball_subset_closedBall hz⟩ := by
      apply Subtype.ext
      rw [hH _ hxs, ψ.right_inv hzt]
    have hh := congrArg H.symm heq
    rw [H.symm_apply_apply] at hh
    exact congrArg Subtype.val hh.symm
  let C : C(closedDisk, closedDisk) := ⟨H, H.continuous⟩
  let Ci : C(closedDisk, closedDisk) := ⟨H.symm, H.symm.continuous⟩
  have hb (z : Circle) : ‖(H ⟨z, z.property.le⟩ : ℂ)‖ = 1 :=
    Complex.norm_extension_eq_one_on_sphere ψ hψs hψt C hH z.property
  have hbi (z : Circle) : ‖(H.symm ⟨z, z.property.le⟩ : ℂ)‖ = 1 :=
    Complex.norm_extension_eq_one_on_sphere ψ.symm hψt hψs Ci hHi z.property
  let ι : Circle → closedDisk := fun z => ⟨z, z.property.le⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let κ : Circle ≃ₜ Circle :=
    { toFun := fun z => ⟨H (ι z), mem_sphere_zero_iff_norm.mpr (hb z)⟩
      invFun := fun z => ⟨H.symm (ι z), mem_sphere_zero_iff_norm.mpr (hbi z)⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change (H.symm (ι ⟨H (ι z), mem_sphere_zero_iff_norm.mpr (hb z)⟩) : ℂ) = z
        have heq : ι ⟨H (ι z), mem_sphere_zero_iff_norm.mpr (hb z)⟩ = H (ι z) := rfl
        rw [heq, H.symm_apply_apply]
      right_inv := by
        intro z
        apply Subtype.ext
        change (H (ι ⟨H.symm (ι z), mem_sphere_zero_iff_norm.mpr (hbi z)⟩) : ℂ) = z
        have heq : ι ⟨H.symm (ι z), mem_sphere_zero_iff_norm.mpr (hbi z)⟩ = H.symm (ι z) := rfl
        rw [heq, H.apply_symm_apply]
      continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp hι)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (H.symm.continuous.comp hι)).subtype_mk _ }
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let δ := (e.trans κ).trans e.symm
  refine ⟨δ, ?_⟩
  intro θ
  apply Subtype.ext
  change (H (diskBoundary θ) : ℂ) = (AddCircle.toCircle (δ θ) : ℂ)
  have heδ : AddCircle.toCircle (δ θ) = κ (AddCircle.toCircle θ) := by
    have hm (t : loopCircle) : e t = AddCircle.toCircle t :=
      AddCircle.homeomorphCircle_apply one_ne_zero t
    rw [← hm, ← hm]
    change e (e.symm (κ (e θ))) = κ (e θ)
    exact e.apply_symm_apply _
  rw [heδ]
  rfl

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/DiskBoundaryHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/AreaEnergy.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem SmoothDiskExtension.exists_competitor_energy_lt_area_add
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    (htrace : DiskWeakJordanTrace γ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : C(closedDisk, M), v ∈ weaklyMonotoneDiskCompetitors g γ ∧
      riemannianDiskEnergy g v < riemannianDiskArea g q + ε := by
  obtain ⟨r, W, e, f, ψ, hr, _, _, _, hes, _, heW, he, hei, hfs, hft, hf, _, _,
    hψs, hψt, _, _, _, _, hψieq, _, hEn⟩ :=
    hQ.exists_interior_reparametrization_energy_lt_area g hε
  have hfsource : f.source = e '' Metric.ball (0 : ℂ) 1 := by rw [heW]; exact hfs
  obtain ⟨C, D, H, _, hHiLip, _, _, hHi⟩ :=
    Complex.exists_bilipschitz_riemann_map_comp_extension_of_buffered_disk
      e f hr hes he hei hfsource hft hf
  have hHiψ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (H.symm ⟨z, Metric.ball_subset_closedBall hz⟩ : ℂ) = ψ.symm z := by
    rw [hHi z hz, hψieq]
  obtain ⟨δ, hδ⟩ := exists_circle_homeomorph_of_disk_homeomorph_extension
    H.symm ψ.symm hψt hψs hHiψ
  let φ : C(closedDisk, closedDisk) := ⟨H.symm, H.symm.continuous⟩
  have hq : q ∈ weaklyMonotoneDiskCompetitors g γ := ⟨htrace, hQ.lipschitz g⟩
  have hcomp := (mem_weaklyMonotoneDiskCompetitors_comp_of_boundary_reparametrization
    g hq φ hHiLip ⟨δ, δ.continuous⟩ (isWeaklyMonotoneOnce_homeomorph δ) hδ).1
  refine ⟨q.comp φ, hcomp, ?_⟩
  rw [riemannianDiskEnergy_comp_eq_of_extensions g hQ.1 φ hHiψ]
  exact hEn

theorem SmoothDiskExtension.disk_energy_inf_le_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    (htrace : DiskWeakJordanTrace γ q) :
    sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskArea g q := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v, hv, hEn⟩ := hQ.exists_competitor_energy_lt_area_add g htrace hε
  have hbound : BddBelow ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g w
  exact (csInf_le hbound (mem_image_of_mem _ hv)).trans hEn.le

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/AreaEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/AreaMinimality.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem disk_energy_inf_le_area_of_weakJordanTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)} (hu : DiskWeakJordanTrace γ u) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskArea g u := by
  obtain ⟨vj, Vj, hj, ht⟩ :=
    exists_smooth_spanning_disks_tendsto_area_of_weakJordanTrace g hγ him hu hL
  exact ge_of_tendsto' ht (fun j =>
    (hj j).1.disk_energy_inf_le_area g (DiskWeakJordanTrace.of_diskTrace_eq (hj j).2))

theorem riemannianDiskArea_le_of_energy_attainment_of_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)}
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z)
    (heq : riemannianDiskEnergy g u = sInf
      ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))
    {v : C(closedDisk, M)} (hv : DiskWeakJordanTrace γ v) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea g u ≤ riemannianDiskArea g v := by
  have harea : riemannianDiskArea g u = riemannianDiskEnergy g u :=
    riemannianDiskArea_eq_energy_of_conformal g u hconf
  rw [harea, heq]
  exact disk_energy_inf_le_area_of_weakJordanTrace g hγ him hv hL

theorem isMorreyDisk_of_energy_attainment
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)} (hsmooth : DiskSmoothInterior (E := E) u)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension u) z = 0)
    (hfinite : IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall 0 1))
    (htrace : DiskWeakJordanTrace γ u)
    (heq : riemannianDiskEnergy g u = sInf
      ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ)) :
    IsMorreyDisk g γ u := by
  have hmin : ∀ v : C(closedDisk, M), DiskWeakJordanTrace γ v →
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      riemannianDiskArea g u ≤ riemannianDiskArea g v := by
    rintro v hv ⟨L, hL⟩
    exact riemannianDiskArea_le_of_energy_attainment_of_conformal g hγ him hconf heq hv hL
  refine ⟨hsmooth, hconf, hharm, hfinite, htrace, hmin, ?_⟩
  intro v hv hboundary
  obtain ⟨V, hV⟩ := exists_smoothDiskExtension_of_diskSmoothUpToBoundary hv
  exact hmin v (DiskWeakJordanTrace.of_diskTrace_eq hboundary) (hV.lipschitz g)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/AreaMinimality.lean ======
