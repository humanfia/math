-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/CompactSectionalBound.lean, DifferentialGeometry/Geometry/Curvature/DiskSectionalDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.DiskGauss
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/CompactSectionalBound.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]




theorem exists_uniform_abs_sectionalCurvature_bound_orthogonal
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : M) (v w : TangentSpace I p), g.inner p v w = 0 →
      |sectionalCurvature g p v w| ≤ C := by
  by_cases hdim : Module.finrank ℝ E = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro p v w _
    have hv : v = 0 := (finrank_zero_iff_forall_zero.mp hdim) v
    rw [hv, sectionalCurvature_zero_left, abs_zero]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    obtain ⟨K, hK, hbound⟩ := exists_uniform_riemannOp_LeviCivita_gNorm_bound g
    refine ⟨K + 1, by linarith, ?_⟩
    intro p v w horth
    let a := g.inner p v v
    let b := g.inner p w w
    let R := riemannOp (LeviCivita g) p v w w
    have ha : 0 ≤ a := (g.toRiemannianMetric.toCore p).re_inner_nonneg v
    have hb : 0 ≤ b := (g.toRiemannianMetric.toCore p).re_inner_nonneg w
    have hcs := sectionalCurvatureDenominator_nonneg g p v R
    rw [sectionalCurvatureDenominator_def] at hcs
    have hR : g.inner p R R ≤ K * a * b * b := hbound p v w w
    have hm := mul_le_mul_of_nonneg_left hR ha
    have hKsq : K ≤ (K + 1) ^ 2 := by nlinarith
    have hsqmul := mul_le_mul_of_nonneg_right hKsq (sq_nonneg (a * b))
    have hsq : (g.inner p v R) ^ 2 ≤ ((K + 1) * a * b) ^ 2 := by
      change 0 ≤ a * g.inner p R R - (g.inner p v R) ^ 2 at hcs
      nlinarith
    have hab : |g.inner p v R| ≤ (K + 1) * a * b :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
    rw [sectionalCurvature_eq_riemann, horth, zero_pow (by norm_num), sub_zero, abs_div]
    change |g.inner p v R| / |a * b| ≤ K + 1
    rw [abs_of_nonneg (mul_nonneg ha hb)]
    by_cases hab0 : a * b = 0
    · rw [hab0, div_zero]
      linarith
    · apply (div_le_iff₀ (lt_of_le_of_ne (mul_nonneg ha hb) (Ne.symm hab0))).mpr
      nlinarith [hab]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CompactSectionalBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskSectionalDensity.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]



def diskMapSectionalDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) : ℝ :=
  sectionalCurvature g (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) *
    diskMapConformalCoefficient g U z

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_diskMapCurvatureNumerator
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContDiffOn ℝ ∞ (fun z => g.inner (U z) (diskMapPartial U z 1)
      (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
        (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I))) s := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  have hV (v : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (diskMapPartial (E := E) U z v)) s :=
    contMDiffOn_source_partial hs hU (by simp) v
  intro z hz
  have hR : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q)
        (riemannOp (LeviCivita g) (U q) (diskMapPartial U q 1)
          (diskMapPartial U q Complex.I) (diskMapPartial U q Complex.I))) s z := by
    apply ContMDiffWithinAt.clm_bundle_apply (F₁ := E) (F₂ := E)
    · apply ContMDiffWithinAt.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] E)
      · apply ContMDiffWithinAt.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] E)
        · exact (riemannOp_section_contMDiff g).contMDiffAt.comp_contMDiffWithinAt z (hU z hz)
        · exact hV 1 z hz
      · exact hV Complex.I z hz
    · exact hV Complex.I z hz
  have hscalar : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (U q)
        (g.inner (U q) (diskMapPartial U q 1)
          (riemannOp (LeviCivita g) (U q) (diskMapPartial U q 1)
            (diskMapPartial U q Complex.I) (diskMapPartial U q Complex.I)))) s z := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.contMDiffAt.comp_contMDiffWithinAt z (hU z hz)
    · exact hV 1 z hz
    · exact hR
  exact (contMDiffWithinAt_totalSpace.mp hscalar).2.contDiffWithinAt



theorem DiskMapConformalAt.sectionalDensity_eq_riemann_div
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (hc : DiskMapConformalAt g U z) :
    diskMapSectionalDensity g U z =
      g.inner (U z) (diskMapPartial U z 1)
        (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) /
        diskMapConformalCoefficient g U z := by
  have h := hc.sectional_mul_coefficient
  rw [g.symm (U z)] at h
  exact h



theorem exists_norm_diskMapSectionalDensity_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ s,
      ‖diskMapSectionalDensity g U q‖ ≤ C * diskMapConformalCoefficient g U q := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_abs_sectionalCurvature_bound_orthogonal g
  refine ⟨C, hC, ?_⟩
  intro q hq
  have h := hbound (U q) (diskMapPartial U q 1) (diskMapPartial U q Complex.I) (hconf q hq).1
  simpa only [diskMapSectionalDensity, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (diskMapConformalCoefficient_nonneg g U q)] using
    mul_le_mul_of_nonneg_right h (diskMapConformalCoefficient_nonneg g U q)




theorem continuousOn_diskMapSectionalDensity [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s K : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hKs : K ⊆ s) (hconf : ∀ q ∈ K, DiskMapConformalAt g U q) :
    ContinuousOn (diskMapSectionalDensity g U) K := by
  have ha := (contDiffOn_diskMapConformalCoefficient g hs hU).continuousOn.mono hKs
  have hR := (contDiffOn_diskMapCurvatureNumerator g hs hU).continuousOn.mono hKs
  obtain ⟨C, _, hbound⟩ := exists_norm_diskMapSectionalDensity_le g hconf
  intro z hz
  by_cases hzero : diskMapConformalCoefficient g U z = 0
  · have hbzero : diskMapSectionalDensity g U z = 0 := by
      simp [diskMapSectionalDensity, hzero]
    rw [ContinuousWithinAt, hbzero]
    apply squeeze_zero_norm'
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hbound q hq
    · have h := (ha z hz).const_mul C
      simpa only [ContinuousWithinAt, hzero, mul_zero] using h
  · exact ((hR z hz).div (ha z hz) hzero).congr
      (fun q hq => (hconf q hq).sectionalDensity_eq_riemann_div)
      (hconf z hz).sectionalDensity_eq_riemann_div




theorem integrableOn_diskMapSectionalDensity [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s K : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hK : IsCompact K) (hKs : K ⊆ s) (hconf : ∀ q ∈ K, DiskMapConformalAt g U q) :
    MeasureTheory.IntegrableOn (diskMapSectionalDensity g U) K :=
  (continuousOn_diskMapSectionalDensity g hs hU hKs hconf).integrableOn_compact hK

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskSectionalDensity.lean ======
