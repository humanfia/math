-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/Diagonal.lean, DifferentialGeometry/Geometry/Connection/SourceSectionRestriction.lean, DifferentialGeometry/Geometry/Metric/FamilySourceDerivative.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/ParameterMetricDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Submission.DG.Geometry.Connection.SourceSectionPairing
import Submission.DG.Geometry.Metric.FamilySectionPairing
import Submission.DG.Geometry.Connection.SourceCovariantPartial

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/Diagonal.lean ======
section




namespace DifferentialGeometry.Analysis



theorem deriv_diagonal {F : ℝ × ℝ → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (t, t)) :
    deriv (fun s => F (s, s)) t =
      deriv (fun s => F (s, t)) t + deriv (fun s => F (t, s)) t := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, s)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  have hl := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, t)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t t))
  have hr := hF.hasFDerivAt.comp_hasDerivAt (f := fun s => (t, s)) t
    ((hasDerivAt_const t t).prodMk (hasDerivAt_id t))
  dsimp only [Function.comp_def] at hd hl hr
  rw [hd.deriv, hl.deriv, hr.deriv, show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp,
    map_add]

end DifferentialGeometry.Analysis

section

open Set Filter

namespace DifferentialGeometry.Analysis

theorem derivWithin_diagonal {F : ℝ × ℝ → ℝ} {T : Set ℝ} {t : ℝ}
    (hT : UniqueDiffWithinAt ℝ T t) (ht : t ∈ T)
    (hF : DifferentiableWithinAt ℝ F (T ×ˢ T) (t, t)) :
    derivWithin (fun s => F (s, s)) T t =
      derivWithin (fun s => F (s, t)) T t + derivWithin (fun s => F (t, s)) T t := by
  have hd := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, s)) t
    (((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨hs, hs⟩)
  have hl := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, t)) t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨hs, ht⟩)
  have hr := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (t, s)) t
    (((hasDerivAt_const t t).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := T))
    (fun s hs => ⟨ht, hs⟩)
  dsimp only [Function.comp_def] at hd hl hr
  rw [hd.derivWithin hT, hl.derivWithin hT, hr.derivWithin hT,
    show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp, map_add]

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/Diagonal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/SourceSectionRestriction.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem sourceSectionCovariantDerivative_parameter_slice
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (F : ℝ × A → M)
    (W : ∀ p, TangentSpace 𝓘(ℝ, E) (F p)) (t : ℝ) (z v : A) :
    sourceSectionCovariantDerivative g F W (t, z) (0, v) =
      sourceSectionCovariantDerivative g (fun q => F (t, q)) (fun q => W (t, q)) z v := by
  have hline : (fun r : ℝ => (t, z) + r • (0, v)) = (fun r => (t, z + r • v)) := by
    funext r
    ext <;> simp
  change Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong g
    (F ∘ (fun r : ℝ => (t, z) + r • (0, v)))
    (fun r => W ((fun r : ℝ => (t, z) + r • (0, v)) r)) 0 = _
  rw [hline]
  rfl



theorem sourceSectionCovariantDerivative_congr
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : A → M)
    {W Z : ∀ q, TangentSpace 𝓘(ℝ, E) (U q)} {z : A}
    (h : ∀ᶠ q in 𝓝 z, W q = Z q) (v : A) :
    sourceSectionCovariantDerivative g U W z v = sourceSectionCovariantDerivative g U Z z v := by
  apply Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq
  have hl : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto (0 : ℝ)
  exact hl.eventually h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/SourceSectionRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/FamilySourceDerivative.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem hasDerivAt_metricFamilySourcePairing
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {U : A → M} {s : Set A} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ U s)
    {W Z : ∀ q, TangentSpace 𝓘(ℝ, E) (U q)}
    (hW : ContMDiffOn 𝓘(ℝ, A) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (W q)) s)
    (hZ : ContMDiffOn 𝓘(ℝ, A) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (Z q)) s)
    {c : ℝ → A} (hc : ContDiffAt ℝ ∞ c t) (hcs : c t ∈ s) :
    HasDerivAt (fun r => (G r).inner (U (c r)) (W (c r)) (Z (c r)))
      (deriv (fun r => (G r).inner (U (c t)) (W (c t)) (Z (c t))) t +
        (G t).inner (U (c t))
          (sourceSectionCovariantDerivative (G t) U W (c t) (deriv c t)) (Z (c t)) +
        (G t).inner (U (c t)) (W (c t))
          (sourceSectionCovariantDerivative (G t) U Z (c t) (deriv c t))) t := by
  let F : ℝ × ℝ → ℝ := fun q => (G q.1).inner (U (c q.2)) (W (c q.2)) (Z (c q.2))
  have hc' := hc.contMDiffAt
  have hUc := ((hU _ hcs).contMDiffAt (hs.mem_nhds hcs)).comp t hc'
  have hWc := ((hW _ hcs).contMDiffAt (hs.mem_nhds hcs)).comp t hc'
  have hZc := ((hZ _ hcs).contMDiffAt (hs.mem_nhds hcs)).comp t hc'
  have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F (t, t) :=
    contMDiffAt_metricFamilySectionPairing hG contMDiffAt_fst
      (hUc.comp (t, t) contMDiffAt_snd) ht
      (hWc.comp (t, t) contMDiffAt_snd) (hZc.comp (t, t) contMDiffAt_snd)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
  have hFd := hF.contDiffAt.differentiableAt (by simp)
  have hdiag := hFd.comp (f := fun r : ℝ => (r, r)) t
    (differentiableAt_id.prodMk differentiableAt_id)
  have hscalar := ((contDiffOn_sourceSectionPairing (G t) hU hW hZ _ hcs).contDiffAt
    (hs.mem_nhds hcs)).differentiableAt (by simp)
  have hfixed := hscalar.hasFDerivAt.comp_hasDerivAt t
    (hc.differentiableAt (by simp)).hasDerivAt
  have he := DifferentialGeometry.Analysis.deriv_diagonal hFd
  dsimp only [F] at he hdiag
  dsimp only [Function.comp_def] at hfixed hdiag
  rw [hfixed.deriv, fderiv_sourceSectionPairing (G t) hs hU hW hZ hcs] at he
  rw [← add_assoc] at he
  rw [← he]
  exact hdiag.hasDerivAt

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem derivWithin_metricFamilyPairing
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {T : Set ℝ} (hT : UniqueDiffWithinAt ℝ T t) (htT : t ∈ T)
    {γ : ℝ → M} (hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ T t)
    {W Z : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)}
    (hW : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun r => TotalSpace.mk' E (γ r) (W r)) T t)
    (hZ : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun r => TotalSpace.mk' E (γ r) (Z r)) T t) :
    derivWithin (fun r => (G r).inner (γ r) (W r) (Z r)) T t =
      deriv (fun r => (G r).inner (γ t) (W t) (Z t)) t +
        derivWithin (fun r => (G t).inner (γ r) (W r) (Z r)) T t := by
  let F : ℝ × ℝ → ℝ := fun p => (G p.1).inner (γ p.2) (W p.2) (Z p.2)
  have hγsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × ℝ => γ p.2) (T ×ˢ T) (t, t) := hγ.comp (s := T ×ˢ T) (f := fun p : ℝ × ℝ => p.2) (t, t) contMDiffWithinAt_snd
    (fun (q : ℝ × ℝ) hp => hp.2)
  have hWsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : ℝ × ℝ =>
        TotalSpace.mk' E (γ p.2) (W p.2)) (T ×ˢ T) (t, t) := hW.comp (s := T ×ˢ T) (f := fun p : ℝ × ℝ => p.2) (t, t) contMDiffWithinAt_snd
    (fun (q : ℝ × ℝ) hp => hp.2)
  have hZsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : ℝ × ℝ =>
        TotalSpace.mk' E (γ p.2) (Z p.2)) (T ×ˢ T) (t, t) := hZ.comp (s := T ×ˢ T) (f := fun p : ℝ × ℝ => p.2) (t, t) contMDiffWithinAt_snd
    (fun (q : ℝ × ℝ) hp => hp.2)
  have hF : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F (T ×ˢ T) (t, t) :=
    contMDiffWithinAt_metricFamilySectionPairing hG contMDiffWithinAt_fst hγsnd ht hWsnd hZsnd
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
  have he := DifferentialGeometry.Analysis.derivWithin_diagonal hT htT
    (hF.contDiffWithinAt.differentiableWithinAt (by simp))
  have hfixed : DifferentiableAt ℝ (fun r => (G r).inner (γ t) (W t) (Z t)) t := by
    have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun r => (G r).inner (γ t) (W t) (Z t)) t :=
      contMDiffAt_metricFamilySectionPairing hG contMDiffAt_id contMDiffAt_const ht
        contMDiffAt_const contMDiffAt_const
    exact h.contDiffAt.differentiableAt (by simp)
  dsimp only [F] at he
  rwa [hfixed.derivWithin hT] at he

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/FamilySourceDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/ParameterMetricDerivative.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem hasDerivAt_parameterMetricPartial
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {F : ℝ × A → M} {s : Set (ℝ × A)} (hs : IsOpen s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × A) 𝓘(ℝ, E) ∞ F s)
    {z : A} (hz : (t, z) ∈ s) (v : A) :
    let V := fun p => mfderiv 𝓘(ℝ, ℝ × A) 𝓘(ℝ, E) F p (0, v)
    let W := fun q => mfderiv 𝓘(ℝ, ℝ × A) 𝓘(ℝ, E) F (t, q) (1, 0)
    HasDerivAt (fun r => (G r).inner (F (r, z)) (V (r, z)) (V (r, z)))
      (deriv (fun r => (G r).inner (F (t, z)) (V (t, z)) (V (t, z))) t +
        2 * (G t).inner (F (t, z))
          (sourceSectionCovariantDerivative (G t) (fun q => F (t, q)) W z v) (V (t, z))) t := by
  dsimp only
  have hv := contMDiffOn_source_partial hs hF (m := ∞) (by simp) (0, v)
  have hc : ContDiffAt ℝ ∞ (fun r : ℝ => (r, z)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd := hasDerivAt_metricFamilySourcePairing hG ht hs hF hv hv hc hz
  have hcderiv : deriv (fun r : ℝ => (r, z)) t = (1, 0) := by
    exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)).deriv
  rw [hcderiv] at hd
  change HasDerivAt _
    (deriv _ t +
      (G t).inner (F (t, z)) (sourceCovariantPartial (G t) F (t, z) (1, 0) (0, v)) _ +
      (G t).inner (F (t, z)) _ (sourceCovariantPartial (G t) F (t, z) (1, 0) (0, v))) t at hd
  rw [sourceCovariantPartial_symm (G t) hs hF hz (1, 0) (0, v)] at hd
  simp only [sourceCovariantPartial, sourceSectionCovariantDerivative_parameter_slice] at hd
  rw [(G t).symm (F (t, z))
    (mfderiv 𝓘(ℝ, ℝ × A) 𝓘(ℝ, E) F (t, z) (0, v))] at hd
  convert hd using 1
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/ParameterMetricDerivative.lean ======
