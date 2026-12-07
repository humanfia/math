-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ParameterDerivative.lean, DifferentialGeometry/Geometry/Measure/Area/ConformalMetricDerivative.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Geometry.Measure.Area.Riemannian
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
import Submission.DG.Geometry.Metric.FamilySectionPairing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ParameterDerivative.lean ======
section




noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]




theorem contMDiffAt_deriv_fst {f : ℝ × M → ℝ} {q : ℝ × M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => f (r, p.2)) p.1) q := by
  have hcomp : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × ℝ => f (p.2, p.1.2)) (q, q.1) :=
    hf.comp (q, q.1) (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have h := hcomp.mfderiv_apply (m := ∞) (fun p : ℝ × M => fun r : ℝ => f (r, p.2))
    Prod.fst id (fun _ : ℝ × M => (1 : ℝ)) contMDiffAt_fst contMDiffAt_id contMDiffAt_const (by simp)
  convert h using 1
  funext p
  simp only [inTangentCoordinates, mfderiv_eq_fderiv]
  dsimp only [ContinuousLinearMap.inCoordinates]
  simp only [TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change deriv (fun r => f (r, p.2)) p.1 =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2))).symm
        (fderiv ℝ (fun r => f (r, p.2)) p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl



theorem contDiffAt_deriv_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × V → ℝ} {q : ℝ × V} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V => deriv (fun r => f (r, p.2)) p.1) q := by
  have h := hf.contMDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hd := contMDiffAt_deriv_fst h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd
  exact hd.contDiffAt

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiffOn_derivWithin_fst {f : ℝ × M → ℝ} {T : Set ℝ} {U : Set M}
    (hT : UniqueDiffOn ℝ T)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (T ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => derivWithin (fun r => f (r, p.2)) T p.1) (T ×ˢ U) := by
  intro q hq
  have hcomp : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × ℝ => f (p.2, p.1.2)) ((T ×ˢ U) ×ˢ T) (q, q.1) :=
    (hf q hq).comp (f := fun p : (ℝ × M) × ℝ => (p.2, p.1.2)) (q, q.1)
      (contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst.snd)
      (fun p hp => ⟨hp.2, hp.1.2⟩)
  have h := ContMDiffWithinAt.mfderivWithin_apply (m := ∞)
    (f := fun p : ℝ × M => fun r : ℝ => f (r, p.2))
    (g := Prod.fst) (g₁ := id) (g₂ := fun _ : ℝ × M => (1 : ℝ))
    hcomp contMDiffWithinAt_fst contMDiffWithinAt_id contMDiffWithinAt_const (by simp)
    (mapsTo_id _) hq (fun _ hp => hp.1) hT.uniqueMDiffOn
  convert h using 1
  funext p
  simp only [inTangentCoordinates, mfderivWithin_eq_fderivWithin]
  dsimp only [ContinuousLinearMap.inCoordinates]
  simp only [TangentBundle.continuousLinearMapAt_model_space,
    TangentBundle.symmL_model_space]
  change derivWithin (fun r => f (r, p.2)) T p.1 =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p.1, p.2))).symm
        (fderivWithin ℝ (fun r => f (r, p.2)) T p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1))))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ParameterDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ConformalMetricDerivative.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]






theorem hasDerivAt_tangentTwoJacobian_at_conformal
    {G : ℝ → SmoothRiemannianMetric I M} {t : ℝ} {x : M} {v w : TangentSpace I x}
    {A B C : ℝ}
    (hA : HasDerivAt (fun r => (G r).inner x v v) A t)
    (hB : HasDerivAt (fun r => (G r).inner x w w) B t)
    (hC : HasDerivAt (fun r => (G r).inner x v w) C t)
    (horth : (G t).inner x v w = 0)
    (heq : (G t).inner x v v = (G t).inner x w w) :
    HasDerivAt (fun r => tangentTwoJacobian (G r) v w) ((A + B) / 2) t := by
  by_cases hv : v = 0
  · subst v
    have hw : w = 0 := by
      by_contra hw
      have hp := (G t).pos x w hw
      have hz : (G t).inner x w w = 0 := by simpa using heq.symm
      linarith
    subst w
    have hAz : A = 0 := by
      have h := hA.deriv
      simpa using h.symm
    have hBz : B = 0 := by
      have h := hB.deriv
      simpa using h.symm
    simp only [hAz, hBz, add_zero, zero_div]
    have he : (fun r => tangentTwoJacobian (G r) (0 : TangentSpace I x) 0) =
        (fun _ : ℝ => (0 : ℝ)) := by
      funext r
      simp [tangentTwoJacobian]
    rw [he]
    exact hasDerivAt_const t (0 : ℝ)
  · have hp := (G t).pos x v hv
    have hdet : (G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2 ≠ 0 := by
      rw [horth, ← heq]
      nlinarith
    have h := ((hA.mul hB).sub (hC.pow 2)).sqrt hdet
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one] at h
    have hsqrt : Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2) =
        (G t).inner x v v := tangentTwoJacobian_of_conformal (G t) horth heq
    change HasDerivAt (fun r => tangentTwoJacobian (G r) v w)
      ((A * (G t).inner x w w + (G t).inner x v v * B -
        2 * (G t).inner x v w * C) /
        (2 * Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2))) t at h
    have he : (A * (G t).inner x w w + (G t).inner x v v * B -
        2 * (G t).inner x v w * C) /
        (2 * Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2)) =
        (A + B) / 2 := by
      rw [hsqrt, horth, ← heq]
      field_simp
      ring
    rw [he] at h
    exact h

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]






theorem hasDerivWithinAt_tangentTwoJacobian_at_conformal
    {G : ℝ → SmoothRiemannianMetric I M} {t : ℝ} {x : M} {v w : TangentSpace I x}
    {A B C : ℝ} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hA : HasDerivWithinAt (fun r => (G r).inner x v v) A s t)
    (hB : HasDerivWithinAt (fun r => (G r).inner x w w) B s t)
    (hC : HasDerivWithinAt (fun r => (G r).inner x v w) C s t)
    (horth : (G t).inner x v w = 0)
    (heq : (G t).inner x v v = (G t).inner x w w) :
    HasDerivWithinAt (fun r => tangentTwoJacobian (G r) v w) ((A + B) / 2) s t := by
  by_cases hv : v = 0
  · subst v
    have hw : w = 0 := by
      by_contra hw
      have hp := (G t).pos x w hw
      have hz : (G t).inner x w w = 0 := by simpa using heq.symm
      linarith
    subst w
    have hAz : A = 0 := by
      have h := hA.derivWithin hs
      simpa using h.symm
    have hBz : B = 0 := by
      have h := hB.derivWithin hs
      simpa using h.symm
    simp only [hAz, hBz, add_zero, zero_div]
    have he : (fun r => tangentTwoJacobian (G r) (0 : TangentSpace I x) 0) =
        (fun _ : ℝ => (0 : ℝ)) := by
      funext r
      simp [tangentTwoJacobian]
    rw [he]
    exact hasDerivWithinAt_const t s (0 : ℝ)
  · have hp := (G t).pos x v hv
    have hdet : (G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2 ≠ 0 := by
      rw [horth, ← heq]
      nlinarith
    have h := ((hA.mul hB).sub (hC.pow 2)).sqrt hdet
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one] at h
    have hsqrt : Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2) =
        (G t).inner x v v := tangentTwoJacobian_of_conformal (G t) horth heq
    change HasDerivWithinAt (fun r => tangentTwoJacobian (G r) v w)
      ((A * (G t).inner x w w + (G t).inner x v v * B -
        2 * (G t).inner x v w * C) /
        (2 * Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2))) s t at h
    have he : (A * (G t).inner x w w + (G t).inner x v v * B -
        2 * (G t).inner x v w * C) /
        (2 * Real.sqrt ((G t).inner x v v * (G t).inner x w w - (G t).inner x v w ^ 2)) =
        (A + B) / 2 := by
      rw [hsqrt, horth, ← heq]
      field_simp
      ring
    rw [he] at h
    exact h

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ConformalMetricDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricVariation.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




def diskMapMetricVariationDensity (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : ℝ) (U : ℂ → M) (z : ℂ) : ℝ :=
  (deriv (fun r => (G r).inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1)) t +
    deriv (fun r => (G r).inner (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) t) / 2



theorem contDiffOn_metricFamilyDiskPairing
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {T : Set ℝ} (hT : IsOpen T) (hTD : T ⊆ D.regular)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) (v w : ℂ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ =>
      (G q.1).inner (U q.2) (diskMapPartial U q.2 v) (diskMapPartial U q.2 w)) (T ×ˢ s) := by
  intro q hq
  have hUz := (hU q.2 hq.2).contMDiffAt (hs.mem_nhds hq.2)
  have hV (a : ℂ) := ((contMDiffOn_source_partial hs hU (m := ∞) (by simp) a) q.2 hq.2).contMDiffAt
    (hs.mem_nhds hq.2)
  have h := contMDiffAt_metricFamilySectionPairing hG contMDiffAt_fst
    (hUz.comp q contMDiffAt_snd) (Filter.mem_of_superset (hT.mem_nhds hq.1) hTD)
    ((hV v).comp q contMDiffAt_snd) ((hV w).comp q contMDiffAt_snd)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt.contDiffWithinAt




theorem hasDerivAt_diskMapAreaDensity_metric
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {U : ℂ → M} {z : ℂ} (hconf : DiskMapConformalAt (G t) U z) :
    HasDerivAt (fun r => riemannianAreaDensity (G r) U z) (diskMapMetricVariationDensity G t U z) t := by
  have hpair (v w : TangentSpace 𝓘(ℝ, E) (U z)) :=
    (((hG.coeff (U z) v w).contDiffAt ht).differentiableAt (by simp)).hasDerivAt
  exact hasDerivAt_tangentTwoJacobian_at_conformal (hpair _ _) (hpair _ _) (hpair _ _) hconf.1 hconf.2



theorem contDiffOn_diskMapMetricVariationDensity
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContDiffOn ℝ ∞ (diskMapMetricVariationDensity G t U) s := by
  intro z hz
  have hp (v w : ℂ) : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => (G q.1).inner (U q.2) (diskMapPartial U q.2 v) (diskMapPartial U q.2 w)) (t, z) :=
    ((contDiffOn_metricFamilyDiskPairing hG D.regular_isOpen Subset.rfl hs hU v w)
      (t, z) ⟨mem_of_mem_nhds ht, hz⟩).contDiffAt
        ((D.regular_isOpen.prod hs).mem_nhds ⟨mem_of_mem_nhds ht, hz⟩)
  have hd (v w : ℂ) := (contDiffAt_deriv_fst (hp v w)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)
  exact ((hd 1 1).add (hd Complex.I Complex.I)).div_const 2 |>.contDiffWithinAt

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def diskMapMetricVariationWithinDensity (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (T : Set ℝ) (t : ℝ) (U : ℂ → M) (z : ℂ) : ℝ :=
  (derivWithin (fun r => (G r).inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1)) T t +
    derivWithin (fun r => (G r).inner (U z) (diskMapPartial U z Complex.I)
      (diskMapPartial U z Complex.I)) T t) / 2

theorem contDiffOn_diskMapMetricVariationWithinDensity
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ))
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContDiffOn ℝ ∞ (diskMapMetricVariationWithinDensity G (Icc a b) t₀ U) s := by
  have hd := contMDiffOn_derivWithin_fst (uniqueDiffOn_Icc hab) hG
  have hpair (v : ℂ) : ContDiffOn ℝ ∞
      (fun z => derivWithin (fun r => (G r).inner (U z) (diskMapPartial U z v)
        (diskMapPartial U z v)) (Icc a b) t₀) s := by
    have hm : ContMDiffOn 𝓘(ℝ, ℂ)
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) ∞
        (fun z : ℂ => (t₀, TotalSpace.mk' E (U z) (diskMapPartial U z v))) s :=
      contMDiffOn_const.prodMk (contMDiffOn_source_partial hs hU (m := ∞) (by simp) v)
    have h := hd.comp (f := fun z : ℂ => (t₀, TotalSpace.mk' E (U z) (diskMapPartial U z v)))
      hm (fun _ _ => ⟨ht₀, mem_univ _⟩)
    exact h.contDiffOn
  exact ((hpair 1).add (hpair Complex.I)).div_const 2


private theorem differentiableWithinAt_metric_inner_of_quadratic
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {T : Set ℝ} {t₀ : ℝ}
    {x : M} (hdiag : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      DifferentiableWithinAt ℝ (fun t => (G t).inner x v v) T t₀)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    DifferentiableWithinAt ℝ (fun t => (G t).inner x v w) T t₀ := by
  have hpolar : (fun t => (G t).inner x v w) =
      (fun t => (1 / 4 : ℝ) *
        ((G t).inner x (v + w) (v + w) - (G t).inner x (v - w) (v - w))) := by
    funext t
    simp only [map_add, map_sub, add_apply, sub_apply,
      (G t).symm x w v]
    ring
  rw [hpolar]
  exact (hdiag (v + w)).sub (hdiag (v - w)) |>.const_mul (1 / 4 : ℝ)


theorem hasDerivWithinAt_diskMapAreaDensity_metric_on_Icc
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ))
    {U : ℂ → M} {z : ℂ} (hconf : DiskMapConformalAt (G t₀) U z) :
    HasDerivWithinAt (fun r => riemannianAreaDensity (G r) U z)
      (diskMapMetricVariationWithinDensity G (Icc a b) t₀ U z) (Icc a b) t₀ := by
  have hdiag (v : TangentSpace 𝓘(ℝ, E) (U z)) :
      DifferentiableWithinAt ℝ (fun t => (G t).inner (U z) v v) (Icc a b) t₀ := by
    have hc := (hG (t₀, TotalSpace.mk' E (U z) v) ⟨ht₀, mem_univ _⟩).comp
      (f := fun r : ℝ => (r, TotalSpace.mk' E (U z) v)) t₀
      (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
      (fun r hr => ⟨hr, mem_univ _⟩)
    exact hc.contDiffWithinAt.differentiableWithinAt (by simp)
  have hpair (v w : TangentSpace 𝓘(ℝ, E) (U z)) :=
    (differentiableWithinAt_metric_inner_of_quadratic hdiag v w).hasDerivWithinAt
  exact hasDerivWithinAt_tangentTwoJacobian_at_conformal (uniqueDiffOn_Icc hab t₀ ht₀)
    (hpair _ _) (hpair _ _) (hpair _ _) hconf.1 hconf.2


end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricVariation.lean ======
