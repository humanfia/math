-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Morse/CylinderCap.lean, DifferentialGeometry/Topology/Morse/CylinderCapReplacement.lean, DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.CylinderCap
import Submission.DG.Topology.Morse.CriticalPoints
import Mathlib.Data.Set.Card
import Submission.DG.Topology.Morse.ExtremumIndex
import Submission.DG.Topology.Morse.ConstantGerm
import Submission.DG.Topology.Morse.Naturality
import Submission.DG.Topology.SphereSeparation.CylinderCap
import Submission.DG.Topology.Morse.SurfaceEulerCharacteristic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Morse/CylinderCap.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isCriticalPointAt_cylinderCap_snd_iff {a : ℝ} (ha : a ≠ 0) (x : E) :
    IsCriticalPointAt 𝓘(ℝ, E) (fun y : E => (EuclideanGeometry.cylinderCap a y).2) x ↔ x = 0 := by
  rw [IsCriticalPointAt, mfderiv_eq_fderiv]
  exact EuclideanGeometry.fderiv_cylinderCap_snd_eq_zero_iff ha x

theorem isNondegenerateCriticalPointAt_cylinderCap_snd {a : ℝ} (ha : a ≠ 0) :
    IsNondegenerateCriticalPointAt 𝓘(ℝ, E)
      (fun y : E => (EuclideanGeometry.cylinderCap a y).2) 0 := by
  have hf : ContDiff ℝ 2 (fun y : E => (EuclideanGeometry.cylinderCap a y).2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  apply (isNondegenerateCriticalPointAt_model_iff hf.contDiffAt).mpr
  refine ⟨(EuclideanGeometry.fderiv_cylinderCap_snd_eq_zero_iff ha 0).mpr rfl, ?_⟩
  rw [EuclideanGeometry.fderiv_fderiv_cylinderCap_snd]
  intro x y h
  have he : innerSL ℝ x = innerSL ℝ y :=
    (smul_right_injective (E →L[ℝ] ℝ) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha)) h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← innerSL_apply_norm ℝ, map_sub, he, sub_self, norm_zero]

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/CylinderCap.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/CylinderCapReplacement.lean ======
section


open Set Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Morse

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  {F : Type*} {f : M → F} {Ψ : E × ℝ → F} {h : F → ℝ} {a b : ℝ}

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem isCriticalPointAt_cylinderCap_replacement_iff
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {x : E} (hx : x ∈ φ.source)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : f =ᶠ[nhds (φ x)] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm) :
    IsCriticalPointAt I (h ∘ f) (φ x) ↔ x = 0 := by
  let g : E → ℝ := fun y => (EuclideanGeometry.cylinderCap a y).2 + b
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).add contDiff_const
  have heq : h ∘ f =ᶠ[nhds (φ x)] g ∘ φ.symm := by
    filter_upwards [hnear] with y hy
    change h (f y) = (EuclideanGeometry.cylinderCap a (φ.symm y)).2 + b
    rw [hy]
    exact (hheight _).trans (add_comm _ _)
  have hi := φ.symm.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (φ.map_source hx)
  have hc := (isCriticalPointAt_congr_of_eventuallyEq heq).trans
    (isCriticalPointAt_comp_iff (hi.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp))
      (hi.mfderivToContinuousLinearEquiv (by simp)).surjective)
  have hpoint : φ.symm (φ x) = x := φ.left_inv hx
  rw [hpoint] at hc
  exact hc.trans ((isCriticalPointAt_add_const_iff
    (fun y : E => (EuclideanGeometry.cylinderCap a y).2) b x).trans
      (isCriticalPointAt_cylinderCap_snd_iff ha x))

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem criticalPoints_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    {D : Set M} (hD : IsClosed D) (hφD : φ '' closedBall (0 : E) 1 = D)
    {e : M → F} (hfix : EqOn f e Dᶜ)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm) :
    criticalPoints I (h ∘ f) = (criticalPoints I (h ∘ e) \ D) ∪ {φ 0} := by
  have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hcenter : φ 0 ∈ D := hφD.subset (mem_image_of_mem φ hzero)
  ext y
  change IsCriticalPointAt I (h ∘ f) y ↔
    (IsCriticalPointAt I (h ∘ e) y ∧ y ∉ D) ∨ y = φ 0
  by_cases hy : y ∈ D
  · obtain ⟨x, hx, rfl⟩ := hφD.symm.subset hy
    have hc := isCriticalPointAt_cylinderCap_replacement_iff φ (hballφ hx)
      ha hheight (hnear (φ x) hy)
    constructor
    · intro hh
      exact Or.inr (congrArg φ (hc.mp hh))
    · rintro (hh | hh)
      · exact False.elim (hh.2 hy)
      · exact hc.mpr (φ.injOn (hballφ hx) (hballφ hzero) hh)
  · have heq : f =ᶠ[nhds y] e := Filter.eventuallyEq_of_mem
      (hD.isOpen_compl.mem_nhds hy) hfix
    have hc := isCriticalPointAt_congr_of_eventuallyEq (I := I) (heq.fun_comp h)
    constructor
    · intro hh
      exact Or.inl ⟨hc.mp hh, hy⟩
    · rintro (hh | hh)
      · exact hc.mpr hh.1
      · exact False.elim (hy (hh ▸ hcenter))

theorem isNondegenerateCriticalPointAt_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hzero : (0 : E) ∈ φ.source)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : f =ᶠ[nhds (φ 0)] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm) :
    IsNondegenerateCriticalPointAt I (h ∘ f) (φ 0) := by
  let g : E → ℝ := fun y => (EuclideanGeometry.cylinderCap a y).2 + b
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).add contDiff_const
  have heq : h ∘ f =ᶠ[nhds (φ 0)] g ∘ φ.symm := by
    filter_upwards [hnear] with y hy
    change h (f y) = (EuclideanGeometry.cylinderCap a (φ.symm y)).2 + b
    rw [hy]
    exact (hheight _).trans (add_comm _ _)
  have hi := φ.symm.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (φ.map_source hzero)
  apply (isNondegenerateCriticalPointAt_congr_of_eventuallyEq heq).mpr
  apply (isNondegenerateCriticalPointAt_comp_model_iff
    (hg.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hi.contMDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    (hi.mfderivToContinuousLinearEquiv (by simp)).bijective).mpr
  have hpoint : φ.symm (φ 0) = 0 := φ.left_inv hzero
  rw [hpoint]
  exact (isNondegenerateCriticalPointAt_add_const_iff
    (fun y : E => (EuclideanGeometry.cylinderCap a y).2) b 0).mpr
      (isNondegenerateCriticalPointAt_cylinderCap_snd ha)

variable {e : M → F}

theorem isNondegenerateCriticalPointAt_cylinderCap_replacement_of_critical
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    {D : Set M} (hD : IsClosed D) (hφD : φ '' closedBall (0 : E) 1 = D)
    (hfix : EqOn f e Dᶜ)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm)
    (hnd : ∀ y ∉ D, IsCriticalPointAt I (h ∘ e) y → IsNondegenerateCriticalPointAt I (h ∘ e) y)
    {y : M} (hy : IsCriticalPointAt I (h ∘ f) y) :
    IsNondegenerateCriticalPointAt I (h ∘ f) y := by
  have hc := criticalPoints_cylinderCap_replacement φ hballφ hD hφD hfix ha hheight hnear
  have hym : y ∈ criticalPoints I (h ∘ f) := hy
  rw [hc] at hym
  rcases hym with hyold | hycenter
  · have heq : f =ᶠ[nhds y] e := Filter.eventuallyEq_of_mem
      (hD.isOpen_compl.mem_nhds hyold.2) hfix
    exact (isNondegenerateCriticalPointAt_congr_of_eventuallyEq (heq.fun_comp h)).mpr
      (hnd y hyold.2 hyold.1)
  · have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
    have hcenter : φ 0 ∈ D := hφD.subset ⟨0, hzero, rfl⟩
    rw [mem_singleton_iff.mp hycenter]
    exact isNondegenerateCriticalPointAt_cylinderCap_replacement φ (hballφ hzero)
      ha hheight (hnear _ hcenter)

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem injOn_criticalPoints_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    {D : Set M} (hD : IsClosed D) (hφD : φ '' closedBall (0 : E) 1 = D)
    (hfix : EqOn f e Dᶜ)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm)
    (hinj : InjOn (h ∘ e) (criticalPoints I (h ∘ e) \ D))
    (hvalue : b - a ∉ (h ∘ e) '' (criticalPoints I (h ∘ e) \ D)) :
    InjOn (h ∘ f) (criticalPoints I (h ∘ f)) := by
  have hc := criticalPoints_cylinderCap_replacement φ hballφ hD hφD hfix ha hheight hnear
  have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hcenter : φ 0 ∈ D := hφD.subset ⟨0, hzero, rfl⟩
  have hbase : h (f (φ 0)) = b - a := by
    have hv := (hnear _ hcenter).self_of_nhds
    change f (φ 0) = Ψ (EuclideanGeometry.cylinderCap a (φ.symm (φ 0))) at hv
    have hi : φ.symm (φ 0) = 0 := φ.left_inv (hballφ hzero)
    rw [hi, EuclideanGeometry.cylinderCap_zero] at hv
    rw [hv, hheight]
    ring
  intro x hx y hy hxy
  rw [hc] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · apply hinj hx hy
    simpa only [Function.comp_apply, hfix hx.2, hfix hy.2] using hxy
  · have hy' : y = φ 0 := mem_singleton_iff.mp hy
    have hv : h (e x) = b - a := by
      change h (f x) = h (f y) at hxy
      rwa [hfix hx.2, hy', hbase] at hxy
    exact False.elim (hvalue ⟨x, hx, hv⟩)
  · have hx' : x = φ 0 := mem_singleton_iff.mp hx
    have hv : h (e y) = b - a := by
      change h (f x) = h (f y) at hxy
      rw [hx', hbase, hfix hy.2] at hxy
      exact hxy.symm
    exact False.elim (hvalue ⟨y, hy, hv⟩)
  · exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem ncard_criticalPoints_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    {D : Set M} (hD : IsClosed D) (hφD : φ '' closedBall (0 : E) 1 = D)
    (hfix : EqOn f e Dᶜ)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm)
    (hfinite : (criticalPoints I (h ∘ e)).Finite) :
    (criticalPoints I (h ∘ f)).ncard + (criticalPoints I (h ∘ e) ∩ D).ncard =
      (criticalPoints I (h ∘ e)).ncard + 1 := by
  have hc := criticalPoints_cylinderCap_replacement φ hballφ hD hφD hfix ha hheight hnear
  have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hcenter : φ 0 ∈ D := hφD.subset ⟨0, hzero, rfl⟩
  rw [hc, union_singleton, ncard_insert_of_notMem (s := criticalPoints I (h ∘ e) \ D) (fun h => h.2 hcenter)
    hfinite.sdiff]
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (criticalPoints I (h ∘ e)) D hfinite
  omega

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} {f : M → F} {Ψ : E × ℝ → F} {h : F → ℝ} {a b : ℝ}

theorem isLocalMin_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hzero : (0 : E) ∈ φ.source)
    (ha : 0 ≤ a) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : f =ᶠ[nhds (φ 0)] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm) :
    IsLocalMin (h ∘ f) (φ 0) := by
  have hself : f (φ 0) = Ψ (EuclideanGeometry.cylinderCap a (φ.symm (φ 0))) :=
    hnear.self_of_nhds
  have hback : φ.symm (φ 0) = 0 := φ.left_inv hzero
  rw [hback, EuclideanGeometry.cylinderCap_zero] at hself
  have hbase : h (f (φ 0)) = b - a := by
    rw [hself, hheight]
    ring
  filter_upwards [hnear] with y hy
  change h (f (φ 0)) ≤ h (f y)
  rw [hbase, hy]
  change b - a ≤ h (Ψ (EuclideanGeometry.cylinderCap a (φ.symm y)))
  rw [hheight, EuclideanGeometry.cylinderCap_snd]
  nlinarith [mul_nonneg ha (sq_nonneg ‖φ.symm y‖)]

theorem isLocalMax_cylinderCap_replacement
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hzero : (0 : E) ∈ φ.source)
    (ha : a ≤ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : f =ᶠ[nhds (φ 0)] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm) :
    IsLocalMax (h ∘ f) (φ 0) := by
  have hself : f (φ 0) = Ψ (EuclideanGeometry.cylinderCap a (φ.symm (φ 0))) :=
    hnear.self_of_nhds
  have hback : φ.symm (φ 0) = 0 := φ.left_inv hzero
  rw [hback, EuclideanGeometry.cylinderCap_zero] at hself
  have hbase : h (f (φ 0)) = b - a := by
    rw [hself, hheight]
    ring
  filter_upwards [hnear] with y hy
  change h (f y) ≤ h (f (φ 0))
  rw [hbase, hy]
  change h (Ψ (EuclideanGeometry.cylinderCap a (φ.symm y))) ≤ b - a
  rw [hheight, EuclideanGeometry.cylinderCap_snd]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg ‖φ.symm y‖)]

theorem criticalPoints_with_index_cylinderCap_replacement
    {E H M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {F : Type*} {e f : M → F} {Ψ : E × ℝ → F} {h : F → ℝ} {a b : ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h ∘ f))
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hballφ : closedBall (0 : E) 1 ⊆ φ.source)
    {D : Set M} (hD : IsClosed D) (hφD : φ '' closedBall (0 : E) 1 = D)
    (hfix : EqOn f e Dᶜ)
    (ha : a ≠ 0) (hheight : ∀ p, h (Ψ p) = b + p.2)
    (hnear : ∀ y ∈ D, f =ᶠ[nhds y] (Ψ ∘ EuclideanGeometry.cylinderCap a) ∘ φ.symm)
    {k : ℕ} (hk : 0 < k) (hkdim : k < Module.finrank ℝ E) :
    {y | IsCriticalPointAt I (h ∘ f) y ∧ sigNeg (chartHessianAt
      (fun z => h (f ((extChartAt I y).symm z))) (extChartAt I y y)) = k} =
    {y | IsCriticalPointAt I (h ∘ e) y ∧ sigNeg (chartHessianAt
      (fun z => h (e ((extChartAt I y).symm z))) (extChartAt I y y)) = k} \ D := by
  have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hcenter : φ 0 ∈ D := hφD.subset ⟨0, hzero, rfl⟩
  have hnd := isNondegenerateCriticalPointAt_cylinderCap_replacement φ (hballφ hzero)
    ha hheight (hnear _ hcenter)
  have hnindex : sigNeg (chartHessianAt
      (fun z => h (f ((extChartAt I (φ 0)).symm z))) (extChartAt I (φ 0) (φ 0))) ≠ k := by
    rcases le_total 0 a with hapos | haneg
    · have hm := isLocalMin_cylinderCap_replacement φ (hballφ hzero) hapos hheight
        (hnear _ hcenter)
      have hi := minimum_morse_index_eq_zero hf hnd hm
      dsimp only [Function.comp_apply] at hi
      rw [hi]
      exact ne_of_lt hk
    · have hm := isLocalMax_cylinderCap_replacement φ (hballφ hzero) haneg hheight
        (hnear _ hcenter)
      have hi := maximum_morse_index_eq_finrank hf hnd hm
      dsimp only [Function.comp_apply] at hi
      rw [hi]
      exact ne_of_gt hkdim
  have hcrit := criticalPoints_cylinderCap_replacement φ hballφ hD hφD hfix ha hheight hnear
  ext y
  by_cases hy : y ∈ D
  · constructor
    · rintro ⟨hycrit, hyindex⟩
      have hym : y ∈ criticalPoints I (h ∘ f) := hycrit
      rw [hcrit] at hym
      rcases hym with hh | hh
      · exact False.elim (hh.2 hy)
      · exact False.elim (hnindex (mem_singleton_iff.mp hh ▸ hyindex))
    · exact fun hh => False.elim (hh.2 hy)
  · have heq : f =ᶠ[nhds y] e := Filter.eventuallyEq_of_mem
        (hD.isOpen_compl.mem_nhds hy) hfix
    have hcp := isCriticalPointAt_congr_of_eventuallyEq (I := I) (heq.fun_comp h)
    have hess := DifferentialGeometry.Morse.chartHessianAt_eq_of_eventuallyEq_add_const
      (I := I) (f := h ∘ e) (g := h ∘ f) BoundarylessManifold.isInteriorPoint
      (b := 0) (by simpa only [add_zero] using heq.fun_comp h)
    simp only [mem_ofPred_eq, mem_sdiff, hy, not_false_eq_true, and_true]
    dsimp only [Function.comp_apply] at hess
    rw [hcp, hess]

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/CylinderCapReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorse.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_two_morse_cylinderCap_replacements_of_regular_height
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (hinj : InjOn (fun y => e y 2) (criticalPoints (𝓡 2) (fun y => e y 2)))
    {c : ℝ} (hne : ∃ x, e x 2 = c)
    (hr : ∀ x, e x 2 = c → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ x, e x 2 ∈ Icc (c - ε) (c + ε) → ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) ∧
      ∃ R : ℝ, 1 < R ∧ ∃ (η : AddCircle (1 : ℝ) → SphereTwo)
        (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree)
        (b : Fin 2 → ClosedCell 2 → SphereTwo) (σ : ℝ),
        (σ = 1 ∨ σ = -1) ∧ IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
        (∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i)) ∧
        (∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η) ∧
        range (b 0) ∪ range (b 1) = univ ∧ range (b 0) ∩ range (b 1) = range η ∧
        e '' range η = Ψ '' (sphere (0 : Schoenflies.Plane) 1 ×ˢ {0}) ∧
        (∀ p, Ψ p 2 = c + p.2) ∧
        Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
          sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε ∧
        let a : Fin 2 → ℝ := fun i => if i = 0 then σ * ε / 2 else -(σ * ε / 2)
        ∃ (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) Schoenflies.Plane SphereTwo ∞)
          (f : Fin 2 → SphereTwo → EuclideanThree),
          (∀ i, closedBall (0 : Schoenflies.Plane) 1 ⊆ (χ i).source ∧
            χ i '' closedBall (0 : Schoenflies.Plane) 1 = range (b i) ∧
            IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i) ∧
            (∀ x ∈ closedBall (0 : Schoenflies.Plane) 1,
              f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap (a i) x)) ∧
            EqOn (f i) e (range (b i))ᶜ ∧
            (∀ y ∈ range (b i), f i =ᶠ[nhds y]
              (Ψ ∘ EuclideanGeometry.cylinderCap (a i)) ∘ (χ i).symm) ∧
            (∀ x, IsCriticalPointAt (𝓡 2) (fun y => f i y 2) x →
              IsNondegenerateCriticalPointAt (𝓡 2) (fun y => f i y 2) x) ∧
            InjOn (fun y => f i y 2) (criticalPoints (𝓡 2) (fun y => f i y 2)) ∧
            criticalPoints (𝓡 2) (fun y => f i y 2) =
              (criticalPoints (𝓡 2) (fun y => e y 2) \ range (b i)) ∪ {χ i 0} ∧
            (criticalPoints (𝓡 2) (fun y => f i y 2)).ncard +
              (criticalPoints (𝓡 2) (fun y => e y 2) ∩ range (b i)).ncard =
                (criticalPoints (𝓡 2) (fun y => e y 2)).ncard + 1 ∧
            ∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
              Ψ p ∈ e '' (range (b i))ᶜ ↔
                ‖p.1‖ = 1 ∧ 0 < (if i = 0 then σ else -σ) * p.2) ∧
          (criticalPoints (𝓡 2) (fun y => f 0 y 2)).ncard +
            (criticalPoints (𝓡 2) (fun y => f 1 y 2)).ncard =
              (criticalPoints (𝓡 2) (fun y => e y 2)).ncard + 2 ∧
          {p | IsCriticalPointAt (𝓡 2) (fun y => f 0 y 2) p ∧ sigNeg (chartHessianAt
            (fun y => f 0 ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard +
            {p | IsCriticalPointAt (𝓡 2) (fun y => f 1 y 2) p ∧ sigNeg (chartHessianAt
              (fun y => f 1 ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard =
              {p | IsCriticalPointAt (𝓡 2) (fun y => e y 2) p ∧ sigNeg (chartHessianAt
                (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard := by
  classical
  have heh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => e y 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hfinite := DifferentialGeometry.Morse.finite_criticalPoints_of_isCompact heh isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ => mem_univ _) hnd
  let K := criticalPoints (𝓡 2) (fun y => e y 2)
  let W := ((fun y => e y 2) '' K)ᶜ
  have hW : IsOpen W := (hfinite.image (fun y => e y 2)).isClosed.isOpen_compl
  have hcW : c ∈ W := by
    rintro ⟨x, hx, hxc⟩
    exact hr x hxc hx
  obtain ⟨ε, hε, hεW, R, hR, η, Ψ, b, σ, hσ, hη, hb, hbd, hcover, hinter,
    hboundary, hheight, hsphere, χ, f, hf⟩ :=
    exists_two_cylinderCap_replacements_of_regular_height he hne hr hW hcW
  let a : Fin 2 → ℝ := fun i => if i = 0 then σ * ε / 2 else -(σ * ε / 2)
  have hazero (i : Fin 2) : a i ≠ 0 := by
    dsimp [a]
    rcases hσ with hσ | hσ <;> rw [hσ] <;> split_ifs <;> nlinarith
  have haε (i : Fin 2) : |a i| < ε := by
    dsimp [a]
    rcases hσ with hσ | hσ <;> rw [hσ] <;> split_ifs <;>
      simp only [one_mul, neg_one_mul, neg_div, neg_neg, abs_neg] <;>
      rw [abs_of_pos (by linarith : 0 < ε / 2)] <;> linarith
  have hDc (i : Fin 2) : IsClosed (range (b i)) := (isCompact_range (hb i).contMDiff.continuous).isClosed
  have hregular (x : SphereTwo) (hx : e x 2 ∈ Icc (c - ε) (c + ε)) :
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x := by
    intro hc
    exact hεW hx ⟨x, hc, rfl⟩
  have hvalue (i : Fin 2) : c - a i ∉ (fun y => e y 2) '' (K \ range (b i)) := by
    rintro ⟨x, hx, heq⟩
    apply hregular x ?_ hx.1
    change e x 2 = c - a i at heq
    rw [heq]
    have ha := abs_lt.mp (haε i)
    constructor <;> linarith
  have hndf (i : Fin 2) : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => f i y 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => f i y 2) x := by
    intro x hx
    exact isNondegenerateCriticalPointAt_cylinderCap_replacement_of_critical (h := fun z : EuclideanThree => z 2)
      (χ i)
      (hf i).1 (hDc i) (hf i).2.1 (hf i).2.2.2.2.1 (hazero i) hheight
      (hf i).2.2.2.2.2.1 (fun y _ hy => hnd y hy) hx
  have hinjf (i : Fin 2) : InjOn (fun y => f i y 2)
      (criticalPoints (𝓡 2) (fun y => f i y 2)) :=
    injOn_criticalPoints_cylinderCap_replacement (h := fun z : EuclideanThree => z 2)
      (χ i) (hf i).1 (hDc i) (hf i).2.1
      (hf i).2.2.2.2.1 (hazero i) hheight (hf i).2.2.2.2.2.1 (hinj.mono sdiff_subset) (hvalue i)
  have hcrit (i : Fin 2) : criticalPoints (𝓡 2) (fun y => f i y 2) =
      (K \ range (b i)) ∪ {χ i 0} :=
    criticalPoints_cylinderCap_replacement (h := fun z : EuclideanThree => z 2)
      (χ i) (hf i).1 (hDc i) (hf i).2.1
      (hf i).2.2.2.2.1 (hazero i) hheight (hf i).2.2.2.2.2.1
  have hcount (i : Fin 2) : (criticalPoints (𝓡 2) (fun y => f i y 2)).ncard +
      (K ∩ range (b i)).ncard = K.ncard + 1 :=
    ncard_criticalPoints_cylinderCap_replacement (h := fun z : EuclideanThree => z 2)
      (χ i) (hf i).1 (hDc i) (hf i).2.1
      (hf i).2.2.2.2.1 (hazero i) hheight (hf i).2.2.2.2.2.1 hfinite
  have hlevel (y : SphereTwo) (hy : y ∈ range η) : e y 2 = c := by
    obtain ⟨p, hp, heq⟩ := hboundary.subset (mem_image_of_mem e hy)
    have hpzero : p.2 = 0 := hp.2
    rw [← heq, hheight, hpzero, add_zero]
  have hdisj : Disjoint (K ∩ range (b 0)) (K ∩ range (b 1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hr x (hlevel x (hinter.subset ⟨hx.2, hy.2⟩)) hx.1
  have hunion : (K ∩ range (b 0)) ∪ (K ∩ range (b 1)) = K := by
    rw [← inter_union_distrib_left, hcover, inter_univ]
  have hpartition : (K ∩ range (b 0)).ncard + (K ∩ range (b 1)).ncard = K.ncard := by
    rw [← ncard_union_eq hdisj (hfinite.inter_of_left _) (hfinite.inter_of_left _), hunion]
  refine ⟨ε, hε, hregular, R, hR, η, Ψ, b, σ, hσ, hη, hb, hbd, hcover, hinter,
    hboundary, hheight, hsphere, χ, f, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1, (hf i).2.2.2.1,
      (hf i).2.2.2.2.1, (hf i).2.2.2.2.2.1, hndf i, hinjf i, hcrit i, hcount i, (hf i).2.2.2.2.2.2⟩
  · have h₀ := hcount 0
    have h₁ := hcount 1
    dsimp only [K, criticalPoints] at h₀ h₁ hpartition ⊢
    omega
  · let S (g : SphereTwo → EuclideanThree) : Set SphereTwo :=
      {p | IsCriticalPointAt (𝓡 2) (fun y => g y 2) p ∧ sigNeg (chartHessianAt
        (fun y => g ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}
    change (S (f 0)).ncard + (S (f 1)).ncard = (S e).ncard
    have heuler := ncard_criticalPoints_sphere_two heh hnd hinj
    change (criticalPoints (𝓡 2) (fun y => e y 2)).ncard = 2 + 2 * (S e).ncard at heuler
    have hfh (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => f i y 2) :=
      (EuclideanSpace.proj 2).contMDiff.comp (hf i).2.2.1.contMDiff
    have heulerf (i : Fin 2) := ncard_criticalPoints_sphere_two (hfh i) (hndf i) (hinjf i)
    have h₀ := hcount 0
    have h₁ := hcount 1
    have heuler₀ := heulerf 0
    have heuler₁ := heulerf 1
    change (criticalPoints (𝓡 2) (fun y => f 0 y 2)).ncard =
      2 + 2 * (S (f 0)).ncard at heuler₀
    change (criticalPoints (𝓡 2) (fun y => f 1 y 2)).ncard =
      2 + 2 * (S (f 1)).ncard at heuler₁
    dsimp only [K, criticalPoints] at h₀ h₁ hpartition heuler heuler₀ heuler₁
    omega

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorse.lean ======
