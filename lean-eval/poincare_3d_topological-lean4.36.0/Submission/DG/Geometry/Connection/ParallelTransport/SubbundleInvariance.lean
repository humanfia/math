-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricCompatibility/AlongCurve.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/VectorBundle.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/InvariantSet.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Piecewise.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Hom.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/SubbundleInvariance.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Geometry.Connection.AlongCurve
import Mathlib.Topology.UnitInterval
import Submission.DG.Analysis.ODE.Flow.BundleLinearODE
import Submission.DG.Bundle.PartialMfderiv.TimeDerivative
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Connection.AlongCurveHom
import Submission.DG.Bundle.Equiv
import Submission.DG.Geometry.Connection.SubbundleRestriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/AlongCurve.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

omit [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I 1 F V] in
private theorem differentiableWithinAt_coord_along
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)}
    {J : Set ℝ} {t : ℝ} (he : γ t ∈ e.baseSet)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J t) :
    DifferentiableWithinAt ℝ (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) J t := by
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ
  apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
  apply h.2.congr_of_eventuallyEq
  · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
  · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z t)

theorem IsMetricCompatible.derivAlongWithin_inner
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J t)
    (hW : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, W s⟩ : TotalSpace F V)) J t) :
    derivWithin (fun s => inner ℝ (Z s) (W s)) J t =
      inner ℝ (cov.derivAlongWithin γ Z J t) (W t) +
        inner ℝ (Z t) (cov.derivAlongWithin γ W J t) := by
  classical
  by_cases hJ : UniqueDiffWithinAt ℝ J t
  swap
  · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hJ,
      cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ Z hJ,
      cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ W hJ,
      inner_zero_left, inner_zero_right, zero_add]
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t)
  let z : ℝ → F := fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)
  let w : ℝ → F := fun s => e.continuousLinearMapAt ℝ (γ s) (W s)
  let B : M → F →L[ℝ] F →L[ℝ] ℝ := fun x =>
    (innerSL ℝ : V x →L[ℝ] V x →L[ℝ] ℝ).bilinearComp (e.symmL ℝ x) (e.symmL ℝ x)
  have hsection (v : F) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, e.symmL ℝ x v⟩ : TotalSpace F V)) (γ t) := by
    rw [e.contMDiffAt_section_iff he]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with x hx
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
    exact e.continuousLinearMapAt_symmL hx v
  have hB : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) 1 B (γ t) := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    apply contMDiffAt_clm_of_pointwise
    intro u
    exact (hsection v).inner_bundle (hsection u)
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J t :=
    ((e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).1
  have hBdiff : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) B (γ t) :=
    hB.mdifferentiableAt (by simp)
  have hBcomp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)
      (fun s => B (γ s)) J t := hBdiff.comp_mdifferentiableWithinAt t hγ
  have hBγ : DifferentiableWithinAt ℝ (fun s => B (γ s)) J t := by
    rwa [mdifferentiableWithinAt_iff_differentiableWithinAt] at hBcomp
  have hz := differentiableWithinAt_coord_along e he hZ
  have hw := differentiableWithinAt_coord_along e he hW
  have heq : (fun s => inner ℝ (Z s) (W s)) =ᶠ[𝓝[J] t]
      (fun s => B (γ s) (z s) (w s)) := by
    filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    simp only [B, z, w, ContinuousLinearMap.bilinearComp_apply,
      e.symmL_continuousLinearMapAt hs, innerSL_apply_apply]
  have heq₀ : inner ℝ (Z t) (W t) = B (γ t) (z t) (w t) := by
    simp only [B, z, w, ContinuousLinearMap.bilinearComp_apply,
      e.symmL_continuousLinearMapAt he, innerSL_apply_apply]
  have hD : derivWithin (fun s => inner ℝ (Z s) (W s)) J t =
      derivWithin (fun s => B (γ s)) J t (z t) (w t) +
        B (γ t) (derivWithin z J t) (w t) + B (γ t) (z t) (derivWithin w J t) := by
    rw [heq.derivWithin_eq heq₀, derivWithin_clm_apply (hBγ.clm_apply hz) hw,
      derivWithin_clm_apply hBγ hz, add_apply]
  let X := mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1)
  have hfixed : derivWithin (fun s => B (γ s)) J t (z t) (w t) =
      mvfderiv I (fun x => B x (z t) (w t)) (γ t) X := by
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => B x (z t) (w t)) (γ t) :=
      ((hsection (z t)).inner_bundle (hsection (w t))).mdifferentiableAt (by simp)
    have h := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ =>
      L ((NormedSpace.fromTangentSpace t).symm 1))
      (mvfderiv_comp_mfderivWithin t hf hγ hJ.uniqueMDiffWithinAt)
    rw [DifferentialGeometry.mvfderivWithin_model_apply_eq_fderivWithin] at h
    change derivWithin (fun s => B (γ s) (z t) (w t)) J t = _ at h
    rw [derivWithin_clm_apply (hBγ.clm_apply (differentiableWithinAt_const (z t)))
      (differentiableWithinAt_const (w t)),
      derivWithin_clm_apply hBγ (differentiableWithinAt_const (z t))] at h
    simp only [derivWithin_fun_const, Pi.zero_apply, map_zero, add_zero] at h
    exact h
  have hcon (v : F) : cov (fun x => e.symmL ℝ x v) (γ t) X =
      e.symmL ℝ (γ t) (cov.connectionForm e (γ t) X v) := by
    rw [cov.connectionForm_apply e he]
    exact (e.symmL_continuousLinearMapAt he _).symm
  have hmetric := hcov.mvfderiv_inner_eq
    (Function.update (fun x => (0 : TangentSpace I x)) (γ t) X)
    ((hsection (z t)).mdifferentiableAt (by simp))
    ((hsection (w t)).mdifferentiableAt (by simp))
  simp only [Function.update_self, hcon] at hmetric
  change mvfderiv I (fun x => B x (z t) (w t)) (γ t) X =
    B (γ t) (cov.connectionForm e (γ t) X (z t)) (w t) +
      B (γ t) (z t) (cov.connectionForm e (γ t) X (w t)) at hmetric
  have hz₀ : e.symmL ℝ (γ t) (z t) = Z t := e.symmL_continuousLinearMapAt he (Z t)
  have hw₀ : e.symmL ℝ (γ t) (w t) = W t := e.symmL_continuousLinearMapAt he (W t)
  rw [cov.derivAlongWithin_eq e he hZ, cov.derivAlongWithin_eq e he hW, ← hz₀, ← hw₀]
  simp only [e.continuousLinearMapAt_symmL he]
  change derivWithin (fun s => inner ℝ (Z s) (W s)) J t =
    B (γ t) (derivWithin z J t + cov.connectionForm e (γ t) X (z t)) (w t) +
      B (γ t) (z t) (derivWithin w J t + cov.connectionForm e (γ t) X (w t))
  rw [hD, hfixed, hmetric]
  simp only [map_add, add_apply]
  ring

theorem IsMetricCompatible.inner_eq_of_parallel
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {J : Set ℝ} (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, W s⟩ : TotalSpace F V)) J)
    (hZpar : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWpar : ∀ t ∈ J, cov.derivAlongWithin γ W J t = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    inner ℝ (Z s) (W s) = inner ℝ (Z t) (W t) := by
  have hdiff : DifferentiableOn ℝ (fun r => inner ℝ (Z r) (W r)) J := by
    simpa only [mdifferentiableOn_iff_differentiableOn] using hZ.inner_bundle hW
  have hbound : ∀ r ∈ J, ‖derivWithin (fun q => inner ℝ (Z q) (W q)) J r‖ ≤ 0 := by
    intro r hr
    rw [hcov.derivAlongWithin_inner (hZ r hr) (hW r hr), hZpar r hr, hWpar r hr]
    simp only [inner_zero_left, inner_zero_right, zero_add, norm_zero, le_refl]
  have h := hJ.norm_image_sub_le_of_norm_derivWithin_le hdiff hbound ht hs
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/AlongCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/VectorBundle.lean ======
section


noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [BoundarylessManifold IP P]

private theorem exists_parallel_transport_in_trivialization_on_Icc_of_lt
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {a b t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun p : ℝ × P => γ p.1 p.2) (Icc a b ×ˢ univ))
    (he : ∀ t ∈ Icc a b, ∀ p : P, γ t p ∈ e.baseSet) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
            TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
            (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
        ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0 := by
  classical
  let A : ℝ → P → F →L[ℝ] F := fun t p =>
    -cov.connectionForm e (γ t p)
      (mfderivWithin 𝓘(ℝ, ℝ) I (fun s => γ s p) (Icc a b) t
        ((NormedSpace.fromTangentSpace t).symm 1))
  have hvelocity := hγ.time_mfderivWithin (m := ∞) (uniqueDiffOn_Icc hab) (by simp)
  have hAcoord : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun p : ℝ × P => A p.1 p.2) (Icc a b ×ˢ univ) :=
    ((cov.contMDiffOn_connectionForm hcov e).comp hvelocity
      (fun p hp => he p.1 hp.1 p.2)).neg
  have hAbundle : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) (IP.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × P => (⟨p.2, A p.1 p.2⟩ : TotalSpace (F →L[ℝ] F)
        (fun x => Trivial P F x →L[ℝ] Trivial P F x))) (Icc a b ×ˢ univ) := by
    intro p hp
    rw [contMDiffWithinAt_hom_bundle]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hAcoord p hp
  obtain ⟨Φ, hΦ₀, hΦbundle, hΦinvbundle, hΦode, _, hΦinverse, _⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_fiberwise_linear_ode_solution_on_Icc
      (I := IP) (F := F) (V := Trivial P F) ht₀ A hAbundle
  change ℝ → P → F →L[ℝ] F at Φ
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun p : ℝ × P => (Φ p.1 p.2 : F →L[ℝ] F)) (Icc a b ×ˢ univ) := by
    intro p hp
    have h := hΦbundle p hp
    rw [contMDiffWithinAt_hom_bundle] at h
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h.2
  have hΦinv : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun p : ℝ × P => ((Φ p.1 p.2).inverse : F →L[ℝ] F)) (Icc a b ×ˢ univ) := by
    intro p hp
    have h := hΦinvbundle p hp
    rw [contMDiffWithinAt_hom_bundle] at h
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h.2
  let L (t : ℝ) (p : P) : V (γ t₀ p) →L[ℝ] V (γ t p) :=
    (e.symmL ℝ (γ t p)).comp ((Φ t p).comp (e.continuousLinearMapAt ℝ (γ t₀ p)))
  let K (t : ℝ) (p : P) : V (γ t p) →L[ℝ] V (γ t₀ p) :=
    (e.symmL ℝ (γ t₀ p)).comp
      ((Φ t p).inverse.comp (e.continuousLinearMapAt ℝ (γ t p)))
  have hKL (t : ℝ) (ht : t ∈ Icc a b) (p : P) : Function.LeftInverse (K t p) (L t p) := by
    intro v
    simp only [K, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL (he t ht p),
      (hΦinverse t ht p _).1, e.symmL_continuousLinearMapAt (he t₀ ht₀ p)]
  have hLK (t : ℝ) (ht : t ∈ Icc a b) (p : P) : Function.RightInverse (K t p) (L t p) := by
    intro v
    simp only [K, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL (he t₀ ht₀ p),
      (hΦinverse t ht p _).2, e.symmL_continuousLinearMapAt (he t ht p)]
  let T (t : ℝ) (p : P) : V (γ t₀ p) ≃L[ℝ] V (γ t p) :=
    if ht : t ∈ Icc a b then
      ContinuousLinearEquiv.equivOfInverse (L t p) (K t p) (hKL t ht p) (hLK t ht p)
    else
      (VectorBundle.continuousLinearEquivAt ℝ F V (γ t₀ p)).trans
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ t p)).symm
  have hT (t : ℝ) (ht : t ∈ Icc a b) (p : P) (v : V (γ t₀ p)) :
      T t p v = e.symmL ℝ (γ t p) (Φ t p (e.continuousLinearMapAt ℝ (γ t₀ p) v)) := by
    simp only [T, dite_eq_left ht, ContinuousLinearEquiv.equivOfInverse_apply, L,
      ContinuousLinearMap.comp_apply]
  have hTinv (t : ℝ) (ht : t ∈ Icc a b) (p : P) (v : V (γ t p)) :
      (T t p).symm v =
        e.symmL ℝ (γ t₀ p) ((Φ t p).inverse (e.continuousLinearMapAt ℝ (γ t p) v)) := by
    simp only [T, dite_eq_left ht, ContinuousLinearEquiv.symm_equivOfInverse,
      ContinuousLinearEquiv.equivOfInverse_apply, K, ContinuousLinearMap.comp_apply]
  have hsmooth (B : ℝ → P → F →L[ℝ] F)
      (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F →L[ℝ] F) ∞
        (fun p : ℝ × P => B p.1 p.2) (Icc a b ×ˢ univ))
      (δ : ℝ → P → M)
      (hδ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
        (fun p : ℝ × P => δ p.1 p.2) (Icc a b ×ˢ univ))
      (heδ : ∀ t ∈ Icc a b, ∀ p : P, δ t p ∈ e.baseSet) :
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨δ q.1.1 q.1.2, e.symmL ℝ (δ q.1.1 q.1.2) (B q.1.1 q.1.2 q.2)⟩ :
            TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) := by
    have hbase : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) I ∞
        (fun q : (ℝ × P) × F => δ q.1.1 q.1.2) ((Icc a b ×ˢ univ) ×ˢ univ) :=
      hδ.comp (f := fun q : (ℝ × P) × F => q.1)
        contMDiffOn_fst (fun _ hq => hq.1)
    have hval : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
        (fun q : (ℝ × P) × F => B q.1.1 q.1.2 q.2) ((Icc a b ×ˢ univ) ×ˢ univ) :=
      (hB.comp (f := fun q : (ℝ × P) × F => q.1) (s := (Icc a b ×ˢ univ) ×ˢ univ)
      contMDiffOn_fst (fun _ hq => hq.1)).clm_apply contMDiffOn_snd
    have h := e.contMDiffOn_symm.comp (hbase.prodMk hval)
      (fun q hq => e.mem_target.mpr (heδ q.1.1 hq.1.1 q.1.2))
    apply h.congr
    intro q hq
    dsimp only [Function.comp_apply]
    rw [e.symmL_apply (heδ q.1.1 hq.1.1 q.1.2),
      e.mk_symm (heδ q.1.1 hq.1.1 q.1.2)]
  have hTsmooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × P) × F =>
        (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
          TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) := by
    apply (hsmooth Φ hΦ γ hγ he).congr
    intro q hq
    congr 1
    rw [hT q.1.1 hq.1.1 q.1.2, e.continuousLinearMapAt_symmL (he t₀ ht₀ q.1.2)]
  have hγ₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun p : ℝ × P => γ t₀ p.2) (Icc a b ×ˢ univ) :=
    hγ.comp (f := fun p : ℝ × P => (t₀, p.2))
      (contMDiffOn_const.prodMk contMDiffOn_snd) (fun _ _ => ⟨ht₀, mem_univ _⟩)
  have hTinvsmooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × P) × F =>
        (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
          (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
      ((Icc a b ×ˢ univ) ×ˢ univ) := by
    apply (hsmooth (fun t p => (Φ t p).inverse) hΦinv (fun _ p => γ t₀ p) hγ₀
      (fun _ _ p => he t₀ ht₀ p)).congr
    intro q hq
    congr 1
    rw [hTinv q.1.1 hq.1.1 q.1.2, e.continuousLinearMapAt_symmL (he q.1.1 hq.1.1 q.1.2)]
  refine ⟨T, ?_, hTsmooth, hTinvsmooth, ?_⟩
  · intro p v
    rw [hT t₀ ht₀ p v, hΦ₀ p, ContinuousLinearMap.id_apply,
      e.symmL_continuousLinearMapAt (he t₀ ht₀ p)]
  · intro p v t ht
    let v₀ := e.continuousLinearMapAt ℝ (γ t₀ p) v
    have hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun s => (⟨γ s p, T s p v⟩ : TotalSpace F V)) (Icc a b) t := by
      have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ)
          ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) ∞
          (fun s : ℝ => ((s, p), v₀)) (Icc a b) t :=
        (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const).prodMk contMDiffWithinAt_const
      have h := (hTsmooth ((t, p), v₀) ⟨⟨ht, mem_univ p⟩, mem_univ v₀⟩).comp
        (f := fun s : ℝ => ((s, p), v₀)) t harg
        (fun s hs => ⟨⟨hs, mem_univ p⟩, mem_univ v₀⟩)
      have h' := h.mdifferentiableWithinAt (by simp)
      simpa only [Function.comp_def, v₀, e.symmL_continuousLinearMapAt (he t₀ ht₀ p)] using h'
    have hcoord (s : ℝ) (hs : s ∈ Icc a b) :
        e.continuousLinearMapAt ℝ (γ s p) (T s p v) = Φ s p v₀ := by
      rw [hT s hs p v, e.continuousLinearMapAt_symmL (he s hs p)]
    have hD := (hΦode p v₀ t ht).congr hcoord (hcoord t ht)
    rw [cov.derivAlongWithin_eq e (he t ht p) hZ,
      hD.derivWithin (uniqueDiffOn_Icc hab t ht), hcoord t ht]
    simp only [A, neg_apply, neg_add_cancel, map_zero]

private theorem exists_parallel_transport_in_trivialization_on_closed_interval
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun p : ℝ × P => γ p.1 p.2) (Icc a b ×ˢ univ))
    (he : ∀ t ∈ Icc a b, ∀ p : P, γ t p ∈ e.baseSet) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
            TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
            (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
        ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0 := by
  rcases lt_or_eq_of_le (ht₀.1.trans ht₀.2) with hab | hab
  · exact exists_parallel_transport_in_trivialization_on_Icc_of_lt cov hcov e hab ht₀ hγ he
  · subst b
    have hta : t₀ = a := le_antisymm ht₀.2 ht₀.1
    subst t₀
    simp only [Icc_self] at hγ he ⊢
    let T (t : ℝ) (p : P) : V (γ a p) ≃L[ℝ] V (γ t p) :=
      (VectorBundle.continuousLinearEquivAt ℝ F V (γ a p)).trans
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ t p)).symm
    have hT (p : P) : T a p = ContinuousLinearEquiv.refl ℝ (V (γ a p)) := by
      ext v
      simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.refl_apply]
    have hsmooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ q.1.1 q.1.2, e.symmL ℝ (γ q.1.1 q.1.2) q.2⟩ : TotalSpace F V))
        (({a} ×ˢ univ) ×ˢ univ) := by
      have hbase : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) I ∞
          (fun q : (ℝ × P) × F => γ q.1.1 q.1.2) (({a} ×ˢ univ) ×ˢ univ) :=
        hγ.comp (f := fun q : (ℝ × P) × F => q.1)
          contMDiffOn_fst (fun _ hq => hq.1)
      have h := e.contMDiffOn_symm.comp (hbase.prodMk contMDiffOn_snd)
        (fun q hq => e.mem_target.mpr (he q.1.1 hq.1.1 q.1.2))
      apply h.congr
      intro q hq
      dsimp only [Function.comp_apply]
      rw [e.symmL_apply (he q.1.1 hq.1.1 q.1.2), e.mk_symm (he q.1.1 hq.1.1 q.1.2)]
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro p v
      rw [hT, ContinuousLinearEquiv.refl_apply]
    · apply hsmooth.congr
      rintro ⟨⟨t, p⟩, v⟩ hq
      have ht : t = a := hq.1.1
      subst t
      simp only [hT, ContinuousLinearEquiv.refl_apply]
    · apply hsmooth.congr
      rintro ⟨⟨t, p⟩, v⟩ hq
      have ht : t = a := hq.1.1
      subst t
      rw [hT]
      rfl
    · intro p v t ht
      have ht' : t = a := ht
      subst t
      exact cov.derivAlongWithin_singleton (fun s => γ s p) (fun s => T s p v) a

end CovariantDerivative


namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem continuousOn_connectionForm_curve
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (he : ∀ t ∈ J, γ t ∈ e.baseSet) :
    ContinuousOn (fun t => cov.connectionForm e (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))) J := by
  have hγprod : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1
      (fun q : ℝ × ℝ => γ q.1) (J ×ˢ univ) :=
    hγ.comp contMDiffOn_fst (fun _ hq => hq.1)
  have hvelocity := (hγprod.time_mfderivWithin (m := 0) (n := 1)
    (I := 𝓘(ℝ, ℝ)) (I' := I) (γ := fun t (_ : ℝ) => γ t) hJ (by simp)).continuousOn
  have hAprod : ContinuousOn (fun q : ℝ × ℝ => cov.connectionForm e (γ q.1)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ J q.1
        ((NormedSpace.fromTangentSpace q.1).symm 1))) (J ×ˢ univ) :=
    (((cov.contMDiffOn_connectionForm hcov e).continuousOn).comp hvelocity
      (fun q hq => he q.1 hq.1) :)
  exact hAprod.comp (f := fun t : ℝ => (t, (0 : ℝ)))
    (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
    (fun _ ht => ⟨ht, mem_univ 0⟩)

theorem exists_parallel_section_in_trivialization_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (he : ∀ t ∈ Icc a b, γ t ∈ e.baseSet) (v₀ : V (γ t₀)) :
    ∃ Z : ∀ t : ℝ, V (γ t), Z t₀ = v₀ ∧
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b) ∧
      ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0 := by
  rcases lt_or_eq_of_le (ht₀.1.trans ht₀.2) with hab | hab
  swap
  · subst b
    have ht : t₀ = a := le_antisymm ht₀.2 ht₀.1
    subst t₀
    let Z : ∀ t, V (γ t) := fun t =>
      e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ a) v₀)
    refine ⟨Z, e.symmL_continuousLinearMapAt (he a (by simp)) v₀, ?_, ?_⟩
    · intro t ht
      simp only [Icc_self, mem_singleton_iff] at ht
      subst t
      apply (mdifferentiableWithinAt_const (c := (⟨γ a, Z a⟩ : TotalSpace F V))).congr
      · intro s hs
        have hs' : s = a := by simpa only [Icc_self, mem_singleton_iff] using hs
        subst s
        rfl
      · rfl
    · intro t ht
      simp only [Icc_self, mem_singleton_iff] at ht
      subst t
      simpa only [Icc_self] using cov.derivAlongWithin_singleton γ Z a
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A : ℝ → F →L[ℝ] F := fun t => -cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t ((NormedSpace.fromTangentSpace t).symm 1))
  have hA : ContinuousOn A (Icc a b) :=
    (continuousOn_connectionForm_curve cov hcov e (uniqueDiffOn_Icc hab) hγ he).neg
  obtain ⟨Y, hY₀, hY⟩ := DifferentialGeometry.Analysis.ODE.Flow.exists_linear_ode_solution_on_interval
    ordConnected_Icc ht₀ hA (e.continuousLinearMapAt ℝ (γ t₀) v₀)
  let Z : ∀ t, V (γ t) := fun t => e.symmL ℝ (γ t) (Y t)
  have hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b) := by
    have hYdiff : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Y (Icc a b) := by
      intro t ht
      rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact (hY t ht).differentiableWithinAt
    have h := (e.contMDiffOn_symm (n := ∞)).mdifferentiableOn (by simp) |>.comp
      ((hγ.mdifferentiableOn (by simp)).prodMk hYdiff)
      (fun t ht => e.mem_target.mpr (he t ht))
    apply h.congr
    intro t ht
    dsimp only [Function.comp_apply, Z]
    rw [e.symmL_apply (he t ht), e.mk_symm (he t ht)]
  refine ⟨Z, ?_, hZ, ?_⟩
  · change e.symmL ℝ (γ t₀) (Y t₀) = v₀
    rw [hY₀, e.symmL_continuousLinearMapAt (he t₀ ht₀)]
  · intro t ht
    have hcoord (s : ℝ) (hs : s ∈ Icc a b) :
        e.continuousLinearMapAt ℝ (γ s) (Z s) = Y s :=
      e.continuousLinearMapAt_symmL (he s hs) (Y s)
    have hD := (hY t ht).congr hcoord (hcoord t ht)
    rw [cov.derivAlongWithin_eq e (he t ht) (hZ t ht),
      hD.derivWithin (uniqueDiffOn_Icc hab t ht), hcoord t ht]
    simp only [A, neg_apply, neg_add_cancel, map_zero]

private theorem parallel_section_eq_in_trivialization_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {a b t₀ : ℝ}
    {Z W : ∀ t : ℝ, V (γ t)} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (he : ∀ t ∈ Icc a b, γ t ∈ e.baseSet)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ Icc a b, Z t = W t := by
  rcases lt_or_eq_of_le (ht₀.1.trans ht₀.2) with hab | hab
  swap
  · intro t ht
    have htt₀ : t = t₀ := by linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    subst t
    exact hinit
  let A : ℝ → F →L[ℝ] F := fun t => -cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t ((NormedSpace.fromTangentSpace t).symm 1))
  have hA : ContinuousOn A (Icc a b) :=
    (continuousOn_connectionForm_curve cov hcov e (uniqueDiffOn_Icc hab) hγ he).neg
  have hode (U : ∀ t : ℝ, V (γ t))
      (hU : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, U t⟩ : TotalSpace F V)) (Icc a b))
      (hUpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ U (Icc a b) t = 0)
      (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => e.continuousLinearMapAt ℝ (γ s) (U s))
        (A t (e.continuousLinearMapAt ℝ (γ t) (U t))) (Icc a b) t := by
    have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, U s⟩ : TotalSpace F V)) (e.mem_source.mpr (he t ht))).mp (hU t ht)
    have hcoord : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
        (fun s => e.continuousLinearMapAt ℝ (γ s) (U s)) (Icc a b) t := by
      apply hc.2.congr_of_eventuallyEq
      · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
          (e.open_baseSet.mem_nhds (he t ht))] with s hs
        exact e.continuousLinearMapAt_apply_of_mem ℝ hs (U s)
      · exact e.continuousLinearMapAt_apply_of_mem ℝ (he t ht) (U t)
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hcoord
    have hd := cov.derivAlongWithin_coord e (he t ht) (hU t ht)
    rw [hUpar t ht, map_zero] at hd
    have hv : derivWithin (fun s => e.continuousLinearMapAt ℝ (γ s) (U s)) (Icc a b) t =
        A t (e.continuousLinearMapAt ℝ (γ t) (U t)) := by
      exact eq_neg_of_add_eq_zero_left hd.symm
    rw [← hv]
    exact hcoord.hasDerivWithinAt
  have hunique := DifferentialGeometry.Analysis.ODE.Flow.linear_ode_unique_on_Icc ht₀ hA
    (hode Z hZ hZpar) (hode W hW hWpar)
    (congrArg (e.continuousLinearMapAt ℝ (γ t₀)) hinit)
  intro t ht
  have h := congrArg (e.symmL ℝ (γ t)) (hunique ht)
  simpa only [e.symmL_continuousLinearMapAt (he t ht)] using h

private theorem parallel_endpoint_eq_iff_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b : ℝ} {Z W : ∀ t : ℝ, V (γ t)} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0) :
    (Z b = W b) ↔ Z a = W a := by
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t) ⁻¹' (trivializationAt F V x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt F V x).open_baseSet.preimage hγ.continuousOn.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, mem_baseSet_trivializationAt F V (γ t)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) : (Z (τ (n + 1)) = W (τ (n + 1))) ↔ Z (τ n) = W (τ n) := by
    obtain ⟨x, hx⟩ := hτ n
    let e := trivializationAt F V x
    have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
      ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
    have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t ∈ e.baseSet := by
      intro t ht
      exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
    have hZsmall : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ),
        cov.derivAlongWithin γ Z (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t = 0 := fun t ht =>
      cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht))
    have hWsmall : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ),
        cov.derivAlongWithin γ W (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t = 0 := fun t ht =>
      cov.derivAlongWithin_eq_zero_mono (hW t (hsub ht)) hsub (hWpar t (hsub ht))
    have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
    constructor
    · intro hi
      exact cov.parallel_section_eq_in_trivialization_on_Icc hcov e (right_mem_Icc.mpr hle)
        (hγ.mono hsub) he (hZ.mono hsub) (hW.mono hsub) hZsmall hWsmall hi
        (τ n) (left_mem_Icc.mpr hle)
    · intro hi
      exact cov.parallel_section_eq_in_trivialization_on_Icc hcov e (left_mem_Icc.mpr hle)
        (hγ.mono hsub) he (hZ.mono hsub) (hW.mono hsub) hZsmall hWsmall hi
        (τ (n + 1)) (right_mem_Icc.mpr hle)
  have hall (n : ℕ) : (Z (τ n) = W (τ n)) ↔ Z (τ 0) = W (τ 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).trans ih
  have hb := congrArg (fun t : ℝ => Z t = W t) (hN N le_rfl)
  have ha := congrArg (fun t : ℝ => Z t = W t) hτ₀
  exact (Iff.of_eq hb).symm.trans ((hall N).trans (Iff.of_eq ha))

theorem parallel_section_eq_on_interval
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} {Z W : ∀ t : ℝ, V (γ t)}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) J)
    (hZpar : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWpar : ∀ t ∈ J, cov.derivAlongWithin γ W J t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ J, Z t = W t := by
  have hpair {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ J) (hd : d ∈ J) :
      (Z d = W d) ↔ Z c = W c := by
    have hsub : Icc c d ⊆ J := hJ.out' hc hd
    exact parallel_endpoint_eq_iff_on_Icc cov hcov hcd (hγ.mono hsub)
      (hZ.mono hsub) (hW.mono hsub)
      (fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht)))
      (fun t ht => cov.derivAlongWithin_eq_zero_mono (hW t (hsub ht)) hsub (hWpar t (hsub ht)))
  intro t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · exact (hpair htt₀ ht ht₀).mp hinit
  · exact (hpair ht₀t ht₀ ht).mpr hinit

theorem parallel_section_eq_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b t₀ : ℝ} {Z W : ∀ t : ℝ, V (γ t)} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ Icc a b, Z t = W t :=
  cov.parallel_section_eq_on_interval hcov ordConnected_Icc ht₀ hγ hZ hW hZpar hWpar hinit

private theorem exists_parallel_transport_on_Icc_of_left_endpoint
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) :
    ∃ T : ∀ t : ℝ, V (γ a) ≃L[ℝ] V (γ t),
      (∀ v : V (γ a), T a v = v) ∧
      (∀ v : V (γ a), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b)) ∧
      ∀ v : V (γ a), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun s => T s v) (Icc a b) t = 0 := by
  classical
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t) ⁻¹' (trivializationAt F V x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt F V x).open_baseSet.preimage hγ.continuousOn.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, mem_baseSet_trivializationAt F V (γ t)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) :
      ∃ T : ∀ t : ℝ, V (γ a) ≃L[ℝ] V (γ t),
        (∀ v : V (γ a), T a v = v) ∧
        (∀ v : V (γ a), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
          (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a (τ n : ℝ))) ∧
        ∀ v : V (γ a), ∀ t ∈ Icc a (τ n : ℝ),
          cov.derivAlongWithin γ (fun s => T s v) (Icc a (τ n : ℝ)) t = 0 := by
    induction n with
    | zero =>
      rw [hτ₀, Icc_self]
      let T (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) :=
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ a)).trans
          (VectorBundle.continuousLinearEquivAt ℝ F V (γ t)).symm
      refine ⟨T, ?_, ?_, ?_⟩
      · intro v
        simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
      · intro v t ht
        have hta : t = a := ht
        subst t
        apply (mdifferentiableWithinAt_const (c := (⟨γ a, T a v⟩ : TotalSpace F V))).congr
        · intro s hs
          have hsa : s = a := hs
          subst s
          rfl
        · rfl
      · intro v t ht
        have hta : t = a := ht
        subst t
        exact cov.derivAlongWithin_singleton γ (fun s => T s v) a
    | succ n ih =>
      obtain ⟨T, hT₀, hTdiff, hTpar⟩ := ih
      obtain ⟨x, hx⟩ := hτ n
      let e := trivializationAt F V x
      have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
      have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
        ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
      have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t ∈ e.baseSet := by
        intro t ht
        exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
      have hγprod : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun q : ℝ × ℝ => γ q.1) (Icc (τ n : ℝ) (τ (n + 1) : ℝ) ×ˢ univ) :=
        (hγ.mono hsub).comp contMDiffOn_fst (fun _ hq => hq.1)
      obtain ⟨S, hS₀, hSsmooth, _, hSpar⟩ :=
        cov.exists_parallel_transport_in_trivialization_on_closed_interval
          (IP := 𝓘(ℝ, ℝ)) (γ := fun t (_ : ℝ) => γ t) hcov e (left_mem_Icc.mpr hle)
          hγprod (fun t ht _ => he t ht)
      let R (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) := (T (τ n)).trans (S t 0)
      have hR₀ (v : V (γ a)) : R (τ n) v = T (τ n) v := hS₀ 0 (T (τ n) v)
      have hRdiff (v : V (γ a)) : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
          (fun t => (⟨γ t, R t v⟩ : TotalSpace F V)) (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) := by
        intro t ht
        let v₀ := e.continuousLinearMapAt ℝ (γ (τ n)) (T (τ n) v)
        have harg : ContMDiffWithinAt 𝓘(ℝ, ℝ)
            ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) ∞
            (fun s : ℝ => ((s, (0 : ℝ)), v₀))
            (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t :=
          (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const).prodMk contMDiffWithinAt_const
        have h := (hSsmooth ((t, 0), v₀) ⟨⟨ht, mem_univ 0⟩, mem_univ v₀⟩).comp
          (f := fun s : ℝ => ((s, (0 : ℝ)), v₀)) t harg
          (fun _ hs => ⟨⟨hs, mem_univ 0⟩, mem_univ v₀⟩)
        have h' := h.mdifferentiableWithinAt (by simp)
        simpa only [Function.comp_def, v₀, R, ContinuousLinearEquiv.trans_apply,
          e.symmL_continuousLinearMapAt (he (τ n) (left_mem_Icc.mpr hle))] using h'
      let U (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) := if t ≤ τ n then T t else R t
      have hU (v : V (γ a)) :
          MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
            (fun t => (⟨γ t, U t v⟩ : TotalSpace F V)) (Icc a (τ (n + 1) : ℝ)) ∧
          ∀ t ∈ Icc a (τ (n + 1) : ℝ),
            cov.derivAlongWithin γ (fun s => U s v) (Icc a (τ (n + 1) : ℝ)) t = 0 := by
        have hγsmall := hγ.mono (Icc_subset_Icc_right (τ (n + 1)).property.2)
        have h := cov.parallel_piecewise_on_Icc ⟨(τ n).property.1, hle⟩
          (hγsmall.mdifferentiableOn (by simp)) (hTdiff v) (hRdiff v) (hTpar v)
          (hSpar 0 (T (τ n) v)) (hR₀ v).symm
        have hUapply (t : ℝ) : U t v = if t ≤ τ n then T t v else R t v := by
          dsimp only [U]
          split_ifs <;> rfl
        simp_rw [hUapply]
        exact h
      refine ⟨U, ?_, fun v => (hU v).1, fun v => (hU v).2⟩
      intro v
      dsimp only [U]
      rw [ite_eq_left (τ n).property.1]
      exact hT₀ v
  have h := hstep N
  simpa only [hN N le_rfl] using h

private theorem exists_differentiable_parallel_transport_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v : V (γ t₀), T t₀ v = v) ∧
      (∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b)) ∧
      ∀ v : V (γ t₀), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun s => T s v) (Icc a b) t = 0 := by
  obtain ⟨S, _, hSdiff, hSpar⟩ :=
    exists_parallel_transport_on_Icc_of_left_endpoint cov hcov (ht₀.1.trans ht₀.2) hγ
  let T (t : ℝ) : V (γ t₀) ≃L[ℝ] V (γ t) := (S t₀).symm.trans (S t)
  exact ⟨T, fun v => (S t₀).apply_symm_apply v,
    fun v => hSdiff ((S t₀).symm v), fun v => hSpar ((S t₀).symm v)⟩

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [BoundarylessManifold IP P]

private theorem contMDiffOn_parallel_section_in_trivialization
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ))
    (he : ∀ t ∈ Icc a b, ∀ p : P, γ t p ∈ e.baseSet)
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t p, Z t p⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ p : P, ∀ t ∈ Icc a b,
      cov.derivAlongWithin (fun s => γ s p) (fun s => Z s p) (Icc a b) t = 0)
    (hinit : ContMDiff IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod IP) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × P => (⟨γ q.1 q.2, Z q.1 q.2⟩ : TotalSpace F V))
      (Icc a b ×ˢ univ) := by
  obtain ⟨S, hS₀, hSsmooth, _, hSpar⟩ :=
    cov.exists_parallel_transport_in_trivialization_on_closed_interval hcov e ht₀ hγ he
  have hzcoord : ContMDiff IP 𝓘(ℝ, F) ∞
      (fun p => e.continuousLinearMapAt ℝ (γ t₀ p) (Z t₀ p)) := by
    have h := e.contMDiffOn.comp (hinit.contMDiffOn (s := (univ : Set P)))
      (fun p _ => e.mem_source.mpr (he t₀ ht₀ p))
    rw [contMDiffOn_univ] at h
    apply h.snd.congr
    intro p
    exact e.continuousLinearMapAt_apply_of_mem ℝ (he t₀ ht₀ p) (Z t₀ p)
  have hY : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × P => (⟨γ q.1 q.2, S q.1 q.2 (Z t₀ q.2)⟩ : TotalSpace F V))
      (Icc a b ×ˢ univ) := by
    have harg : ContMDiff (𝓘(ℝ, ℝ).prod IP) ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × P => (q, e.continuousLinearMapAt ℝ (γ t₀ q.2) (Z t₀ q.2))) :=
      contMDiff_id.prodMk (hzcoord.comp contMDiff_snd)
    have h := hSsmooth.comp harg.contMDiffOn (fun q hq => ⟨hq, mem_univ _⟩)
    apply h.congr
    intro q hq
    simp only [Function.comp_def, e.symmL_continuousLinearMapAt (he t₀ ht₀ q.2)]
  have hYdiff (p : P) : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t p, S t p (Z t₀ p)⟩ : TotalSpace F V)) (Icc a b) := by
    have h := hY.comp (f := fun t : ℝ => (t, p))
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p⟩)
    exact h.mdifferentiableOn (by simp)
  have hγslice (p : P) : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t => γ t p) (Icc a b) := by
    have h := hγ.comp (f := fun t : ℝ => (t, p))
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p⟩)
    exact h.of_le (by simp)
  have heq (p : P) : ∀ t ∈ Icc a b, Z t p = S t p (Z t₀ p) :=
    cov.parallel_section_eq_on_Icc hcov ht₀ (hγslice p) (hZ p) (hYdiff p)
      (hZpar p) (hSpar p (Z t₀ p)) (hS₀ p (Z t₀ p)).symm
  apply hY.congr
  intro q hq
  exact congrArg (fun v => (⟨γ q.1 q.2, v⟩ : TotalSpace F V)) (heq q.2 q.1 hq.1)

private theorem exists_contMDiffOn_parallel_section_in_trivialization
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)}
    {a b t₀ : ℝ} {p₀ : P} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ))
    (he : ∀ s ∈ Icc a b, γ s p₀ ∈ e.baseSet)
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s p, Z s p⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ p : P, ∀ s ∈ Icc a b,
      cov.derivAlongWithin (fun r => γ r p) (fun r => Z r p) (Icc a b) s = 0)
    (hinit : ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V)) U) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod IP) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × U => (⟨γ q.1 q.2, Z q.1 q.2⟩ : TotalSpace F V))
        (Icc a b ×ˢ univ) := by
  obtain ⟨U₀, hp₀U₀, hinitU₀⟩ := hinit
  have hγres : Continuous (fun q : Icc a b × P => γ q.1 q.2) :=
    hγ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ q.2⟩)
  have hcover : (univ : Set (Icc a b)) ×ˢ {p₀} ⊆
      (fun q : Icc a b × P => γ q.1 q.2) ⁻¹' e.baseSet := by
    rintro ⟨s, p⟩ ⟨_, hp⟩
    have hpp : p = p₀ := hp
    subst p
    exact he s s.property
  obtain ⟨u, v, _, hv, htu, hpv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (e.open_baseSet.preimage hγres) hcover
  let U : TopologicalSpace.Opens P := ⟨(U₀ : Set P) ∩ v, U₀.isOpen.inter hv⟩
  have hp₀U : p₀ ∈ U := ⟨hp₀U₀, hpv (mem_singleton p₀)⟩
  have heU : ∀ s ∈ Icc a b, ∀ p : U, γ s p ∈ e.baseSet := by
    intro s hs p
    exact huv (show ((⟨s, hs⟩ : Icc a b), (p : P)) ∈ u ×ˢ v from
      ⟨htu (mem_univ (⟨s, hs⟩ : Icc a b)), p.property.2⟩)
  have hinitU : ContMDiff IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p : U => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V)) := by
    rw [← contMDiffOn_univ]
    exact hinitU₀.comp (contMDiff_subtype_val (U := U)).contMDiffOn
      (fun p _ => p.property.1)
  have hγU : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × U => γ q.1 q.2) (Icc a b ×ˢ univ) := by
    have harg : ContMDiff (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IP) ∞
        (fun q : ℝ × U => (q.1, (q.2 : P))) :=
      contMDiff_fst.prodMk ((contMDiff_subtype_val (U := U)).comp contMDiff_snd)
    exact hγ.comp harg.contMDiffOn (fun _ hq => ⟨hq.1, mem_univ _⟩)
  have hreg := contMDiffOn_parallel_section_in_trivialization cov hcov e ht₀ hγU heU
    (fun p : U => hZ p) (fun p : U => hZpar p) hinitU
  exact ⟨U, hp₀U, hreg⟩


private theorem exists_contMDiffOn_parallel_section_endpoint
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)}
    {a b t₀ t : ℝ} {p₀ : P} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ))
    (he : ∀ s ∈ Icc a b, γ s p₀ ∈ e.baseSet)
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s p, Z s p⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ p : P, ∀ s ∈ Icc a b,
      cov.derivAlongWithin (fun r => γ r p) (fun r => Z r p) (Icc a b) s = 0)
    (hinit : ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V)) U) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ t p, Z t p⟩ : TotalSpace F V)) U := by
  obtain ⟨U, hp₀U, hreg⟩ :=
    exists_contMDiffOn_parallel_section_in_trivialization cov hcov e ht₀ hγ he hZ hZpar hinit
  have htU : ContMDiff IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p : U => (⟨γ t p, Z t p⟩ : TotalSpace F V)) := by
    have harg : ContMDiff IP (𝓘(ℝ, ℝ).prod IP) ∞ (fun p : U => (t, p)) :=
      contMDiff_const.prodMk contMDiff_id
    have h := hreg.comp (harg.contMDiffOn (s := univ)) (fun p _ => ⟨ht, mem_univ p⟩)
    rwa [contMDiffOn_univ] at h
  refine ⟨U, hp₀U, ?_⟩
  intro p hp
  have h := (contMDiffAt_subtype_iff (I := IP) (I' := I.prod 𝓘(ℝ, F)) (U := U)
    (f := fun p : P => (⟨γ t p, Z t p⟩ : TotalSpace F V)) (x := ⟨p, hp⟩)).mp (htU ⟨p, hp⟩)
  exact h.contMDiffWithinAt

private theorem exists_contMDiffOn_parallel_section_endpoint_iff
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)} {a b : ℝ} {p₀ : P}
    (hab : a ≤ b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ))
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t p, Z t p⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ p : P, ∀ t ∈ Icc a b,
      cov.derivAlongWithin (fun s => γ s p) (fun s => Z s p) (Icc a b) t = 0) :
    (∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ b p, Z b p⟩ : TotalSpace F V)) U) ↔
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ a p, Z a p⟩ : TotalSpace F V)) U := by
  let Q (t : ℝ) : Prop := ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
    ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨γ t p, Z t p⟩ : TotalSpace F V)) U
  change Q b ↔ Q a
  have hγpoint : ContinuousOn (fun t => γ t p₀) (Icc a b) :=
    (hγ.comp (f := fun t : ℝ => (t, p₀))
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p₀⟩)).continuousOn
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t p₀) ⁻¹' (trivializationAt F V x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt F V x).open_baseSet.preimage hγpoint.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t p₀, mem_baseSet_trivializationAt F V (γ t p₀)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) : Q (τ (n + 1)) ↔ Q (τ n) := by
    obtain ⟨x, hx⟩ := hτ n
    let e := trivializationAt F V x
    have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
    have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
      ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
    have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t p₀ ∈ e.baseSet := by
      intro t ht
      exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
    have hZsmall : ∀ p : P, ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ),
        cov.derivAlongWithin (fun s => γ s p) (fun s => Z s p)
          (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t = 0 := fun p t ht =>
      cov.derivAlongWithin_eq_zero_mono (hZ p t (hsub ht)) hsub (hZpar p t (hsub ht))
    constructor
    · intro hQ
      exact exists_contMDiffOn_parallel_section_endpoint cov hcov e
        (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle) (hγ.mono (prod_mono_left hsub))
        he (fun p => (hZ p).mono hsub) hZsmall hQ
    · intro hQ
      exact exists_contMDiffOn_parallel_section_endpoint cov hcov e
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (hγ.mono (prod_mono_left hsub))
        he (fun p => (hZ p).mono hsub) hZsmall hQ
  have hall (n : ℕ) : Q (τ n) ↔ Q (τ 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).trans ih
  exact (Iff.of_eq (congrArg Q (hN N le_rfl))).symm.trans
    ((hall N).trans (Iff.of_eq (congrArg Q hτ₀)))

private theorem exists_contMDiffOn_parallel_section_slice
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)} {J : Set ℝ}
    {t₀ t : ℝ} {p₀ : P} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (ht : t ∈ J)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (J ×ˢ univ))
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s p, Z s p⟩ : TotalSpace F V)) J)
    (hZpar : ∀ p : P, ∀ s ∈ J,
      cov.derivAlongWithin (fun r => γ r p) (fun r => Z r p) J s = 0)
    (hinit : ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V)) U) :
    ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
        (fun p => (⟨γ t p, Z t p⟩ : TotalSpace F V)) U := by
  let Q (r : ℝ) : Prop := ∃ U : TopologicalSpace.Opens P, p₀ ∈ U ∧
    ContMDiffOn IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨γ r p, Z r p⟩ : TotalSpace F V)) U
  have hpair {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ J) (hd : d ∈ J) : Q d ↔ Q c := by
    have hsub : Icc c d ⊆ J := hJ.out' hc hd
    exact exists_contMDiffOn_parallel_section_endpoint_iff cov hcov hcd
      (hγ.mono (prod_mono_left hsub)) (fun p => (hZ p).mono hsub)
      (fun p s hs => cov.derivAlongWithin_eq_zero_mono
        (hZ p s (hsub hs)) hsub (hZpar p s (hsub hs)))
  rcases le_total t t₀ with htt₀ | ht₀t
  · exact (hpair htt₀ ht ht₀).mp hinit
  · exact (hpair ht₀t ht₀ ht).mpr hinit


theorem contMDiffOn_parallel_section
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {Z : ∀ t : ℝ, ∀ p : P, V (γ t p)} {J : Set ℝ}
    {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (J ×ˢ univ))
    (hZ : ∀ p : P, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s p, Z s p⟩ : TotalSpace F V)) J)
    (hZpar : ∀ p : P, ∀ s ∈ J,
      cov.derivAlongWithin (fun r => γ r p) (fun r => Z r p) J s = 0)
    (hinit : ContMDiff IP (I.prod 𝓘(ℝ, F)) ∞
      (fun p => (⟨γ t₀ p, Z t₀ p⟩ : TotalSpace F V))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod IP) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × P => (⟨γ q.1 q.2, Z q.1 q.2⟩ : TotalSpace F V))
      (J ×ˢ univ) := by
  classical
  rintro ⟨t, p₀⟩ ⟨ht, _⟩
  have hslice := exists_contMDiffOn_parallel_section_slice cov hcov hJ ht₀ ht hγ hZ hZpar
    (p₀ := p₀) ⟨⊤, mem_univ p₀, hinit.contMDiffOn⟩
  let e := trivializationAt F V (γ t p₀)
  have he₀ : γ t p₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t p₀)
  have hγpoint : ContinuousWithinAt (fun s => γ s p₀) J t :=
    ((hγ.comp (f := fun s : ℝ => (s, p₀))
      (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hs => ⟨hs, mem_univ p₀⟩)) t ht).continuousWithinAt
  have hneigh : (fun s => γ s p₀) ⁻¹' e.baseSet ∈ 𝓝[J] t :=
    hγpoint (e.open_baseSet.mem_nhds he₀)
  obtain ⟨u, hu, husub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneigh
  obtain ⟨c₀, d₀, ht₀K, hK₀nhds, hK₀sub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  obtain ⟨c₁, d₁, _, ht₁K, hK₁sub, hK₁nhds⟩ := hJ.exists_Icc_subset_mem_nhdsWithin ht ht
  let c := max c₀ c₁
  let d := min d₀ d₁
  have hK : Icc c d = Icc c₀ d₀ ∩ Icc c₁ d₁ := Icc_inter_Icc.symm
  have htK : t ∈ Icc c d := hK ▸ ⟨ht₀K, ht₁K⟩
  have hKsub : Icc c d ⊆ J := by
    rw [hK]
    exact inter_subset_right.trans hK₁sub
  have hKnhds : Icc c d ∈ 𝓝[J] t := by
    rw [hK]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds hK₀nhds) hK₁nhds
  have heK : ∀ s ∈ Icc c d, γ s p₀ ∈ e.baseSet := by
    intro s hs
    have hs' := hK ▸ hs
    exact husub ⟨hK₀sub hs'.1, hK₁sub hs'.2⟩
  obtain ⟨U, hp₀U, hreg⟩ := exists_contMDiffOn_parallel_section_in_trivialization
    cov hcov e htK (hγ.mono (prod_mono_left hKsub)) heK
    (fun p => (hZ p).mono hKsub)
    (fun p s hs => cov.derivAlongWithin_eq_zero_mono (hZ p s (hKsub hs))
      hKsub (hZpar p s (hKsub hs))) hslice
  let j : P → U := fun p => if hp : p ∈ U then ⟨p, hp⟩ else ⟨p₀, hp₀U⟩
  have hjcoe (p : P) (hp : p ∈ U) : (j p : P) = p := by
    dsimp only [j]
    split_ifs
    rfl
  have hj : ContMDiffAt IP IP ∞ j p₀ := by
    apply (ContMDiffAt.subtypeVal_comp_iff U j p₀).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hp₀U] with p hp
    exact hjcoe p hp
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IP) ∞
      (fun q : ℝ × P => (q.1, j q.2)) (t, p₀) :=
    contMDiffAt_fst.prodMk (hj.comp (t, p₀) contMDiffAt_snd)
  have hlocal := (hreg (t, j p₀) ⟨htK, mem_univ _⟩).comp (t, p₀)
    (harg.contMDiffWithinAt (s := Icc c d ×ˢ (univ : Set P)))
    (show MapsTo (fun q : ℝ × P => (q.1, j q.2))
      (Icc c d ×ˢ univ) (Icc c d ×ˢ univ) from fun q hq => ⟨hq.1, mem_univ _⟩)
  have hprod : Icc c d ×ˢ (univ : Set P) ∈ 𝓝[J ×ˢ univ] (t, p₀) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hKnhds univ_mem
  apply (hlocal.mono_of_mem_nhdsWithin hprod).congr_of_eventuallyEq
  · have hparam : ∀ᶠ q : ℝ × P in 𝓝[J ×ˢ univ] (t, p₀), q.2 ∈ U :=
      (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (U.isOpen.mem_nhds hp₀U)
    filter_upwards [hparam] with q hq
    exact congrArg (fun p : P => (⟨γ q.1 p, Z q.1 p⟩ : TotalSpace F V))
      (hjcoe q.2 hq).symm
  · exact congrArg (fun p : P => (⟨γ t p, Z t p⟩ : TotalSpace F V))
      (hjcoe p₀ hp₀U).symm

private theorem exists_differentiable_parallel_transport_on_interval
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v : V (γ t₀), T t₀ v = v) ∧
      (∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) J) ∧
      ∀ v : V (γ t₀), ∀ t ∈ J,
        cov.derivAlongWithin γ (fun s => T s v) J t = 0 := by
  classical
  have hex (t : J) : ∃ S : ∀ s : ℝ, V (γ t₀) ≃L[ℝ] V (γ s),
      (∀ v : V (γ t₀), S t₀ v = v) ∧
      (∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun s => (⟨γ s, S s v⟩ : TotalSpace F V)) (uIcc t₀ t)) ∧
      ∀ v : V (γ t₀), ∀ s ∈ uIcc t₀ t,
        cov.derivAlongWithin γ (fun r => S r v) (uIcc t₀ t) s = 0 :=
    exists_differentiable_parallel_transport_on_Icc cov hcov left_mem_uIcc
      (hγ.mono (hJ.uIcc_subset ht₀ t.property))
  choose S hS₀ hSdiff hSpar using hex
  let T (t : ℝ) : V (γ t₀) ≃L[ℝ] V (γ t) :=
    if ht : t ∈ J then S ⟨t, ht⟩ t else
      (VectorBundle.continuousLinearEquivAt ℝ F V (γ t₀)).trans
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ t)).symm
  have hT (t : ℝ) (ht : t ∈ J) : T t = S ⟨t, ht⟩ t := by
    dsimp only [T]
    rw [dite_eq_left ht]
  have hlocal {a b : ℝ} (ht₀K : t₀ ∈ Icc a b) (hKsub : Icc a b ⊆ J)
      (R : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t))
      (hR₀ : ∀ v : V (γ t₀), R t₀ v = v)
      (hRdiff : ∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, R t v⟩ : TotalSpace F V)) (Icc a b))
      (hRpar : ∀ v : V (γ t₀), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun s => R s v) (Icc a b) t = 0) :
      ∀ v : V (γ t₀), ∀ t ∈ Icc a b, T t v = R t v := by
    intro v t ht
    let tj : J := ⟨t, hKsub ht⟩
    have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀K ht
    have heq := cov.parallel_section_eq_on_Icc hcov left_mem_uIcc
      ((hγ.mono (hJ.uIcc_subset ht₀ tj.property)).of_le (by simp))
      (hSdiff tj v) ((hRdiff v).mono hsub) (hSpar tj v)
      (fun s hs => cov.derivAlongWithin_eq_zero_mono
        (hRdiff v s (hsub hs)) hsub (hRpar v s (hsub hs)))
      ((hS₀ tj v).trans (hR₀ v).symm)
    rw [hT t (hKsub ht)]
    exact heq t right_mem_uIcc
  have hTd (v : V (γ t₀)) (t : ℝ) (ht : t ∈ J) :
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun s => (⟨γ s, T s v⟩ : TotalSpace F V)) J t ∧
      cov.derivAlongWithin γ (fun s => T s v) J t = 0 := by
    obtain ⟨a, b, ht₀K, htK, hKsub, hKnhds⟩ :=
      hJ.exists_Icc_subset_mem_nhdsWithin ht₀ ht
    obtain ⟨R, hR₀, hRdiff, hRpar⟩ :=
      exists_differentiable_parallel_transport_on_Icc cov hcov ht₀K (hγ.mono hKsub)
    have heq := hlocal ht₀K hKsub R hR₀ hRdiff hRpar v
    have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun s => (⟨γ s, T s v⟩ : TotalSpace F V)) (Icc a b) t :=
      (hRdiff v t htK).congr
        (fun s hs => congrArg (fun w => (⟨γ s, w⟩ : TotalSpace F V)) (heq s hs))
        (congrArg (fun w => (⟨γ t, w⟩ : TotalSpace F V)) (heq t htK))
    refine ⟨hdiff.mono_of_mem_nhdsWithin hKnhds, ?_⟩
    obtain ⟨u, hu, husub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hKnhds
    have hdom : J =ᶠ[𝓝 t] Icc a b := by
      filter_upwards [hu] with s hs
      exact ⟨fun hsJ => husub ⟨hs, hsJ⟩, fun hsK => hKsub hsK⟩
    rw [cov.derivAlongWithin_congr_set hdom,
      cov.derivAlongWithin_congr heq (heq t htK)]
    exact hRpar v t htK
  refine ⟨T, ?_, fun v t ht => (hTd v t ht).1, fun v t ht => (hTd v t ht).2⟩
  intro v
  rw [hT t₀ ht₀]
  exact hS₀ ⟨t₀, ht₀⟩ v

private theorem contMDiffOn_parallel_transport_apply
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (J ×ˢ univ))
    (T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p))
    (hT₀ : ∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v)
    (hTdiff : ∀ p : P, ∀ v : V (γ t₀ p),
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t p, T t p v⟩ : TotalSpace F V)) J)
    (hTpar : ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ J,
      cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) J t = 0)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × P) × F =>
        (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
          TotalSpace F V))
      {q | q.1.1 ∈ J ∧ γ t₀ q.1.2 ∈ e.baseSet} := by
  classical
  have hγ₀ : ContMDiff IP I ∞ (γ t₀) := by
    have h := hγ.comp (s := univ) (f := fun p : P => (t₀, p))
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun p _ => ⟨ht₀, mem_univ p⟩)
    rwa [contMDiffOn_univ] at h
  let U : TopologicalSpace.Opens P :=
    ⟨(γ t₀) ⁻¹' e.baseSet, e.open_baseSet.preimage hγ₀.continuous⟩
  have hγU : ContMDiffOn (𝓘(ℝ, ℝ).prod (IP.prod 𝓘(ℝ, F))) I ∞
      (fun q : ℝ × (U × F) => γ q.1 q.2.1) (J ×ˢ univ) := by
    have hparam : ContMDiff (𝓘(ℝ, ℝ).prod (IP.prod 𝓘(ℝ, F))) IP ∞
        (fun q : ℝ × (U × F) => (q.2.1 : P)) :=
      (contMDiff_subtype_val (U := U)).comp (contMDiff_fst.comp contMDiff_snd)
    exact hγ.comp (contMDiff_fst.prodMk hparam).contMDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hinit : ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : U × F =>
        (⟨γ t₀ p.1, T t₀ p.1 (e.symmL ℝ (γ t₀ p.1) p.2)⟩ : TotalSpace F V)) := by
    have hbase : ContMDiff (IP.prod 𝓘(ℝ, F)) I ∞
        (fun p : U × F => γ t₀ p.1) :=
      hγ₀.comp ((contMDiff_subtype_val (U := U)).comp contMDiff_fst)
    have h := e.contMDiffOn_symm.comp
      ((hbase.prodMk contMDiff_snd).contMDiffOn (s := univ))
      (fun p _ => e.mem_target.mpr p.1.property)
    rw [contMDiffOn_univ] at h
    apply h.congr
    intro p
    rw [hT₀, e.symmL_apply p.1.property, e.mk_symm p.1.property]
    rfl
  have hreg := cov.contMDiffOn_parallel_section hcov hJ ht₀ hγU
    (Z := fun t (p : U × F) => T t p.1 (e.symmL ℝ (γ t₀ p.1) p.2))
    (fun p => hTdiff p.1 (e.symmL ℝ (γ t₀ p.1) p.2))
    (fun p => hTpar p.1 (e.symmL ℝ (γ t₀ p.1) p.2)) hinit
  rintro ⟨⟨t, p₀⟩, v₀⟩ ⟨ht, hp₀⟩
  have hp₀U : p₀ ∈ U := hp₀
  let j : P → U := fun p => if hp : p ∈ U then ⟨p, hp⟩ else ⟨p₀, hp₀U⟩
  have hjcoe (p : P) (hp : p ∈ U) : (j p : P) = p := by
    dsimp only [j]
    split_ifs
    rfl
  have hj : ContMDiffAt IP IP ∞ j p₀ := by
    apply (ContMDiffAt.subtypeVal_comp_iff U j p₀).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hp₀U] with p hp
    exact hjcoe p hp
  have harg : ContMDiffAt ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F))
      (𝓘(ℝ, ℝ).prod (IP.prod 𝓘(ℝ, F))) ∞
      (fun q : (ℝ × P) × F => (q.1.1, (j q.1.2, q.2))) ((t, p₀), v₀) := by
    have hp : ContMDiffAt ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) IP ∞
        (fun q : (ℝ × P) × F => j q.1.2) ((t, p₀), v₀) :=
      hj.comp ((t, p₀), v₀) (contMDiffAt_snd.comp _ contMDiffAt_fst)
    exact (contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk (hp.prodMk contMDiffAt_snd)
  have h := (hreg (t, (j p₀, v₀)) ⟨ht, mem_univ _⟩).comp ((t, p₀), v₀)
    (harg.contMDiffWithinAt
      (s := {q : (ℝ × P) × F | q.1.1 ∈ J ∧ γ t₀ q.1.2 ∈ e.baseSet}))
    (show MapsTo (fun q : (ℝ × P) × F => (q.1.1, (j q.1.2, q.2)))
      {q | q.1.1 ∈ J ∧ γ t₀ q.1.2 ∈ e.baseSet} (J ×ˢ univ) from
      fun q hq => ⟨hq.1, mem_univ _⟩)
  apply h.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact congrArg (fun p : P =>
      (⟨γ q.1.1 p, T q.1.1 p (e.symmL ℝ (γ t₀ p) q.2)⟩ : TotalSpace F V))
      (hjcoe q.1.2 hq.2).symm
  · exact congrArg (fun p : P =>
      (⟨γ t p, T t p (e.symmL ℝ (γ t₀ p) v₀)⟩ : TotalSpace F V))
      (hjcoe p₀ hp₀U).symm

theorem exists_parallel_transport_on_interval
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (J ×ˢ univ)) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
              TotalSpace F V))
          {q | q.1.1 ∈ J ∧ γ t₀ q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ t₀ q.1.2,
              (T q.1.1 q.1.2).symm (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ J ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ J,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) J t = 0 := by
  have hγslice (p : P) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => γ t p) J :=
    hγ.comp (f := fun t : ℝ => (t, p))
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ p⟩)
  choose S hS₀ hSdiff hSpar using fun p : P =>
    exists_differentiable_parallel_transport_on_interval cov hcov hJ ht₀ (hγslice p)
  let T (t : ℝ) (p : P) : V (γ t₀ p) ≃L[ℝ] V (γ t p) := S p t
  have hforward := contMDiffOn_parallel_transport_apply cov hcov hJ ht₀ hγ T hS₀ hSdiff hSpar
  refine ⟨T, hS₀, hforward, ?_, hSpar⟩
  have hγ₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ t₀ q.2) (J ×ˢ univ) :=
    hγ.comp (contMDiffOn_const.prodMk contMDiffOn_snd)
      (fun q _ => ⟨ht₀, mem_univ q.2⟩)
  intro e _
  have h := contMDiffOn_bundle_map_symm (fun q : ℝ × P => T q.1 q.2) hγ₀
    (fun e₀ _ => by
      simpa only [mem_prod, mem_univ, and_true] using hforward e₀) e
  simpa only [mem_prod, mem_univ, and_true] using h

theorem exists_parallel_transport_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ)) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
              TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ t₀ q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ t₀ q.1.2,
              (T q.1.1 q.1.2).symm (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0 :=
  cov.exists_parallel_transport_on_interval hcov ordConnected_Icc ht₀ hγ

theorem exists_parallel_transport_in_trivialization_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun p : ℝ × P => γ p.1 p.2) (Icc a b ×ˢ univ))
    (he : ∀ t ∈ Icc a b, ∀ p : P, γ t p ∈ e.baseSet) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
            TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
            (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
        ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0 := by
  obtain ⟨T, hT₀, hTforward, hTinverse, hTpar⟩ :=
    cov.exists_parallel_transport_on_Icc hcov ht₀ hγ
  exact ⟨T, hT₀,
    (hTforward e).mono (fun q hq => ⟨hq.1.1, he t₀ ht₀ q.1.2⟩),
    (hTinverse e).mono (fun q hq => ⟨hq.1.1, he q.1.1 hq.1.1 q.1.2⟩), hTpar⟩

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I 1 F V]
  [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [BoundarylessManifold IP P]

theorem IsMetricCompatible.exists_parallel_transport_on_interval
    {cov : CovariantDerivative I F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (J ×ˢ univ)) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
              TotalSpace F V))
          {q | q.1.1 ∈ J ∧ γ t₀ q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ t₀ q.1.2,
              (T q.1.1 q.1.2).symm (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ J ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ J,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) J t = 0) ∧
      ∀ t ∈ J, ∀ p : P, ∀ v w : V (γ t₀ p),
        inner ℝ (T t p v) (T t p w) = inner ℝ v w := by
  obtain ⟨T, hT₀, hTsmooth, hTinv, hTpar⟩ :=
    cov.exists_parallel_transport_on_interval hcov hJ ht₀ hγ
  refine ⟨T, hT₀, hTsmooth, hTinv, hTpar, ?_⟩
  have hdiff (p : P) (v : V (γ t₀ p)) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun s => (⟨γ s p, T s p v⟩ : TotalSpace F V)) J := by
    let e := trivializationAt F V (γ t₀ p)
    have he : γ t₀ p ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t₀ p)
    let v₀ := e.continuousLinearMapAt ℝ (γ t₀ p) v
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) ∞ (fun s : ℝ => ((s, p), v₀)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTsmooth e).comp (harg.contMDiffOn (s := J)) (fun _ hs => ⟨hs, he⟩)
    have h' := h.mdifferentiableOn (by simp)
    simpa only [Function.comp_def, v₀, e.symmL_continuousLinearMapAt he] using h'
  intro t ht p v w
  have h := hmetric.inner_eq_of_parallel hJ.convex (hdiff p v) (hdiff p w)
    (hTpar p v) (hTpar p w) ht ht₀
  simpa only [hT₀] using h

theorem IsMetricCompatible.exists_parallel_transport_on_Icc
    {cov : CovariantDerivative I F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → P → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun q : ℝ × P => γ q.1 q.2) (Icc a b ×ˢ univ)) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
              TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ t₀ q.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
          (fun q : (ℝ × P) × F =>
            (⟨γ t₀ q.1.2,
              (T q.1.1 q.1.2).symm (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
          {q | q.1.1 ∈ Icc a b ∧ γ q.1.1 q.1.2 ∈ e.baseSet}) ∧
      (∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0) ∧
      ∀ t ∈ Icc a b, ∀ p : P, ∀ v w : V (γ t₀ p),
        inner ℝ (T t p v) (T t p w) = inner ℝ v w :=
  hmetric.exists_parallel_transport_on_interval hcov ordConnected_Icc ht₀ hγ

theorem IsMetricCompatible.exists_parallel_transport_in_trivialization_on_Icc
    {cov : CovariantDerivative I F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → P → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) I ∞
      (fun p : ℝ × P => γ p.1 p.2) (Icc a b ×ˢ univ))
    (he : ∀ t ∈ Icc a b, ∀ p : P, γ t p ∈ e.baseSet) :
    ∃ T : ∀ t : ℝ, ∀ p : P, V (γ t₀ p) ≃L[ℝ] V (γ t p),
      (∀ p : P, ∀ v : V (γ t₀ p), T t₀ p v = v) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2 (e.symmL ℝ (γ t₀ q.1.2) q.2)⟩ :
            TotalSpace F V)) ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × P) × F =>
          (⟨γ t₀ q.1.2, (T q.1.1 q.1.2).symm
            (e.symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ : TotalSpace F V))
        ((Icc a b ×ˢ univ) ×ˢ univ) ∧
      (∀ p : P, ∀ v : V (γ t₀ p), ∀ t ∈ Icc a b,
        cov.derivAlongWithin (fun s => γ s p) (fun s => T s p v) (Icc a b) t = 0) ∧
      ∀ t ∈ Icc a b, ∀ p : P, ∀ v w : V (γ t₀ p),
        inner ℝ (T t p v) (T t p w) = inner ℝ v w := by
  obtain ⟨T, hT₀, hTforward, hTinverse, hTpar, hTinner⟩ :=
    hmetric.exists_parallel_transport_on_Icc hcov ht₀ hγ
  exact ⟨T, hT₀,
    (hTforward e).mono (fun q hq => ⟨hq.1.1, he t₀ ht₀ q.1.2⟩),
    (hTinverse e).mono (fun q hq => ⟨hq.1.1, he q.1.1 hq.1.1 q.1.2⟩), hTpar, hTinner⟩

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/VectorBundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/InvariantSet.lean ======
section


open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

structure IsParallelSet (cov : CovariantDerivative I F V) (K : Set (TotalSpace F V)) : Prop where
  mem_of_parallel : ∀ {a b t₀ : ℝ} {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)},
    t₀ ∈ Icc a b → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) →
    MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b) →
    (∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0) →
    (⟨γ t₀, Z t₀⟩ : TotalSpace F V) ∈ K →
    ∀ t ∈ Icc a b, (⟨γ t, Z t⟩ : TotalSpace F V) ∈ K

theorem IsParallelSet.mem_iff_of_parallel {cov : CovariantDerivative I F V}
    {K : Set (TotalSpace F V)} (hK : cov.IsParallelSet K)
    {a b t₀ t : ℝ} {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0) :
    (⟨γ t, Z t⟩ : TotalSpace F V) ∈ K ↔
      (⟨γ t₀, Z t₀⟩ : TotalSpace F V) ∈ K :=
  ⟨fun h => hK.mem_of_parallel ht hγ hZ hZpar h t₀ ht₀,
    fun h => hK.mem_of_parallel ht₀ hγ hZ hZpar h t ht⟩

theorem IsParallelSet.image_eq_of_parallel {cov : CovariantDerivative I F V}
    {K : Set (TotalSpace F V)} (hK : cov.IsParallelSet K)
    {a b t₀ : ℝ} {γ : ℝ → M} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t))
    (hT₀ : ∀ v, T t₀ v = v)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b))
    (hTpar : ∀ v t, t ∈ Icc a b →
      cov.derivAlongWithin γ (fun s => T s v) (Icc a b) t = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    T t '' {v : V (γ t₀) | (⟨γ t₀, v⟩ : TotalSpace F V) ∈ K} =
      {v : V (γ t) | (⟨γ t, v⟩ : TotalSpace F V) ∈ K} := by
  have hmem (v : V (γ t₀)) :=
    hK.mem_iff_of_parallel ht₀ ht hγ (hT v) (hTpar v)
  simp only [hT₀] at hmem
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).mpr hw
  · intro hv
    refine ⟨(T t).symm v, ?_, (T t).apply_symm_apply v⟩
    exact (hmem ((T t).symm v)).mp (by simpa only [(T t).apply_symm_apply, mem_ofPred_eq] using hv)

end CovariantDerivative
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/InvariantSet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Piecewise.lean ======
section


open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

inductive IsPiecewiseParallelOn (cov : CovariantDerivative I F V)
    (γ : ℝ → M) (Z : ∀ t : ℝ, V (γ t)) : ℝ → ℝ → Prop where
  | of_parallel {a b : ℝ}
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
      (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
      (hparallel : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0) :
      IsPiecewiseParallelOn cov γ Z a b
  | trans {a b c : ℝ} (hab : a < b) (hbc : b < c)
      (hleft : IsPiecewiseParallelOn cov γ Z a b)
      (hright : IsPiecewiseParallelOn cov γ Z b c) :
      IsPiecewiseParallelOn cov γ Z a c

theorem IsPiecewiseParallelOn.piecewiseContMDiffOn {cov : CovariantDerivative I F V}
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {a b : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b) :
    DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn I ∞ γ a b := by
  induction hZ with
  | of_parallel hγ _ _ => exact .of_contMDiffOn hγ
  | trans hab hbc _ _ ihleft ihright => exact .trans hab hbc ihleft ihright

theorem IsPiecewiseParallelOn.continuousOn {cov : CovariantDerivative I F V}
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {a b : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b) :
    ContinuousOn (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b) := by
  induction hZ with
  | of_parallel _ hZ _ => exact hZ.continuousOn
  | trans hab hbc _ _ ihleft ihright =>
      rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
      exact ihleft.union_of_isClosed ihright isClosed_Icc isClosed_Icc

theorem IsPiecewiseParallelOn.congr {cov : CovariantDerivative I F V}
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {a b : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b)
    (hWZ : ∀ t ∈ Icc a b, W t = Z t) : cov.IsPiecewiseParallelOn γ W a b := by
  induction hZ with
  | of_parallel hγ hZ hparallel =>
      refine .of_parallel hγ (hZ.congr ?_) ?_
      · intro t ht
        exact congrArg (fun v => (⟨γ t, v⟩ : TotalSpace F V)) (hWZ t ht)
      · intro t ht
        rw [cov.derivAlongWithin_congr hWZ (hWZ t ht)]
        exact hparallel t ht
  | trans hab hbc _ _ ihleft ihright =>
      exact .trans hab hbc
        (ihleft fun t ht => hWZ t ⟨ht.1, ht.2.trans hbc.le⟩)
        (ihright fun t ht => hWZ t ⟨hab.le.trans ht.1, ht.2⟩)

theorem IsPiecewiseParallelOn.mono {cov : CovariantDerivative I F V}
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {a b c d : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b) (hsub : Icc c d ⊆ Icc a b) :
    cov.IsPiecewiseParallelOn γ Z c d := by
  induction hZ generalizing c d with
  | of_parallel hγ hZ hparallel =>
      exact .of_parallel (hγ.mono hsub) (hZ.mono hsub)
        (fun t ht => cov.derivAlongWithin_eq_zero_mono
          (hZ t (hsub ht)) hsub (hparallel t (hsub ht)))
  | @trans a b e hab hbe _ _ ihleft ihright =>
      by_cases hcd : c ≤ d
      · by_cases hdb : d ≤ b
        · exact ihleft fun t ht => ⟨(hsub ht).1, ht.2.trans hdb⟩
        · by_cases hbc : b ≤ c
          · exact ihright fun t ht => ⟨hbc.trans ht.1, (hsub ht).2⟩
          · have hcb : c < b := lt_of_not_ge hbc
            have hbd : b < d := lt_of_not_ge hdb
            exact .trans hcb hbd
              (ihleft fun t ht =>
                ⟨(hsub (left_mem_Icc.mpr hcd)).1.trans ht.1, ht.2⟩)
              (ihright fun t ht =>
                ⟨ht.1, ht.2.trans (hsub (right_mem_Icc.mpr hcd)).2⟩)
      · exact ihleft (by simp only [Icc_eq_empty_of_lt (lt_of_not_ge hcd), empty_subset])

theorem IsPiecewiseParallelOn.piecewise {cov : CovariantDerivative I F V}
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {a b c : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b)
    (hW : cov.IsPiecewiseParallelOn γ W b c) (hab : a < b) (hbc : b < c)
    (hZW : Z b = W b) :
    cov.IsPiecewiseParallelOn γ (fun t => if t ≤ b then Z t else W t) a c := by
  refine .trans hab hbc (hZ.congr ?_) (hW.congr ?_)
  · intro t ht
    exact ite_eq_left ht.2
  · intro t ht
    split_ifs with htb
    · have heq : t = b := le_antisymm htb ht.1
      subst t
      exact hZW
    · rfl

theorem IsParallelSet.mem_iff_of_piecewise_parallel {cov : CovariantDerivative I F V}
    {K : Set (TotalSpace F V)} (hK : cov.IsParallelSet K)
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {a b t₀ t : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b) (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (⟨γ t, Z t⟩ : TotalSpace F V) ∈ K ↔
      (⟨γ t₀, Z t₀⟩ : TotalSpace F V) ∈ K := by
  induction hZ generalizing t₀ t with
  | of_parallel hγ hZ hparallel =>
      exact hK.mem_iff_of_parallel ht₀ ht hγ hZ hparallel
  | @trans a b c hab hbc _ _ ihleft ihright =>
      have hmiddle (s : ℝ) (hs : s ∈ Icc a c) :
          (⟨γ s, Z s⟩ : TotalSpace F V) ∈ K ↔
            (⟨γ b, Z b⟩ : TotalSpace F V) ∈ K := by
        rcases le_total s b with hsb | hbs
        · exact ihleft (right_mem_Icc.mpr hab.le) ⟨hs.1, hsb⟩
        · exact ihright (left_mem_Icc.mpr hbc.le) ⟨hbs, hs.2⟩
      exact (hmiddle t ht).trans (hmiddle t₀ ht₀).symm

theorem IsParallelSet.image_eq_of_piecewise_parallel {cov : CovariantDerivative I F V}
    {K : Set (TotalSpace F V)} (hK : cov.IsParallelSet K)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t))
    (hT₀ : ∀ v, T t₀ v = v)
    (hT : ∀ v, cov.IsPiecewiseParallelOn γ (fun t => T t v) a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    T t '' {v : V (γ t₀) | (⟨γ t₀, v⟩ : TotalSpace F V) ∈ K} =
      {v : V (γ t) | (⟨γ t, v⟩ : TotalSpace F V) ∈ K} := by
  have hmem (v : V (γ t₀)) := hK.mem_iff_of_piecewise_parallel (hT v) ht₀ ht
  simp only [hT₀] at hmem
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).mpr hw
  · intro hv
    refine ⟨(T t).symm v, ?_, (T t).apply_symm_apply v⟩
    exact (hmem ((T t).symm v)).mp (by simpa only [
      (T t).apply_symm_apply, mem_ofPred_eq] using hv)

theorem isParallelSet_iff_piecewise_parallel {cov : CovariantDerivative I F V}
    {K : Set (TotalSpace F V)} : cov.IsParallelSet K ↔
      ∀ {a b t₀ t : ℝ} {γ : ℝ → M} {Z : ∀ s : ℝ, V (γ s)},
        cov.IsPiecewiseParallelOn γ Z a b → t₀ ∈ Icc a b → t ∈ Icc a b →
        ((⟨γ t, Z t⟩ : TotalSpace F V) ∈ K ↔
          (⟨γ t₀, Z t₀⟩ : TotalSpace F V) ∈ K) := by
  constructor
  · intro hK a b t₀ t γ Z hZ ht₀ ht
    exact hK.mem_iff_of_piecewise_parallel hZ ht₀ ht
  · intro h
    refine ⟨fun ht₀ hγ hZ hpar hi t ht => ?_⟩
    exact (h (.of_parallel hγ hZ hpar) ht₀ ht).mpr hi

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem parallel_section_eq_piecewise_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {a b t₀ : ℝ}
    (hW : cov.IsPiecewiseParallelOn γ W a b)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (ht₀ : t₀ ∈ Icc a b) (hinit : Z t₀ = W t₀) :
    ∀ t ∈ Icc a b, Z t = W t := by
  induction hW generalizing t₀ with
  | of_parallel hγ hW hWpar =>
      exact cov.parallel_section_eq_on_Icc hcov ht₀ (hγ.of_le (by simp))
        hZ hW hZpar hWpar hinit
  | @trans a b c hab hbc _ _ ihleft ihright =>
      have hleft : Icc a b ⊆ Icc a c := fun _ ht => ⟨ht.1, ht.2.trans hbc.le⟩
      have hright : Icc b c ⊆ Icc a c := fun _ ht => ⟨hab.le.trans ht.1, ht.2⟩
      have hZleft := hZ.mono hleft
      have hZright := hZ.mono hright
      have hZpl : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0 :=
        fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hleft ht)) hleft
          (hZpar t (hleft ht))
      have hZpr : ∀ t ∈ Icc b c, cov.derivAlongWithin γ Z (Icc b c) t = 0 :=
        fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hright ht)) hright
          (hZpar t (hright ht))
      have hmiddle : Z b = W b := by
        rcases le_total t₀ b with ht₀b | hbt₀
        · exact ihleft hZleft hZpl ⟨ht₀.1, ht₀b⟩ hinit b (right_mem_Icc.mpr hab.le)
        · exact ihright hZright hZpr ⟨hbt₀, ht₀.2⟩ hinit b (left_mem_Icc.mpr hbc.le)
      intro t ht
      rcases le_total t b with htb | hbt
      · exact ihleft hZleft hZpl (right_mem_Icc.mpr hab.le) hmiddle t ⟨ht.1, htb⟩
      · exact ihright hZright hZpr (left_mem_Icc.mpr hbc.le) hmiddle t ⟨hbt, ht.2⟩

theorem piecewise_parallel_section_eq_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {a b t₀ : ℝ}
    (hZ : cov.IsPiecewiseParallelOn γ Z a b)
    (hW : cov.IsPiecewiseParallelOn γ W a b)
    (ht₀ : t₀ ∈ Icc a b) (hinit : Z t₀ = W t₀) :
    ∀ t ∈ Icc a b, Z t = W t := by
  induction hZ generalizing t₀ with
  | of_parallel _ hZ hZpar =>
      exact parallel_section_eq_piecewise_on_Icc cov hcov hW hZ hZpar ht₀ hinit
  | @trans a b c hab hbc _ _ ihleft ihright =>
      have hWleft := hW.mono (show Icc a b ⊆ Icc a c from
        fun _ ht => ⟨ht.1, ht.2.trans hbc.le⟩)
      have hWright := hW.mono (show Icc b c ⊆ Icc a c from
        fun _ ht => ⟨hab.le.trans ht.1, ht.2⟩)
      have hmiddle : Z b = W b := by
        rcases le_total t₀ b with ht₀b | hbt₀
        · exact ihleft hWleft ⟨ht₀.1, ht₀b⟩ hinit b (right_mem_Icc.mpr hab.le)
        · exact ihright hWright ⟨hbt₀, ht₀.2⟩ hinit b (left_mem_Icc.mpr hbc.le)
      intro t ht
      rcases le_total t b with htb | hbt
      · exact ihleft hWleft (right_mem_Icc.mpr hab.le) hmiddle t ⟨ht.1, htb⟩
      · exact ihright hWright (left_mem_Icc.mpr hbc.le) hmiddle t ⟨hbt, ht.2⟩

private theorem exists_piecewise_parallel_transport_from_left
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn I ∞ γ a b)
    (horder : a ≤ b) :
    ∃ T : ∀ t : ℝ, V (γ a) ≃L[ℝ] V (γ t),
      (∀ v, T a v = v) ∧
      ∀ v, cov.IsPiecewiseParallelOn γ (fun t => T t v) a b := by
  classical
  induction hγ with
  | @of_contMDiffOn a b hγ =>
      have hγp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun p : ℝ × ℝ => γ p.1) (Icc a b ×ˢ univ) :=
        hγ.comp contMDiffOn_fst (fun _ hp => hp.1)
      obtain ⟨T, hT₀, hTf, _, hTpar⟩ :=
        cov.exists_parallel_transport_on_Icc (IP := 𝓘(ℝ, ℝ))
          (γ := fun t (_ : ℝ) => γ t) hcov (left_mem_Icc.mpr horder) hγp
      refine ⟨fun t => T t 0, hT₀ 0, fun v => .of_parallel hγ ?_ (hTpar 0 v)⟩
      let e := trivializationAt F V (γ a)
      have he : γ a ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ a)
      have h := (hTf e).comp
        ((contMDiffOn_id.prodMk (contMDiffOn_const (c := (0 : ℝ)))).prodMk
          (contMDiffOn_const (c := e.continuousLinearMapAt ℝ (γ a) v)))
        (fun t ht => ⟨ht, he⟩)
      apply (h.mdifferentiableOn (by simp)).congr
      intro t _
      dsimp only [Function.comp_apply, id_eq]
      rw [e.symmL_continuousLinearMapAt he]
  | @trans a b c hab hbc _ _ ihleft ihright =>
      obtain ⟨S, hS₀, hS⟩ := ihleft hab.le
      obtain ⟨R, hR₀, hR⟩ := ihright hbc.le
      let T (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) :=
        if t ≤ b then S t else (S b).trans (R t)
      refine ⟨T, ?_, ?_⟩
      · intro v
        simpa only [T, ite_eq_left hab.le] using hS₀ v
      · intro v
        have h := (hS v).piecewise (hR (S b v)) hab hbc (hR₀ (S b v)).symm
        apply h.congr
        intro t _
        dsimp only [T]
        split_ifs <;> rfl

theorem exists_piecewise_parallel_transport_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn I ∞ γ a b)
    (ht₀ : t₀ ∈ Icc a b) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v, T t₀ v = v) ∧
      ∀ v, cov.IsPiecewiseParallelOn γ (fun t => T t v) a b := by
  obtain ⟨S, hS₀, hS⟩ := exists_piecewise_parallel_transport_from_left cov hcov hγ
    (ht₀.1.trans ht₀.2)
  exact ⟨fun t => (S t₀).symm.trans (S t), fun v => (S t₀).apply_symm_apply v,
    fun v => hS ((S t₀).symm v)⟩

theorem IsParallelSet.exists_piecewise_parallel_transport_on_Icc
    {cov : CovariantDerivative I F V} {K : Set (TotalSpace F V)}
    (hK : cov.IsParallelSet K) (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : DifferentialGeometry.Analysis.Calculus.PiecewiseContMDiffOn I ∞ γ a b)
    (ht₀ : t₀ ∈ Icc a b) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v, T t₀ v = v) ∧
      (∀ v, cov.IsPiecewiseParallelOn γ (fun t => T t v) a b) ∧
      ∀ t ∈ Icc a b,
        T t '' {v : V (γ t₀) | (⟨γ t₀, v⟩ : TotalSpace F V) ∈ K} =
          {v : V (γ t) | (⟨γ t, v⟩ : TotalSpace F V) ∈ K} := by
  obtain ⟨T, hT₀, hT⟩ := cov.exists_piecewise_parallel_transport_on_Icc hcov hγ ht₀
  exact ⟨T, hT₀, hT, fun _ ht => hK.image_eq_of_piecewise_parallel ht₀ T hT₀ hT ht⟩

theorem isParallelSet_iff_image_eq_piecewise_parallel
    {cov : CovariantDerivative I F V} (hcov : ContMDiffCovariantDerivative cov ∞)
    {K : Set (TotalSpace F V)} : cov.IsParallelSet K ↔
      ∀ {a b t₀ : ℝ} {γ : ℝ → M}, t₀ ∈ Icc a b →
        ∀ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
          (∀ v, T t₀ v = v) →
          (∀ v, cov.IsPiecewiseParallelOn γ (fun t => T t v) a b) →
          ∀ t ∈ Icc a b,
            T t '' {v : V (γ t₀) | (⟨γ t₀, v⟩ : TotalSpace F V) ∈ K} =
              {v : V (γ t) | (⟨γ t, v⟩ : TotalSpace F V) ∈ K} := by
  constructor
  · intro hK a b t₀ γ ht₀ T hT₀ hT t ht
    exact hK.image_eq_of_piecewise_parallel ht₀ T hT₀ hT ht
  · intro h
    refine ⟨?_⟩
    intro a b t₀ γ Z ht₀ hγ hZ hZpar hi t ht
    obtain ⟨T, hT₀, hT⟩ := cov.exists_piecewise_parallel_transport_on_Icc hcov
      (.of_contMDiffOn hγ) ht₀
    have heq := cov.piecewise_parallel_section_eq_on_Icc hcov
      (.of_parallel hγ hZ hZpar) (hT (Z t₀)) ht₀ (hT₀ (Z t₀)).symm
    rw [heq t ht]
    change T t (Z t₀) ∈ {v : V (γ t) | (⟨γ t, v⟩ : TotalSpace F V) ∈ K}
    rw [← h ht₀ T hT₀ hT t ht]
    exact ⟨Z t₀, hi, rfl⟩

end CovariantDerivative
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Piecewise.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Hom.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]

theorem derivAlongWithin_clm_section_apply_of_parallel
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    (A : ∀ x, V₁ x →L[ℝ] V₂ x) {γ : ℝ → M} {Z : ∀ t, V₁ (γ t)}
    {J : Set ℝ} {t : ℝ}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)) (γ t))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A (γ t) = 0)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J t)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₁))
      (fun s => TotalSpace.mk' F₁ (γ s) (Z s)) J t) :
    cov₂.derivAlongWithin γ (fun s => A (γ s) (Z s)) J t =
      A (γ t) (cov₁.derivAlongWithin γ Z J t) := by
  rw [derivAlongWithin_clm_apply cov₁ cov₂ γ (fun s => A (γ s)) Z
    (hA.comp_mdifferentiableWithinAt t hγ) hZ,
    derivAlongWithin_section _ hγ hA, hparallel, zero_apply, zero_apply, zero_add]

theorem IsPiecewiseParallelOn.map
    {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
    (A : ∀ x, V₁ x →L[ℝ] V₂ x)
    (hA : MDifferentiable I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A = 0)
    {γ : ℝ → M} {Z : ∀ t, V₁ (γ t)} {a b : ℝ}
    (hZ : cov₁.IsPiecewiseParallelOn γ Z a b) :
    cov₂.IsPiecewiseParallelOn γ (fun t => A (γ t) (Z t)) a b := by
  induction hZ with
  | of_parallel hγ hZ hp =>
      have hdγ := hγ.mdifferentiableOn (by simp)
      refine .of_parallel hγ ?_ ?_
      · intro t ht
        exact ((hA (γ t)).comp_mdifferentiableWithinAt t (hdγ t ht)).clm_bundle_apply (hZ t ht)
      · intro t ht
        rw [derivAlongWithin_clm_section_apply_of_parallel cov₁ cov₂ A (hA (γ t))
          (congrFun hparallel (γ t)) (hdγ t ht) (hZ t ht), hp t ht, map_zero]
  | trans hab hbc _ _ ihleft ihright => exact .trans hab hbc ihleft ihright

theorem isPiecewiseParallelOn_map_continuousLinearEquiv_iff
    {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
    (A : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x).toContinuousLinearMap))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ (fun x => (A x).toContinuousLinearMap) = 0)
    {γ : ℝ → M} {Z : ∀ t, V₁ (γ t)} {a b : ℝ} :
    cov₂.IsPiecewiseParallelOn γ (fun t => A (γ t) (Z t)) a b ↔
      cov₁.IsPiecewiseParallelOn γ Z a b := by
  have hAd := hA.mdifferentiable (by simp)
  constructor
  · intro hZ
    let : CompleteSpace F₁ := FiniteDimensional.complete ℝ F₁
    have hAi : ContMDiff I (I.prod 𝓘(ℝ, F₂ →L[ℝ] F₁)) 1
        (fun x => TotalSpace.mk' (F₂ →L[ℝ] F₁) x (A x).symm.toContinuousLinearMap) := by
      simpa only [ContinuousLinearMap.inverse_equiv] using
        hA.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
    have hAid := hAi.mdifferentiable (by simp)
    generalize hw : (fun t => A (γ t) (Z t)) = W at hZ
    induction hZ with
    | @of_parallel a b hγ hW hp =>
        have hdγ := hγ.mdifferentiableOn (by simp)
        have hZdiff : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₁))
            (fun t => TotalSpace.mk' F₁ (γ t) (Z t)) (Icc a b) := by
          intro t ht
          have h := ((hAid (γ t)).comp_mdifferentiableWithinAt t (hdγ t ht)).clm_bundle_apply
            (hW t ht)
          subst W
          simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h
        refine .of_parallel hγ hZdiff ?_
        intro t ht
        apply (A (γ t)).injective
        rw [map_zero]
        change (A (γ t)).toContinuousLinearMap (cov₁.derivAlongWithin γ Z (Icc a b) t) = 0
        rw [← derivAlongWithin_clm_section_apply_of_parallel cov₁ cov₂
          (fun x => (A x).toContinuousLinearMap) (hAd (γ t))
          (congrFun hparallel (γ t)) (hdγ t ht) (hZdiff t ht)]
        exact hw ▸ hp t ht
    | trans hab hbc _ _ ihleft ihright => exact .trans hab hbc ihleft ihright
  · intro hZ
    exact hZ.map (fun x => (A x).toContinuousLinearMap) hAd hparallel

theorem IsParallelSet.preimage
    {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
    {K : Set (TotalSpace F₂ V₂)} (hK : cov₂.IsParallelSet K)
    (A : ∀ x, V₁ x →L[ℝ] V₂ x)
    (hA : MDifferentiable I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A = 0) :
    cov₁.IsParallelSet
      ((fun p : TotalSpace F₁ V₁ => TotalSpace.mk' F₂ p.1 (A p.1 p.2)) ⁻¹' K) := by
  rw [isParallelSet_iff_piecewise_parallel]
  intro a b t₀ t γ Z hZ ht₀ ht
  exact hK.mem_iff_of_piecewise_parallel (hZ.map A hA hparallel) ht₀ ht

theorem isParallelSet_preimage_continuousLinearEquiv_iff
    {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
    (A : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x).toContinuousLinearMap))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ (fun x => (A x).toContinuousLinearMap) = 0)
    {K : Set (TotalSpace F₂ V₂)} :
    cov₁.IsParallelSet
        ((fun p : TotalSpace F₁ V₁ => TotalSpace.mk' F₂ p.1 (A p.1 p.2)) ⁻¹' K) ↔
      cov₂.IsParallelSet K := by
  constructor
  · intro hK
    rw [isParallelSet_iff_piecewise_parallel]
    intro a b t₀ t γ Z hZ ht₀ ht
    have hi : cov₁.IsPiecewiseParallelOn γ (fun s => (A (γ s)).symm (Z s)) a b :=
      (isPiecewiseParallelOn_map_continuousLinearEquiv_iff A hA hparallel).mp (by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hZ)
    have h := hK.mem_iff_of_piecewise_parallel hi ht₀ ht
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using h
  · intro hK
    exact hK.preimage (fun x => (A x).toContinuousLinearMap)
      (hA.mdifferentiable (by simp)) hparallel

theorem clm_apply_piecewise_parallel_transport
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    (hcov₂ : ContMDiffCovariantDerivative cov₂ ∞)
    (A : ∀ x, V₁ x →L[ℝ] V₂ x)
    (hA : MDifferentiable I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A = 0)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (P : ∀ t, V₁ (γ t₀) ≃L[ℝ] V₁ (γ t))
    (Q : ∀ t, V₂ (γ t₀) ≃L[ℝ] V₂ (γ t))
    (hP₀ : ∀ v, P t₀ v = v) (hQ₀ : ∀ v, Q t₀ v = v)
    (hP : ∀ v, cov₁.IsPiecewiseParallelOn γ (fun t => P t v) a b)
    (hQ : ∀ v, cov₂.IsPiecewiseParallelOn γ (fun t => Q t v) a b)
    {t : ℝ} (ht : t ∈ Icc a b) (v : V₁ (γ t₀)) :
    A (γ t) (P t v) = Q t (A (γ t₀) v) := by
  exact piecewise_parallel_section_eq_on_Icc cov₂ hcov₂ ((hP v).map A hA hparallel)
    (hQ (A (γ t₀) v)) ht₀ (by rw [hP₀, hQ₀]) t ht

theorem IsParallelSet.image
    {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
    {K : Set (TotalSpace F₁ V₁)} (hK : cov₁.IsParallelSet K)
    (hcov₁ : ContMDiffCovariantDerivative cov₁ ∞)
    (hcov₂ : ContMDiffCovariantDerivative cov₂ ∞)
    (A : ∀ x, V₁ x →L[ℝ] V₂ x)
    (hA : MDifferentiable I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂))
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x)))
    (hparallel : DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
      I M F₁ V₁ F₂ V₂ cov₁ cov₂ A = 0) :
    cov₂.IsParallelSet
      ((fun p : TotalSpace F₁ V₁ => TotalSpace.mk' F₂ p.1 (A p.1 p.2)) '' K) := by
  refine ⟨?_⟩
  intro a b t₀ γ Z ht₀ hγ hZ hZpar hinit t ht
  obtain ⟨⟨x, v⟩, hv, heq⟩ := hinit
  have hx : x = γ t₀ := congrArg TotalSpace.proj heq
  subst x
  have hvZ : A (γ t₀) v = Z t₀ := TotalSpace.mk_inj.mp heq
  obtain ⟨T, hT₀, hT⟩ := cov₁.exists_piecewise_parallel_transport_on_Icc
    hcov₁ (.of_contMDiffOn hγ) ht₀
  have hvK : (⟨γ t, T t v⟩ : TotalSpace F₁ V₁) ∈ K := by
    apply (hK.mem_iff_of_piecewise_parallel (hT v) ht₀ ht).mpr
    simpa only [hT₀] using hv
  have hEq : A (γ t) (T t v) = Z t :=
    cov₂.piecewise_parallel_section_eq_on_Icc hcov₂ ((hT v).map A hA hparallel)
      (.of_parallel hγ hZ hZpar) ht₀ (by simpa only [hT₀] using hvZ) t ht
  exact ⟨⟨γ t, T t v⟩, hvK, TotalSpace.mk_inj.mpr hEq⟩

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I 1 F V] [ContMDiffVectorBundle ∞ F V I]

theorem exists_linearIsometryEquiv_conj_of_parallel_endomorphism
    {cov : CovariantDerivative I F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {A : ∀ t, V (γ t) →L[ℝ] V (γ t)}
    {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hA : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun s => (⟨γ s, A s⟩ : TotalSpace (F →L[ℝ] F)
        (fun x => V x →L[ℝ] V x))) (Icc a b))
    (hApar : ∀ s ∈ Icc a b,
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
        I M F V F V cov cov).derivAlongWithin γ A (Icc a b) s = 0) :
    ∃ e : V (γ t₀) ≃ₗᵢ[ℝ] V (γ t),
      e.toContinuousLinearEquiv.conj (A t₀) = A t := by
  have hγparam : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ => γ q.1) (Icc a b ×ˢ univ) :=
    hγ.comp contMDiffOn_fst (fun _ hq => hq.1)
  obtain ⟨T, hT₀, hTf, _, hTp, hTm⟩ :=
    hmetric.exists_parallel_transport_on_Icc (IP := 𝓘(ℝ, ℝ))
      (γ := fun t (_ : ℝ) => γ t) hcov ht₀ hγparam
  have hsmooth (v : V (γ t₀)) :
      ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) ∞
        (fun t => (⟨γ t, T t 0 v⟩ : TotalSpace F V)) (Icc a b) := by
    let e := trivializationAt F V (γ t₀)
    have he : γ t₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t₀)
    have harg : ContMDiff 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, F)) ∞
        (fun t : ℝ => ((t, (0 : ℝ)), e.continuousLinearMapAt ℝ (γ t₀) v)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    have h := (hTf e).comp harg.contMDiffOn (fun _ ht => ⟨ht, he⟩)
    simpa only [Function.comp_def, e.symmL_continuousLinearMapAt he] using h
  have hdiff (v : V (γ t₀)) := (hsmooth v).mdifferentiableOn (by simp)
  have hcomm (v : V (γ t₀)) : A t (T t 0 v) = T t 0 (A t₀ v) := by
    apply cov.parallel_section_eq_on_Icc hcov ht₀ (hγ.of_le (by simp))
      (fun s hs => (hA s hs).clm_bundle_apply (hdiff v s hs)) (hdiff (A t₀ v))
      ?_ (hTp 0 (A t₀ v)) (by rw [hT₀, hT₀]) t ht
    intro s hs
    rw [derivAlongWithin_clm_apply cov cov γ A (fun r => T r 0 v)
      (hA s hs) (hdiff v s hs), hApar s hs, hTp 0 v s hs]
    simp only [zero_apply, map_zero, add_zero]
  let e := (T t 0).toLinearEquiv.isometryOfInner (hTm t ht 0)
  refine ⟨e, ?_⟩
  ext v
  change T t 0 (A t₀ ((T t 0).symm v)) = A t v
  rw [← hcomm, (T t 0).apply_symm_apply]

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Hom.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/SubbundleInvariance.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

theorem homBundleCovariantDerivativeGen_subtypeL_restrict
    (cov : CovariantDerivative I F V)
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S.fiber) :
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    letI := S.vector_bundle
    let _ := S.contMDiffVectorBundle
    DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M (Fin S.rank → ℝ)
      (fun x => S.fiber x) F V (cov.restrict S hS) cov
      (fun x => (S.fiber x).subtypeL) = 0 := by
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  let _ := S.contMDiffVectorBundle
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨σ, hσ⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Fin S.rank → ℝ) (V := fun x => S.fiber x) (n := (⊤ : ℕ∞)) x u
  have h := DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_apply
    I M (Fin S.rank → ℝ) (fun x => S.fiber x) F V
    (cov.restrict S hS) cov
    (⟨fun y => (S.fiber y).subtypeL,
      ContMDiff.clm_bundle_of_map (φ := fun y => (S.fiber y).subtypeL) S.contMDiff_subtypeVal⟩ :
      Cₛ^∞⟮I; (Fin S.rank → ℝ) →L[ℝ] F,
        (fun x => S.fiber x →L[ℝ] V x)⟯)
    σ x v
  rw [hσ] at h
  have hr := cov.restrict_subtypeVal S hS σ x v
  change (S.fiber x).subtypeL (cov.restrict S hS σ x v) =
    cov (fun y => (S.fiber y).subtypeL (σ y)) x v at hr
  change _ = 0
  have h' :
      ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M (Fin S.rank → ℝ)
          (fun x => S.fiber x) F V (cov.restrict S hS) cov
          (fun y => (S.fiber y).subtypeL) x v) u) =
        cov (fun y => (S.fiber y).subtypeL (σ y)) x v -
          (S.fiber x).subtypeL (cov.restrict S hS σ x v) := by
    convert h using 1
  rw [h', hr, sub_self]

end CovariantDerivative

namespace ContMDiffVectorSubbundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem parallel_section_endpoint_mem_iff
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (cov : CovariantDerivative I F V)
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S.fiber)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {a b : ℝ} {Z : ∀ t : ℝ, V (γ t)} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0) :
    Z b ∈ S.fiber (γ b) ↔ Z a ∈ S.fiber (γ a) := by
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  let _ := S.contMDiffVectorBundle
  have hinc := (ContMDiff.clm_bundle_of_map
    (φ := fun x => (S.fiber x).subtypeL) S.contMDiff_subtypeVal).mdifferentiable (by simp)
  have hincpar := CovariantDerivative.homBundleCovariantDerivativeGen_subtypeL_restrict cov S hS
  have hlocal {c d t₀ : ℝ} (ht₀ : t₀ ∈ Icc c d) (hsub : Icc c d ⊆ Icc a b)
      (e : Trivialization (Fin S.rank → ℝ)
        (TotalSpace.proj : TotalSpace (Fin S.rank → ℝ) (fun x => S.fiber x) → M))
      [MemTrivializationAtlas e]
      (he : ∀ t ∈ Icc c d, γ t ∈ e.baseSet)
      (hi : Z t₀ ∈ S.fiber (γ t₀)) : ∀ t ∈ Icc c d, Z t ∈ S.fiber (γ t) := by
    obtain ⟨W, hW₀, hW, hpW⟩ :=
      (cov.restrict S hS).exists_parallel_section_in_trivialization_on_Icc
        (cov.contMDiff_restrict S hS hcov) e ht₀ (hγ.mono hsub) he ⟨Z t₀, hi⟩
    have hγd := (hγ.mono hsub).mdifferentiableOn (by simp)
    have hWambient : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, (W t : V (γ t))⟩ : TotalSpace F V)) (Icc c d) := by
      intro t ht
      exact ((hinc (γ t)).comp_mdifferentiableWithinAt t (hγd t ht)).clm_bundle_apply (hW t ht)
    have hWpar : ∀ t ∈ Icc c d,
        cov.derivAlongWithin γ (fun t => (W t : V (γ t))) (Icc c d) t = 0 := by
      intro t ht
      change cov.derivAlongWithin γ (fun t => (S.fiber (γ t)).subtypeL (W t)) (Icc c d) t = 0
      rw [CovariantDerivative.derivAlongWithin_clm_section_apply_of_parallel
        (cov.restrict S hS) cov (fun x => (S.fiber x).subtypeL) (hinc (γ t))
        (congrFun hincpar (γ t)) (hγd t ht) (hW t ht), hpW t ht, map_zero]
    have hZsmall : ∀ t ∈ Icc c d, cov.derivAlongWithin γ Z (Icc c d) t = 0 :=
      fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht))
    have heq := cov.parallel_section_eq_on_Icc hcov ht₀ (hγ.mono hsub)
      hWambient (hZ.mono hsub) hWpar hZsmall (congrArg Subtype.val hW₀)
    intro t ht
    rw [← heq t ht]
    exact (W t).property
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t) ⁻¹'
      (trivializationAt (Fin S.rank → ℝ) (fun x => S.fiber x) x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt (Fin S.rank → ℝ) (fun x => S.fiber x) x).open_baseSet.preimage
      hγ.continuousOn.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t,
      mem_baseSet_trivializationAt (Fin S.rank → ℝ) (fun x => S.fiber x) (γ t)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) :
      Z (τ (n + 1)) ∈ S.fiber (γ (τ (n + 1))) ↔ Z (τ n) ∈ S.fiber (γ (τ n)) := by
    obtain ⟨x, hx⟩ := hτ n
    let e := trivializationAt (Fin S.rank → ℝ) (fun x => S.fiber x) x
    have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
      ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
    have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t ∈ e.baseSet := by
      intro t ht
      exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
    have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
    constructor
    · intro hi
      exact hlocal (right_mem_Icc.mpr hle) hsub e he hi (τ n) (left_mem_Icc.mpr hle)
    · intro hi
      exact hlocal (left_mem_Icc.mpr hle) hsub e he hi (τ (n + 1)) (right_mem_Icc.mpr hle)
  have hall (n : ℕ) :
      Z (τ n) ∈ S.fiber (γ (τ n)) ↔ Z (τ 0) ∈ S.fiber (γ (τ 0)) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).trans ih
  have hb := congrArg (fun t : ℝ => Z t ∈ S.fiber (γ t)) (hN N le_rfl)
  have ha := congrArg (fun t : ℝ => Z t ∈ S.fiber (γ t)) hτ₀
  exact (Iff.of_eq hb).symm.trans ((hall N).trans (Iff.of_eq ha))

theorem mem_of_parallel_section_of_covariantly_invariant
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (cov : CovariantDerivative I F V)
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S.fiber)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} {Z : ∀ t : ℝ, V (γ t)}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) J)
    (hZpar : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hinit : Z t₀ ∈ S.fiber (γ t₀)) : ∀ t ∈ J, Z t ∈ S.fiber (γ t) := by
  have hpair {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ J) (hd : d ∈ J) :
      Z d ∈ S.fiber (γ d) ↔ Z c ∈ S.fiber (γ c) := by
    have hsub : Icc c d ⊆ J := hJ.out' hc hd
    exact S.parallel_section_endpoint_mem_iff cov hS hcov hcd (hγ.mono hsub)
      (hZ.mono hsub)
      (fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht)))
  intro t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · exact (hpair htt₀ ht ht₀).mp hinit
  · exact (hpair ht₀t ht₀ ht).mpr hinit

theorem isParallelSet_of_covariantly_invariant
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (cov : CovariantDerivative I F V)
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S.fiber)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    cov.IsParallelSet {p : TotalSpace F V | p.2 ∈ S.fiber p.1} := by
  refine ⟨?_⟩
  intro a b t₀ γ Z ht₀ hγ hZ hZpar hinit t ht
  exact S.mem_of_parallel_section_of_covariantly_invariant cov hS hcov ordConnected_Icc ht₀
    (hγ.of_le (by simp)) hZ hZpar hinit t ht

end ContMDiffVectorSubbundle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/SubbundleInvariance.lean ======
