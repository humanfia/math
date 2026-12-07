-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/RicciJetEstimate.lean, DifferentialGeometry/Geometry/Curvature/RicciSharpPerturbation.lean, DifferentialGeometry/Geometry/Curvature/RoundCylinderPerturbation.lean, DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Curvature.RicciFromJets
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Curvature.RicciSharpUniformPerturbation
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Curvature.RoundCylinder
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Topology.SigmaCompactOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciJetEstimate.lean ======
section


noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_ricci_tensor_difference_bound_of_metric_derivative_bounds
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (gRef : SmoothRiemannianMetric I M) (x : M) (ell B : ℝ)
    (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : SmoothRiemannianMetric I M,
      (∀ v : TangentSpace I x, ell * gRef.inner x v v ≤ g.inner x v v) →
      (∀ v : TangentSpace I x, ell * gRef.inner x v v ≤ h.inner x v v) →
      (∀ k : ℕ, k ≤ 2 → metricCovDerivNorm (I := I) k g gRef x ≤ B) →
      (∀ k : ℕ, k ≤ 2 → metricCovDerivNorm (I := I) k h gRef x ≤ B) →
      Real.sqrt (normSq0S (I := I) gRef x 2 (metricRicci g x - metricRicci h x)) ≤
        C * ∑ k ∈ Finset.range 3, metricDerivNorm (I := I) k g h gRef x := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis gRef x
  let J := Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))
  choose K hK hcomp using (fun j : J ↦
    ricciSub_le_dNorm gRef x ell B hell hB (basis (j 0)) (basis (j 1)))
  let C := Real.sqrt (∑ j : J, K j ^ 2) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g h hglow hhlow hgb hhb
  let S := ∑ k ∈ Finset.range 3, metricDerivNorm (I := I) k g h gRef x
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  have hinv : MetricInverseInBasis (I := I) gRef x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal gRef basis hON
  have hentry (j : J) :
      |component0S (I := I) basis (metricRicci g x - metricRicci h x) j| ≤ K j * S := by
    have heq : component0S (I := I) basis (metricRicci g x - metricRicci h x) j =
        ricciTensor g x (basis (j 0)) (basis (j 1)) -
          ricciTensor h x (basis (j 0)) (basis (j 1)) := by
      rw [component0S_apply, Tensor0SSpace.sub_apply]
      have hj : (fun a : Fin 2 ↦ basis (j a)) = vec2 (basis (j 0)) (basis (j 1)) := by
        funext a
        fin_cases a <;> rfl
      rw [hj]
      change metricRicciAt g x (vec2 (basis (j 0)) (basis (j 1))) -
        metricRicciAt h x (vec2 (basis (j 0)) (basis (j 1))) = _
      rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    rw [heq]
    exact hcomp j g h hglow hhlow hgb hhb
  have hsq : normSq0S (I := I) gRef x 2 (metricRicci g x - metricRicci h x) ≤
      (∑ j : J, K j ^ 2) * S ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq gRef x 2 basis hinv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have he := hentry j
    have hn : 0 ≤ K j * S := mul_nonneg (hK j).le hS
    have hb : (component0S (I := I) basis (metricRicci g x - metricRicci h x) j) ^ 2 ≤
        (K j * S) ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hn).mpr he
    nlinarith [hb]
  have hsum : 0 ≤ ∑ j : J, K j ^ 2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ Real.sqrt ((∑ j : J, K j ^ 2) * S ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ j : J, K j ^ 2) * S := by
      rw [Real.sqrt_mul hsum, Real.sqrt_sq hS]
    _ ≤ C * S := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hS

theorem exists_ricci_tensor_difference_bound_of_small_metric_derivatives
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (gRef : SmoothRiemannianMetric I M) (x : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I M) (ε : ℝ), ε ≤ 1 / 2 →
      (∀ k : ℕ, k ≤ 2 → metricDerivNorm (I := I) k g gRef gRef x ≤ ε) →
      Real.sqrt (normSq0S (I := I) gRef x 2 (metricRicci g x - metricRicci gRef x)) ≤ C * ε := by
  let R := ∑ k ∈ Finset.range 3, metricCovDerivNorm (I := I) k gRef gRef x
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  have hself (k : ℕ) (hk : k ≤ 2) : metricCovDerivNorm (I := I) k gRef gRef x ≤ R := by
    exact Finset.single_le_sum (f := fun j ↦ metricCovDerivNorm (I := I) j gRef gRef x)
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_range.mpr (show k < 3 by omega))
  obtain ⟨C, hC, hcompare⟩ := exists_ricci_tensor_difference_bound_of_metric_derivative_bounds
    gRef x (1 / 2) (R + 1) (by norm_num) (by linarith)
  refine ⟨3 * C, by positivity, ?_⟩
  intro g ε hε hsmall
  have hnonneg (v : TangentSpace I x) : 0 ≤ gRef.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (gRef.pos x v hv).le
  have hlow : ∀ v : TangentSpace I x, (1 / 2 : ℝ) * gRef.inner x v v ≤ g.inner x v v := by
    intro v
    have hdiff := metricDifference_abs_le g gRef gRef x v v
    rw [mul_assoc, Real.mul_self_sqrt (hnonneg v)] at hdiff
    have hlo := (abs_le.mp hdiff).1
    have hnorm := hsmall 0 (by norm_num)
    have he := mul_le_mul_of_nonneg_right (hnorm.trans hε) (hnonneg v)
    linarith
  have hlowRef : ∀ v : TangentSpace I x,
      (1 / 2 : ℝ) * gRef.inner x v v ≤ gRef.inner x v v := by
    intro v
    linarith [hnonneg v]
  have hb (k : ℕ) (hk : k ≤ 2) : metricCovDerivNorm (I := I) k g gRef x ≤ R + 1 := by
    have h := covNorm_le_add k g gRef gRef x
    have hs := hself k hk
    have hd := hsmall k hk
    linarith
  have hbRef (k : ℕ) (hk : k ≤ 2) : metricCovDerivNorm (I := I) k gRef gRef x ≤ R + 1 := by
    linarith [hself k hk]
  have hsum : (∑ k ∈ Finset.range 3, metricDerivNorm (I := I) k g gRef gRef x) ≤ 3 * ε := by
    calc
      _ ≤ ∑ _k ∈ Finset.range 3, ε :=
        Finset.sum_le_sum (fun k hk ↦ hsmall k (by have := Finset.mem_range.mp hk; omega))
      _ = _ := by simp
  calc
    _ ≤ C * ∑ k ∈ Finset.range 3, metricDerivNorm (I := I) k g gRef gRef x :=
      hcompare g gRef hlow hlowRef hb hbRef
    _ ≤ C * (3 * ε) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 3 * C * ε := by ring

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciJetEstimate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciSharpPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciSharp_difference_bound_of_tensor_difference
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g gRef : SmoothRiemannianMetric I M) (x : M) (δ ρ : ℝ) (hδ : δ < 1)
    (hmetric : metricDerivNorm (I := I) 0 g gRef gRef x ≤ δ)
    (hRicci : Real.sqrt (normSq0S (I := I) gRef x 2
      (metricRicci g x - metricRicci gRef x)) ≤ ρ) (v : TangentSpace I x) :
    let b := ricciSharp gRef x v
    let d := ricciSharp g x v - b
    Real.sqrt (gRef.inner x d d) ≤
      (ρ * Real.sqrt (gRef.inner x v v) + δ * Real.sqrt (gRef.inner x b b)) / (1 - δ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hRicci
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis gRef x
  have hcov (w : TangentSpace I x) :
      |ricciTensor g x v w - ricciTensor gRef x v w| ≤
        (ρ * Real.sqrt (gRef.inner x v v)) * Real.sqrt (gRef.inner x w w) := by
    have h := abs_apply_le_sqrt_normSq0S (I := I) gRef x 2 basis hON
      (metricRicci g x - metricRicci gRef x) (vec2 v w)
    have heq : (metricRicci g x - metricRicci gRef x) (vec2 v w) =
        ricciTensor g x v w - ricciTensor gRef x v w := by
      rw [Tensor0SSpace.sub_apply]
      change metricRicciAt g x (vec2 v w) - metricRicciAt gRef x (vec2 v w) = _
      rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    rw [heq, Fin.prod_univ_two] at h
    simp only [vec2, Fin.isValue, ite_true] at h
    exact h.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRicci (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  exact DifferentialGeometry.Geometry.Metric.metricSharp_difference_bound_of_covector_difference
    g gRef x (ricciTensor g x v).toLinearMap (ricciTensor gRef x v).toLinearMap
    δ (ρ * Real.sqrt (gRef.inner x v v)) hδ (mul_nonneg hρ (Real.sqrt_nonneg _))
    hmetric hcov

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciSharpPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoundCylinderPerturbation.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciSharp_roundCylinder_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (x : Metric.sphere (0 : E) 1 × ℝ) (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x) :
    let g := roundCylinderMetric (E := E) (n := n)
    Real.sqrt (g.inner x (ricciSharp g x v) (ricciSharp g x v)) ≤
      |((n : ℝ) - 1) / 2| * Real.sqrt (g.inner x v v) := by
  let g := roundCylinderMetric (E := E) (n := n)
  let h := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := n))
  let c := ((n : ℝ) - 1) / 2
  let u : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x := (v.1, 0)
  have he : ricciSharp g x v = c • u := by
    refine (ricciSharp_roundCylinder x v).trans ?_
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = c * 0
      ring
  have hn : Real.sqrt (g.inner x u u) ≤ Real.sqrt (g.inner x v v) := by
    apply Real.sqrt_le_sqrt
    calc
      _ = h.inner x.1 v.1 v.1 + (0 : ℝ) * 0 := cylinderMetric_inner h x u u
      _ ≤ h.inner x.1 v.1 v.1 + v.2 * v.2 := by nlinarith [sq_nonneg v.2]
      _ = _ := (cylinderMetric_inner h x v v).symm
  change Real.sqrt (g.inner x (ricciSharp g x v) (ricciSharp g x v)) ≤
    |c| * Real.sqrt (g.inner x v v)
  calc
    _ = Real.sqrt (g.inner x (c • u) (c • u)) := congrArg
      (fun z : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x ↦ Real.sqrt (g.inner x z z)) he
    _ = |c| * Real.sqrt (g.inner x u u) := Riemannian.sqrt_inner_smul g x c u
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (abs_nonneg c)

theorem exists_ricciSharp_roundCylinder_difference_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (x : Metric.sphere (0 : E) 1 × ℝ) :
    let gRef := roundCylinderMetric (E := E) (n := 2)
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : E) 1 × ℝ)) (ε : ℝ), ε ≤ 1 / 2 →
      (∀ k : ℕ, k ≤ 2 → metricDerivNorm k g gRef gRef x ≤ ε) →
      ∀ v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
        let d := ricciSharp g x v - ricciSharp gRef x v
        Real.sqrt (gRef.inner x d d) ≤ C * ε * Real.sqrt (gRef.inner x v v) := by
  let gRef := roundCylinderMetric (E := E) (n := 2)
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 + 1 from Fact.out]
    norm_num)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := ⟨by simp⟩
  obtain ⟨K, hK, hRic⟩ :=
    exists_ricci_tensor_difference_bound_of_small_metric_derivatives gRef x
  refine ⟨2 * K + 1, by positivity, ?_⟩
  intro g ε hε hsmall v
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hε1 : ε < 1 := by linarith
  have hnorm : Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gRef.inner x v v) := by
    exact (ricciSharp_roundCylinder_norm_le (E := E) (n := 2) x v).trans_eq
      (congrArg (fun c : ℝ ↦ c * Real.sqrt (gRef.inner x v v))
        (by norm_num : |((2 : ℝ) - 1) / 2| = (1 / 2 : ℝ)))
  have h := ricciSharp_difference_bound_of_tensor_difference g gRef x ε (K * ε) hε1
    (hsmall 0 (by norm_num)) (hRic g ε hε hsmall) v
  dsimp only at h ⊢
  apply h.trans
  have hb := mul_le_mul_of_nonneg_left hnorm hε0
  apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).mpr
  have hv := Real.sqrt_nonneg (gRef.inner x v v)
  have hbound : (2 * K + 1) * ε * Real.sqrt (gRef.inner x v v) * ε ≤
      (2 * K + 1) * ε * Real.sqrt (gRef.inner x v v) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  nlinarith

theorem ricciSharp_roundCylinder_difference_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ))
    (x : Metric.sphere (0 : E) 1 × ℝ) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g (roundCylinderMetric (E := E) (n := 2))
        (roundCylinderMetric (E := E) (n := 2)) x ≤ ε)
    (v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    let gRef := roundCylinderMetric (E := E) (n := 2)
    let d := ricciSharp g x v - ricciSharp gRef x v
    Real.sqrt (gRef.inner x d d) ≤ 1441 * ε * Real.sqrt (gRef.inner x v v) := by
  let gRef := roundCylinderMetric (E := E) (n := 2)
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hnorm : Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gRef.inner x v v) := by
    exact (ricciSharp_roundCylinder_norm_le (E := E) (n := 2) x v).trans_eq
      (congrArg (fun c : ℝ ↦ c * Real.sqrt (gRef.inner x v v))
        (by norm_num : |((2 : ℝ) - 1) / 2| = (1 / 2 : ℝ)))
  have h := ricciSharp_difference_bound_of_small_metric_derivatives
    (I := (𝓡 2).prod 𝓘(ℝ)) g gRef x ε hε hsmall v
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  dsimp only at h ⊢
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).mpr
  change 720 * ε * Real.sqrt (gRef.inner x v v) +
    ε * Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      1441 * ε * Real.sqrt (gRef.inner x v v) * (1 - ε)
  have hb := mul_le_mul_of_nonneg_left hnorm hε0
  have hc := mul_le_mul_of_nonneg_left hε
    (show 0 ≤ 1441 * ε * Real.sqrt (gRef.inner x v v) by positivity)
  nlinarith

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoundCylinderPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinder.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciSharp_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (x : U) (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x) :
    ricciSharp ((roundCylinderMetric (E := E) (n := n)).restrictOpen U) x v =
      ((((n : ℝ) - 1) / 2) • v.1, (0 : ℝ)) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = n + 1 from Fact.out]
    omega)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ((𝓡 n).prod 𝓘(ℝ)) U.isOpen)
  have h := ricciSharp_restrictOpen (roundCylinderMetric (E := E) (n := n)) U x v
  rw [mfderiv_subtype_val] at h
  exact h.trans (ricciSharp_roundCylinder (E := E) (n := n) (x : Metric.sphere (0 : E) 1 × ℝ) v)

theorem ricciSharp_restricted_roundCylinder_difference_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) U)
    (x : U) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U) x ≤ ε)
    (v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    let gRef := (roundCylinderMetric (E := E) (n := 2)).restrictOpen U
    let d := ricciSharp g x v - ricciSharp gRef x v
    Real.sqrt (gRef.inner x d d) ≤ 1441 * ε * Real.sqrt (gRef.inner x v v) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 + 1 from Fact.out]
    norm_num)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ((𝓡 2).prod 𝓘(ℝ)) U.isOpen)
  let gC := roundCylinderMetric (E := E) (n := 2)
  let gRef := gC.restrictOpen U
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have href (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
      ricciSharp gRef x w = ricciSharp gC (x : Metric.sphere (0 : E) 1 × ℝ) w := by
    have hh := ricciSharp_restrictOpen gC U x w
    rw [mfderiv_subtype_val] at hh
    exact hh
  have hnorm : Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gRef.inner x v v) := by
    have h := ricciSharp_roundCylinder_norm_le (E := E) (n := 2)
      (x : Metric.sphere (0 : E) 1 × ℝ) v
    norm_num only [Nat.cast_ofNat, sub_self, sub_zero, sub_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    change Real.sqrt (gC.inner (x : Metric.sphere (0 : E) 1 × ℝ)
      (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gC.inner (x : Metric.sphere (0 : E) 1 × ℝ) v v)
    rw [href]
    convert h using 1
  have h := ricciSharp_difference_bound_of_small_metric_derivatives g gRef x ε hε hsmall v
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  dsimp only at h ⊢
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  apply (div_le_iff₀ (show 0 < 1 - ε by linarith only [hε])).mpr
  change 720 * ε * Real.sqrt (gRef.inner x v v) +
    ε * Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
      1441 * ε * Real.sqrt (gRef.inner x v v) * (1 - ε)
  have hb := mul_le_mul_of_nonneg_left hnorm hε0
  have hc := mul_le_mul_of_nonneg_left hε
    (show 0 ≤ 1441 * ε * Real.sqrt (gRef.inner x v v) by positivity)
  nlinarith only [hb, hc]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinder.lean ======
