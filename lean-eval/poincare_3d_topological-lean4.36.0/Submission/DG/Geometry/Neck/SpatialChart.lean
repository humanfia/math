-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/OverlapOrientation.lean, DifferentialGeometry/Geometry/Neck/ScaleComparison.lean, DifferentialGeometry/Geometry/Neck/SpatialChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Submission.DG.Geometry.Neck.LeastRicciField
import Submission.DG.Geometry.Neck.Chart
import Submission.DG.Geometry.Curvature.Product
import Submission.DG.Geometry.Neck.Spatial
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import Submission.DG.Geometry.Metric.Convergence.Metric.TensorError

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/OverlapOrientation.lean ======
section


noncomputable section

open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Neck

theorem cylindricalChart.exists_sign_axial_gradient_bound_on_preconnected
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (C₀ C₁ : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U₀ : Set C₀.domain} {U₁ : Set C₁.domain} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (ε₀ ε₁ : ℝ) (hε₀ : ε₀ < 1 / 200000) (hε₁ : ε₁ < 1 / 200000)
    (hsmall₀ : C₀.metricCloseOn g ε₀ U₀) (hsmall₁ : C₁.metricCloseOn g ε₁ U₁)
    {S : Set M} (hS : IsPreconnected S)
    (hS₀ : S ⊆ C₀.region U₀) (hS₁ : S ⊆ C₁.region U₁) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S,
      Real.sqrt (g.inner x (gradFun g C₀.axial x - σ • gradFun g C₁.axial x)
        (gradFun g C₀.axial x - σ • gradFun g C₁.axial x)) ≤ 184712 * (ε₀ + ε₁) := by
  obtain ⟨ν₀, Y₀, _, _, hY₀, hp₀⟩ :=
    C₀.exists_least_ricci_field_close_to_gradient g hU₀ ε₀ hε₀ hsmall₀
  obtain ⟨ν₁, Y₁, _, _, hY₁, hp₁⟩ :=
    C₁.exists_least_ricci_field_close_to_gradient g hU₁ ε₁ hε₁ hsmall₁
  have hsign (x : M) (hx : x ∈ S) : Y₀ x = Y₁ x ∨ Y₀ x = -Y₁ x := by
    obtain ⟨hn₀, he₀, hm₀, _, _, _, _, _⟩ := hp₀ x (hS₀ hx)
    obtain ⟨hn₁, he₁, hm₁, _, hs₁, _, _, _⟩ := hp₁ x (hS₁ hx)
    exact (least_ricci_eigenpair_eq_or_eq_neg g x
      (ν₀ x) (ν₁ x) (Y₀ x) (Y₁ x) hn₀ hn₁ he₀ he₁ hm₀ hm₁ hs₁).2
  let f : M → ℝ := fun x => g.inner x (Y₀ x) (Y₁ x)
  have hf : ContinuousOn f S := by
    have ht : ContMDiffOn J (J.prod 𝓘(ℝ)) ∞
        (fun x => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) x (f x)) S :=
      ContMDiffOn.clm_bundle_apply₂ (E₁ := TangentSpace J) (E₂ := TangentSpace J)
        (E₃ := fun _ : M => ℝ) (b := id) (ψ := fun x => g.inner x)
        (v := Y₀) (w := Y₁) g.contMDiff.contMDiffOn (hY₀.mono hS₀) (hY₁.mono hS₁)
    have hsmooth : ContMDiffOn J 𝓘(ℝ) ∞ f S := by
      intro x hx
      exact (contMDiffWithinAt_totalSpace.mp (ht x hx)).2
    exact hsmooth.continuousOn
  have hfval (x : M) (hx : x ∈ S) : f x = 1 ∨ f x = -1 := by
    have hn₁ := (hp₁ x (hS₁ hx)).1
    rcases hsign x hx with heq | heq
    · exact Or.inl (by dsimp only [f]; rw [heq, hn₁])
    · exact Or.inr (by dsimp only [f]; rw [heq]; simp only [map_neg, neg_apply, hn₁])
  have hfzero (x : M) (hx : x ∈ S) : f x ≠ 0 := by
    rcases hfval x hx with h | h <;> rw [h] <;> norm_num
  have horient : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S, Y₀ x = σ • Y₁ x := by
    rcases hS.mapsTo_Ioi_or_Iio hf hfzero with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro x hx
      rw [one_smul]
      rcases hsign x hx with heq | heq
      · exact heq
      · have hp : 0 < f x := hpos hx
        have hn₁ := (hp₁ x (hS₁ hx)).1
        have hn : f x = -1 := by
          dsimp only [f]
          rw [heq]
          simp only [map_neg, neg_apply, hn₁]
        linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro x hx
      rw [neg_one_smul]
      rcases hsign x hx with heq | heq
      · have hn : f x < 0 := hneg hx
        have hn₁ := (hp₁ x (hS₁ hx)).1
        have hp : f x = 1 := by dsimp only [f]; rw [heq, hn₁]
        linarith
      · exact heq
  obtain ⟨σ, hσ, heq⟩ := horient
  refine ⟨σ, hσ, ?_⟩
  intro x hx
  have hg₀ := (hp₀ x (hS₀ hx)).2.2.2.2.2.2.2
  have hg₁ := (hp₁ x (hS₁ hx)).2.2.2.2.2.2.2
  let a := gradFun g C₀.axial x
  let b := gradFun g C₁.axial x
  have hdiff : a - σ • b = -(Y₀ x - a) + σ • (Y₁ x - b) := by
    rw [heq x hx, smul_sub]
    abel
  have hneg : Real.sqrt (g.inner x (-(Y₀ x - a)) (-(Y₀ x - a))) =
      Real.sqrt (g.inner x (Y₀ x - a) (Y₀ x - a)) := by
    simp only [map_neg, neg_apply, neg_neg]
  have hnorm : Real.sqrt (g.inner x (σ • (Y₁ x - b)) (σ • (Y₁ x - b))) =
      Real.sqrt (g.inner x (Y₁ x - b) (Y₁ x - b)) := by
    rcases hσ with rfl | rfl
    · rw [one_smul]
    · simp only [neg_one_smul, map_neg, neg_apply, neg_neg]
  have ht := DifferentialGeometry.Geometry.Riemannian.sqrt_inner_add_le
    g x (-(Y₀ x - a)) (σ • (Y₁ x - b))
  rw [← hdiff, hneg, hnorm] at ht
  exact ht.trans ((add_le_add hg₀ hg₁).trans_eq (by ring))

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/OverlapOrientation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ScaleComparison.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Neck

private abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem abs_trace_le_of_metric_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (c : ℝ)
    (hA : ∀ v, Real.sqrt (g.inner x (A v) (A v)) ≤ c * Real.sqrt (g.inner x v v)) :
    |LinearMap.trace ℝ (TangentSpace I x) A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g b hb
  have hdiag (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      b.repr (A (b i)) i = g.inner x (A (b i)) (b i) := by
    rw [Tensor0SBundle.basis_repr_eq_sum_inv_inner (I := I) g x b _ hinv]
    simp [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric]
  have htrace : LinearMap.trace ℝ (TangentSpace I x) A =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), g.inner x (A (b i)) (b i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply] using hdiag i
  rw [htrace]
  calc
    |∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), g.inner x (A (b i)) (b i)| ≤
        ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          |g.inner x (A (b i)) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), c := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
      have hcs := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
        g x (A (b i)) (b i)
      rw [hu, Real.sqrt_one, mul_one] at hcs
      exact hcs.trans (by simpa only [hu, Real.sqrt_one, mul_one] using hA (b i))
    _ = (Module.finrank ℝ E : ℝ) * c := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]

private theorem trace_restricted_roundCylinder (O : TopologicalSpace.Opens (S × ℝ)) (x : O) :
    LinearMap.trace ℝ (TangentSpace IC x)
      (ricciSharp ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O)
        x).toLinearMap = 1 := by
  have he : (ricciSharp
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O)
      x).toLinearMap =
      LinearMap.prodMap ((1 / 2 : ℝ) •
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
        (0 : ℝ →ₗ[ℝ] ℝ) := by
    ext v
    change ricciSharp
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O) x v =
        ((1 / 2 : ℝ) • v.1, (0 : ℝ))
    convert ricciSharp_restricted_roundCylinder O x v using 1
    norm_num
  have ht := congrArg (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) he
  refine ht.trans ?_
  rw [LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, map_zero]
  norm_num

private theorem trace_restricted_roundCylinder_sub_one_le
    (O : TopologicalSpace.Opens (S × ℝ)) (g : SmoothRiemannianMetric IC O)
    (x : O) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O)
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O) x ≤ ε) :
    |LinearMap.trace ℝ (TangentSpace IC x) (ricciSharp g x).toLinearMap - 1| ≤ 4323 * ε := by
  let gRef := (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen O
  have h := abs_trace_le_of_metric_bound gRef x
    ((ricciSharp g x).toLinearMap - (ricciSharp gRef x).toLinearMap) (1441 * ε)
    (ricciSharp_restricted_roundCylinder_difference_bound O g x ε hε hsmall)
  rw [map_sub, trace_restricted_roundCylinder O x] at h
  convert h using 1
  norm_num
  ring

private theorem trace_ricciSharp_pullback
    {E F H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [BoundarylessManifold I M] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x)
      (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap =
        LinearMap.trace ℝ (TangentSpace J (Φ x)) (ricciSharp g (Φ x)).toLinearMap := by
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have he (z : TangentSpace I x) : e z = mfderiv I J Φ x z :=
    congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) ↦ A z)
      (Φ.mfderivToContinuousLinearEquiv_coe (by decide))
  let A := (ricciSharp g (Φ x)).toLinearMap
  have hconj : (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap =
      e.toLinearEquiv.symm.conj A := by
    apply LinearMap.ext
    intro v
    apply e.injective
    change e (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x v) = e (e.symm (A (e v)))
    rw [e.apply_symm_apply, he, he]
    exact ricciSharp_pullbackMetricCross g Φ x v
  rw [hconj]
  exact LinearMap.trace_conj' A e.toLinearEquiv.symm

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M]

theorem cylindricalChart.scalar_comparison_of_metricCloseOn
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} (ε : ℝ) (hε : ε ≤ 1 / 2) (hsmall : C.metricCloseOn g ε U)
    (y : M) (hy : y ∈ C.region U) :
    |metricScalarAt g y / C.scale - 1| ≤ 4323 * ε := by
  rcases hy with ⟨z, ⟨x, hx, rfl⟩, rfl⟩
  let : SigmaCompactSpace C.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen IC C.domain.isOpen)
  have hrange : range (C.chart : C.domain → C.target) = univ := C.chart.surjective.range_eq
  let : SigmaCompactSpace C.target := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range C.chart.continuous)
  let e := C.chart.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hdim : Module.finrank ℝ F = 3 := by
    have h := e.toLinearEquiv.finrank_eq
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ F at h
    simpa using h.symm
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; norm_num⟩
  let gV := g.restrictOpen C.target
  have hscale : (ricciSharp (scaleMetric C.scale C.scale_pos gV) (C.chart x)).toLinearMap =
      C.scale⁻¹ • (ricciSharp gV (C.chart x)).toLinearMap := by
    ext v
    exact congrArg (fun A : TangentSpace J (C.chart x) →L[ℝ] TangentSpace J (C.chart x) ↦ A v)
      (ricciSharp_scaleMetric C.scale C.scale_pos gV (C.chart x))
  have hrestrict : (ricciSharp gV (C.chart x)).toLinearMap =
      (ricciSharp g (C.chart x : M)).toLinearMap := by
    ext v
    have h := ricciSharp_restrictOpen g C.target (C.chart x) v
    rw [mfderiv_subtype_val] at h
    exact h
  have h := trace_restricted_roundCylinder_sub_one_le C.domain
    (Diffeomorph.pullbackMetricCross (scaleMetric C.scale C.scale_pos gV) C.chart)
    x ε hε (hsmall x hx)
  rw [trace_ricciSharp_pullback, hscale, map_smul, hrestrict] at h
  rw [metricScalar_eq_trace_ricciSharp g (C.chart x : M)]
  change |C.scale⁻¹ * LinearMap.trace ℝ F (ricciSharp g (C.chart x : M)).toLinearMap - 1| ≤
    4323 * ε at h
  change |LinearMap.trace ℝ F (ricciSharp g (C.chart x : M)).toLinearMap / C.scale - 1| ≤
    4323 * ε
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private theorem abs_ratio_sub_one_le_of_common_normalization
    (R Q₀ Q₁ η : ℝ) (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁) (hη : η ≤ 1 / 2)
    (h₀ : |R / Q₀ - 1| ≤ η) (h₁ : |R / Q₁ - 1| ≤ η) :
    |Q₀ / Q₁ - 1| ≤ 4 * η := by
  have hlow : 1 / 2 ≤ R / Q₀ := by
    have h := (abs_le.mp h₀).1
    linarith only [h, hη]
  have hid : (R / Q₀) * (Q₀ / Q₁ - 1) = (R / Q₁ - 1) - (R / Q₀ - 1) := by
    field_simp
    ring
  have hdiff : |(R / Q₀) * (Q₀ / Q₁ - 1)| ≤ 2 * η := by
    rw [hid]
    exact (abs_sub _ _).trans (by linarith only [h₀, h₁])
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hlow)] at hdiff
  have hprod := mul_le_mul_of_nonneg_right hlow (abs_nonneg (Q₀ / Q₁ - 1))
  linarith only [hdiff, hprod]

theorem cylindricalChart.scale_ratio_of_metricCloseOn
    (C₀ C₁ : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U₀ : Set C₀.domain} {U₁ : Set C₁.domain}
    (ε : ℝ) (hε : ε < 1 / 200000)
    (h₀ : C₀.metricCloseOn g ε U₀) (h₁ : C₁.metricCloseOn g ε U₁)
    (y : M) (hy₀ : y ∈ C₀.region U₀) (hy₁ : y ∈ C₁.region U₁) :
    |C₀.scale / C₁.scale - 1| ≤ 17292 * ε := by
  have hsmall : ε ≤ 1 / 2 := by linarith only [hε]
  have h := abs_ratio_sub_one_le_of_common_normalization (metricScalarAt g y)
    C₀.scale C₁.scale (4323 * ε) C₀.scale_pos C₁.scale_pos (by linarith only [hε])
    (C₀.scalar_comparison_of_metricCloseOn g ε hsmall h₀ y hy₀)
    (C₁.scalar_comparison_of_metricCloseOn g ε hsmall h₁ y hy₁)
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ScaleComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialChart.lean ======
section


noncomputable section

open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}

def SpatialNeck.cylindricalChart (nk : SpatialNeck g eps p) :
    Geometry.Neck.cylindricalChart I3 (M := M) :=
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  { domain := U
    target := ⟨nk.map '' (U : Set Cylinder), image_opens_isOpen nk.map nk.domain⟩
    chart := PartialDiffeomorph.toOpensDiffeo nk.map nk.domain
    scale := metricScalarAt g p
    scale_pos := nk.Q_pos }

@[simp] theorem SpatialNeck.cylindricalChart_domain (nk : SpatialNeck g eps p) :
    (nk.cylindricalChart.domain : Set Cylinder) = univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := rfl

@[simp] theorem SpatialNeck.cylindricalChart_target (nk : SpatialNeck g eps p) :
    (nk.cylindricalChart.target : Set M) = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := rfl

@[simp] theorem SpatialNeck.cylindricalChart_scale (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.scale = metricScalarAt g p := rfl

@[simp] theorem SpatialNeck.cylindricalChart_apply (nk : SpatialNeck g eps p)
    (z : nk.cylindricalChart.domain) :
    (nk.cylindricalChart.chart z : M) = nk.map z := rfl

@[simp] theorem SpatialNeck.cylindricalChart_symm_apply (nk : SpatialNeck g eps p)
    (z : nk.cylindricalChart.target) :
    (nk.cylindricalChart.chart.symm z : Cylinder) = nk.map.symm z := rfl

private theorem cylinderReference_zero_eq_round (C : CylinderReference) :
    C.metric 0 = Geometry.Metric.roundCylinderMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hC := C.inner_eq 0 le_rfl z v w
  apply hC.trans
  rw [Geometry.Metric.roundCylinderMetric_inner]
  simp only [sub_zero, mul_one]
  rfl

variable [T2Space M]

theorem SpatialNeck.cylindricalChart_metricCloseOn (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.metricCloseOn g eps univ := by
  let C := nk.cylindricalChart
  let G := Diffeomorph.pullbackMetricCross
    (DifferentialGeometry.scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  let h := nk.cylinder.metric 0
  have herror : metricTensorField G - metricTensorField (h.restrictOpen C.domain) =
      restrictOpen0S 2 (V := C.domain) (nk.comparison.jet 0 0) := by
    ext z v
    change (metricTensorField G - metricTensorField (h.restrictOpen C.domain)) z v =
      nk.comparison.jet 0 0 z.val v
    erw [nk.comparison.jet_zero, nk.comparison.pullback_eq 0 z.val z.property]
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
      metricTensorField_apply, G, Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    change metricScalarAt g p * g.inner (nk.map z.val)
        (mfderiv IC I3 (PartialDiffeomorph.toOpensDiffeo nk.map nk.domain) z (v 0))
        (mfderiv IC I3 (PartialDiffeomorph.toOpensDiffeo nk.map nk.domain) z (v 1)) -
        h.inner z.val (v 0) (v 1) = _
    erw [PartialDiffeomorph.mfderiv_toOpensDiffeo, PartialDiffeomorph.mfderiv_toOpensDiffeo]
  intro z _ a ha
  have href : Geometry.Metric.roundCylinderMetric = h :=
    (cylinderReference_zero_eq_round nk.cylinder).symm
  change metricDerivNorm a G _ _ z ≤ eps
  rw [href, ← tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    herror, KappaSolutions.tensor02CovDerivNormWith_restrictOpen0S]
  apply nk.comparison.close a 0 _ 0 (by simp) z.val z.property
  have hinv : (2 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).2
    linarith [nk.eps_small]
  have hceil : 2 ≤ Nat.ceil eps⁻¹ := by exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  simpa only [add_zero, mul_zero] using ha.trans hceil


omit [T2Space M] in
@[simp] theorem SpatialNeck.cylindricalChart_region_univ (nk : SpatialNeck g eps p) :
    nk.cylindricalChart.region univ = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨nk.cylindricalChart.chart ⟨z, hz⟩, ⟨⟨z, hz⟩, mem_univ _, rfl⟩, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature Surgery.Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}

theorem SpatialNeck.exists_sign_axial_gradient_bound_on_preconnected
    {eps₀ eps₁ : ℝ} {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps₀ p₀) (nk₁ : SpatialNeck g eps₁ p₁)
    (hε₀ : eps₀ < 1 / 200000) (hε₁ : eps₁ < 1 / 200000)
    {S : Set M} (hS : IsPreconnected S)
    (hS₀ : S ⊆ nk₀.map '' (univ ×ˢ Ioo (-eps₀⁻¹) eps₀⁻¹))
    (hS₁ : S ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps₁⁻¹) eps₁⁻¹)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S,
      Real.sqrt (g.inner x
        (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
          σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)
        (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
          σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)) ≤
        184712 * (eps₀ + eps₁) := by
  apply nk₀.cylindricalChart.exists_sign_axial_gradient_bound_on_preconnected
    nk₁.cylindricalChart g isOpen_univ isOpen_univ eps₀ eps₁ hε₀ hε₁
    nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn hS
  · simpa only [nk₀.cylindricalChart_region_univ] using hS₀
  · simpa only [nk₁.cylindricalChart_region_univ] using hS₁

theorem SpatialNeck.scalar_ratio_of_common_point {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
    (hε : eps < 1 / 200000) {x : M}
    (hx₀ : x ∈ nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hx₁ : x ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    |metricScalarAt g p₀ / metricScalarAt g p₁ - 1| ≤ 17292 * eps := by
  apply nk₀.cylindricalChart.scale_ratio_of_metricCloseOn nk₁.cylindricalChart g eps hε
    nk₀.cylindricalChart_metricCloseOn nk₁.cylindricalChart_metricCloseOn x
  · simpa only [nk₀.cylindricalChart_region_univ] using hx₀
  · simpa only [nk₁.cylindricalChart_region_univ] using hx₁

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private instance spatialNeckChartSphereDimension :
    Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}

theorem SpatialNeck.cylindricalChart_region (nk : SpatialNeck g eps x)
    (A : Set nk.cylindricalChart.domain) :
    nk.cylindricalChart.region A = nk.map '' (Subtype.val '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨nk.cylindricalChart.chart w, ⟨w, hw, rfl⟩, rfl⟩

variable [T2Space M]

theorem SpatialNeck.abs_scalar_ratio_sub_one_le (nk : SpatialNeck g eps x)
    {y : Cylinder} (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
    |metricScalarAt g (nk.map y) / metricScalarAt g x - 1| ≤ 4323 * eps := by
  apply nk.cylindricalChart.scalar_comparison_of_metricCloseOn g eps
    (by linarith [nk.eps_small]) nk.cylindricalChart_metricCloseOn
  rw [nk.cylindricalChart_region]
  exact ⟨y, ⟨⟨y, hy⟩, mem_univ _, rfl⟩, rfl⟩

theorem SpatialNeck.scalar_bounds_on_image_window (nk : SpatialNeck g eps x)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    (1 - 4323 * eps) * metricScalarAt g x ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ (1 + 4323 * eps) * metricScalarAt g x := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hl, hu⟩ := abs_le.mp (nk.abs_scalar_ratio_sub_one_le hz)
  constructor
  · apply (le_div_iff₀ nk.Q_pos).mp
    linarith
  · apply (div_le_iff₀ nk.Q_pos).mp
    linarith

variable {p : M}

theorem SpatialNeck.not_mem_image_window_of_ricci_lower_bound
    (nk : SpatialNeck g eps p) {x : M} {κ : ℝ}
    (hRic : ∀ v : TangentSpace I3 x, κ * g.inner x v v ≤ ricciTensor g x v v)
    (hκ : 5772 * metricScalarAt g p * eps < κ) :
    x ∉ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  rw [← nk.cylindricalChart_region_univ]
  exact nk.cylindricalChart.not_mem_region_of_ricci_lower_bound g (nk.eps_small.le.trans (by norm_num))
    nk.cylindricalChart_metricCloseOn hRic hκ

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialChart.lean ======
