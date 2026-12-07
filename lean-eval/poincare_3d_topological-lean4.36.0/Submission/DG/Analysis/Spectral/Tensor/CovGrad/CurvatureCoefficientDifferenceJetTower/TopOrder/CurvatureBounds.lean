-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/Section.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/Transport.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/CurvatureBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.PassZero
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Algebra
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Norm
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TraceGrid
import Submission.DG.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/Section.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_add_le_sq_sqrt riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (sigma : Equiv.Perm (Fin s))
    (R : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i
          (rsDomDomCongrSection (I := I) (M := M) g r s sigma R)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i R).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g r s sigma R
    (rsDomDomCongrSection (I := I) (M := M) g r s sigma R)
    (fun y d => by
      rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) (k : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
        ((iteratedCovGrad (I := I) g 0 2 k
          (ccTensor02Symm (I := I) (M := M) g P)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
        ((iteratedCovGrad (I := I) g 0 2 k P).toSection x) := by
  rw [iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g P k]
  rw [show (((1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k P +
      (1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) P)).toSection x) =
      ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k P).toSection x +
        ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k
          (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) P)).toSection x from by
    rw [SmoothCcTensor.toSection_add]
    rfl]
  refine (riemannianFiberNormSq_add_le_sq_sqrt
    (I := I) (M := M) g 0 (2 + k) x _ _).trans ?_
  rw [show (((1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k P).toSection x) =
      (1 / 2 : ℝ) • (iteratedCovGrad (I := I) g 0 2 k P).toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [show (((1 / 2 : ℝ) • iteratedCovGrad (I := I) g 0 2 k
      (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) P)).toSection x) =
      (1 / 2 : ℝ) • (iteratedCovGrad (I := I) g 0 2 k
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) P)).toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul,
    DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g (Equiv.swap (0 : Fin 2) 1) P k x]
  set A := riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
    ((iteratedCovGrad (I := I) g 0 2 k P).toSection x) with hA_def
  have hA0 : 0 ≤ A := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (2 + k) x _
  have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2 * A) =
      (1 / 2 : ℝ) * Real.sqrt A := by
    rw [Real.sqrt_mul (by positivity) A, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hs]
  nlinarith [Real.sq_sqrt hA0, Real.sqrt_nonneg A]

end Spectral
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Integral.Connection

alias riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq :=
  DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/Section.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/Transport.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le riemannianFiberNormSq_sum_le_card_mul)

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (gFibreOpBound ccTensorBilinSymm ccTensorBilin ccTensorBilin_apply ccTensorModel
    ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace CurvatureCoefficientDifferenceJetTower
end CurvatureCoefficientDifferenceJetTower

open CurvatureCoefficientDifferenceJetTower

section TopOrderSeparatedTransportMirrors

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma castCcTensorRank_refl (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a : ℕ} (h : a = a)
    (W : SmoothCcTensor g₀ r a) : castCcTensorRank g₀ r h W = W := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
lemma covGrad_castCcTensorRank (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W : SmoothCcTensor g₀ r a) :
    covGrad (I := I) (M := M) g₀ r b (castCcTensorRank g₀ r h W) =
      castCcTensorRank g₀ r (by omega : a + 1 = b + 1)
        (covGrad (I := I) (M := M) g₀ r a W) := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma castCcTensorRank_trans (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (W : SmoothCcTensor g₀ r a) :
    castCcTensorRank g₀ r h₂ (castCcTensorRank g₀ r h₁ W) =
      castCcTensorRank g₀ r (h₁.trans h₂) W := by
  subst h₁; subst h₂; rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma castCcTensorRank_sub (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W W' : SmoothCcTensor g₀ r a) :
    castCcTensorRank g₀ r h (W - W') = castCcTensorRank g₀ r h W - castCcTensorRank g₀ r h W' := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma castCcTensorRank_add (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W W' : SmoothCcTensor g₀ r a) :
    castCcTensorRank g₀ r h (W + W') = castCcTensorRank g₀ r h W + castCcTensorRank g₀ r h W' := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma exists_iteratedCovGrad_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M)
    {s : ℕ} (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) (i : ℕ) :
    ∃ σ' : Equiv.Perm (Fin (s + i)),
      iteratedCovGrad (I := I) g₀ 0 s i (domDomCongrSection (I := I) g₀ σ S) =
        domDomCongrSection (I := I) g₀ σ' (iteratedCovGrad (I := I) g₀ 0 s i S) := by
  obtain ⟨σ', hσ'⟩ := exists_iteratedCovGrad_unit_toModel_domDomCongr (I := I) (M := M)
    g₀ s σ S (domDomCongrSection (I := I) g₀ σ S)
    (fun y => domDomCongrSection_unitModel (I := I) g₀ σ S y) i
  refine ⟨σ', ?_⟩
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  rw [hσ' x, domDomCongrSection_unitModel]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma exists_covGrad_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M)
    {s : ℕ} (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) :
    ∃ σ' : Equiv.Perm (Fin (s + 1)),
      covGrad (I := I) (M := M) g₀ 0 s (domDomCongrSection (I := I) g₀ σ S) =
        domDomCongrSection (I := I) g₀ σ' (covGrad (I := I) (M := M) g₀ 0 s S) := by
  obtain ⟨σ', hσ'⟩ := exists_iteratedCovGrad_domDomCongrSection_eq (I := I) (M := M) g₀ σ S 1
  rw [show iteratedCovGrad (I := I) g₀ 0 s 1 (domDomCongrSection (I := I) g₀ σ S) =
      covGrad (I := I) (M := M) g₀ 0 s (domDomCongrSection (I := I) g₀ σ S) from by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]; rfl] at hσ'
  rw [show iteratedCovGrad (I := I) g₀ 0 s 1 S =
      covGrad (I := I) (M := M) g₀ 0 s S from by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]; rfl] at hσ'
  exact ⟨σ', hσ'⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_refl (g₀ : SmoothRiemannianMetric I M) {s : ℕ}
    (S : SmoothCcTensor g₀ 0 s) :
    domDomCongrSection (I := I) g₀ (Equiv.refl (Fin s)) S = S := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  rw [domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_comp (g₀ : SmoothRiemannianMetric I M) {s : ℕ}
    (σ τ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) :
    domDomCongrSection (I := I) g₀ τ (domDomCongrSection (I := I) g₀ σ S) =
      domDomCongrSection (I := I) g₀ (σ.trans τ) S := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.domDomCongr_apply, Equiv.trans_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_add (g₀ : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S S' : SmoothCcTensor g₀ 0 s) :
    domDomCongrSection (I := I) g₀ σ (S + S') =
      domDomCongrSection (I := I) g₀ σ S + domDomCongrSection (I := I) g₀ σ S' := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  have hadd : ∀ (A B : SmoothCcTensor g₀ 0 s) (y : M),
      unitModel (I := I) (M := M) g₀ s (A + B) y =
        unitModel (I := I) (M := M) g₀ s A y + unitModel (I := I) (M := M) g₀ s B y := by
    intro A B y
    simp only [unitModel]
    rw [show ((A + B).toSection y) = A.toSection y + B.toSection y from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    rw [add_apply, Tensor0SSpace.toModel_add]
  rw [hadd, domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    domDomCongrSection_unitModel, hadd S S' x]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [add_apply, ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
lemma iteratedCovGrad_covGrad_eq_castCcTensorRank (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g₀ r s) (i : ℕ) :
    iteratedCovGrad (I := I) g₀ r (s + 1) i (covGrad (I := I) (M := M) g₀ r s W) =
      castCcTensorRank g₀ r (by omega : s + (i + 1) = (s + 1) + i)
        (iteratedCovGrad (I := I) g₀ r s (i + 1) W) := by
  induction i with
  | zero =>
      rw [iteratedCovGrad_zero, iteratedCovGrad_succ, iteratedCovGrad_zero]
      rfl
  | succ i ih =>
      rw [iteratedCovGrad_succ, ih]
      rw [covGrad_castCcTensorRank (I := I) (M := M) g₀ r
        (by omega : s + (i + 1) = (s + 1) + i)]
      rw [show iteratedCovGrad (I := I) g₀ r s (i + 1 + 1) W =
          covGrad (I := I) (M := M) g₀ r (s + (i + 1))
            (iteratedCovGrad (I := I) g₀ r s (i + 1) W) from by
        rw [iteratedCovGrad_succ]]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma exists_iteratedCovGrad_rsDomDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : Equiv.Perm (Fin s)) (Z : SmoothCcTensor g₀ r s) (i : ℕ) :
    ∃ σ' : Equiv.Perm (Fin (s + i)),
      ∀ x : M,
        ((iteratedCovGrad (I := I) g₀ r s i
            (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ Z)).toSection x :
          Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + i) I x) =
        rsDomDomCongr (I := I) (M := M) σ'
          ((iteratedCovGrad (I := I) g₀ r s i Z).toSection x) := by
  induction i with
  | zero =>
      refine ⟨σ, fun x => ?_⟩
      rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
      rfl
  | succ i ih =>
      obtain ⟨σ', hσ'⟩ := ih
      refine ⟨Equiv.Perm.decomposeFin.symm (0, σ'), fun x => ?_⟩
      rw [iteratedCovGrad_succ, iteratedCovGrad_succ]
      apply ContinuousLinearMap.ext
      intro d
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro v
      have hL := covGrad_rs_toModel_domDomCongr (I := I) (M := M) g₀ r (s + i) σ'
        (iteratedCovGrad (I := I) g₀ r s i Z)
        (iteratedCovGrad (I := I) g₀ r s i
          (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ Z))
        (fun y d' => by
          rw [hσ' y]
          exact toModel_rsDomDomCongr_apply (I := I) (M := M) σ' _ d') x d v
      refine hL.trans ?_
      exact (congrArg (fun f => f v) (toModel_rsDomDomCongr_apply (I := I) (M := M)
        (Equiv.Perm.decomposeFin.symm (0, σ'))
        ((covGrad (I := I) (M := M) g₀ r (s + i)
          (iteratedCovGrad (I := I) g₀ r s i Z)).toSection x) d)).symm

end CurvatureCoefficientDifferenceJetTower

section MetricLowering

namespace CurvatureCoefficientDifferenceJetTower

def riemannianMetricCovariantTensor (g₀ : SmoothRiemannianMetric I M) (x : M) : Tensor0SSpace 2 I x :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
    { toFun := fun m => g₀.inner x (m 0) (m 1)
      map_update_add' := by
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        intro _ m i a a'
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h10, not_false_eq_true, map_add,
            add_apply]
      map_update_smul' := by
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        intro _ m i c a
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h10, not_false_eq_true, map_smul,
            smul_apply, RingHom.id_apply]
      cont := ((g₀.inner x).continuous.comp (continuous_apply 0)).clm_apply
        (continuous_apply 1) }
    : Tensor0SSpace 2 I x)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma riemannianMetricCovariantTensor_apply (g₀ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 2 → TangentSpace I x) :
    riemannianMetricCovariantTensor (I := I) g₀ x m = g₀.inner x (m 0) (m 1) := rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannianMetricCovariantTensor_contMDiff (g₀ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x (riemannianMetricCovariantTensor (I := I) g₀ x)) := by
  classical
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (riemannianMetricCovariantTensor (I := I) g₀ x :
        Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x (Y (σ 0) x) (Y (σ 1) x)) x₀ :=
    (contMDiff_g_inner_of_smooth_sections (I := I) g₀ (Y (σ 0)) (Y (σ 1))).contMDiffAt
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframeEq : ∀ k : Fin 2, e₁.symmL ℝ x (b (σ k)) = (Y (σ k)) x := by
    intro k
    rw [hYx (σ k), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact e₁.symmL_apply hx₁ (b (σ k))
  change g₀.inner x (e₁.symmL ℝ x (b (σ 0))) (e₁.symmL ℝ x (b (σ 1))) = _
  rw [hframeEq 0, hframeEq 1]

def riemannianMetricCovariantTensorField (g₀ : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  letI := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  ⟨fun x => riemannianMetricCovariantTensor (I := I) g₀ x, riemannianMetricCovariantTensor_contMDiff (I := I) g₀⟩

def riemannianMetricCcTensor (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (riemannianMetricCovariantTensorField (I := I) g₀)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma riemannianMetricCcTensor_unitModel (g₀ : SmoothRiemannianMetric I M) (x : M) :
    unitModel (I := I) (M := M) g₀ 2 (riemannianMetricCcTensor (I := I) (M := M) g₀) x =
      Tensor0SSpace.toModel (riemannianMetricCovariantTensor (I := I) g₀ x) := by
  rw [unitModel]
  rw [show (riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x
        (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (riemannianMetricCovariantTensorField (I := I) g₀ x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_covector_apply (x : M) (om : Tensor0SSpace 1 I x)
    (m : Fin 1 → E) :
    Tensor0SSpace.toModel om m =
      cotangentToDual (I := I) (x := x) om
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [show m = (fun _ : Fin 1 => m 0) from by
    funext k; fin_cases k; rfl]
  rw [cotangentToDual_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianMetricCovariantTensor_curry_eq_flat (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (riemannianMetricCovariantTensor (I := I) g₀ x) v =
      g0FlatCLM (I := I) g₀ x v := by
  apply tensor0SSpace_ext (𝕜 := ℝ) 1 x
  intro w
  rfl

noncomputable def lowerContravariantSlot (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Z : SmoothCcTensor g₀ 1 (s + 1)) : SmoothCcTensor g₀ 0 (s + 2) :=
  operatorFieldApply (I := I) (M := M) g₀ 2 (s + 2)
    (slotExtend (I := I) (M := M) g₀ 1 (s + 1) Z) (riemannianMetricCcTensor (I := I) (M := M) g₀)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma riemannianMetricCcTensor_toSection_unitTensor (g₀ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x)
      (unitTensor (I := I) (M := M) x) = riemannianMetricCovariantTensor (I := I) g₀ x := by
  apply Tensor0SSpace.toModel_injective
  have h := riemannianMetricCcTensor_unitModel (I := I) (M := M) g₀ x
  rw [unitModel] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma lowerContravariantSlot_unitModel_apply (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Z : SmoothCcTensor g₀ 1 (s + 1)) (x : M) (m : Fin (s + 2) → E) :
    unitModel (I := I) (M := M) g₀ (s + 2) (lowerContravariantSlot (I := I) (M := M) g₀ s Z) x m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Z.toSection x)
          (g0FlatCLM (I := I) g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))))
        (Matrix.vecTail m) := by
  classical
  rw [unitModel]
  rw [show ((lowerContravariantSlot (I := I) (M := M) g₀ s Z).toSection x
        (unitTensor (I := I) (M := M) x)) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (slotExtend (I := I) (M := M) g₀ 1 (s + 1) Z).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x)
          (unitTensor (I := I) (M := M) x)) from rfl]
  rw [riemannianMetricCcTensor_toSection_unitTensor (I := I) (M := M) g₀ x]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (slotExtend (I := I) (M := M) g₀ 1 (s + 1) Z).toSection x)
        (riemannianMetricCovariantTensor (I := I) g₀ x)) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Z.toSection x).comp
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            (riemannianMetricCovariantTensor (I := I) g₀ x))) from rfl]
  rw [show m = Fin.cons (m 0) (Matrix.vecTail m) from by
    funext k
    refine Fin.cases rfl (fun j => rfl) k]
  rw [← TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := s + 1)
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from Z.toSection x).comp
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
          (riemannianMetricCovariantTensor (I := I) g₀ x))))]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  rw [riemannianMetricCovariantTensor_curry_eq_flat (I := I) (M := M) g₀ x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  simp only [Fin.cons_zero, Matrix.vecTail]
  rw [show Fin.cons (m 0) (m ∘ Fin.succ) ∘ Fin.succ = m ∘ Fin.succ from by
    funext k
    simp only [Function.comp_apply, Fin.cons_succ]]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma interiorProduct_toModel_apply (s : ℕ) (x : M) (vv : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x vv D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x vv) w) := by
  have h1 : Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x vv D) =
      Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x vv) (Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lowerContravariantSlot_cometricRaiseSlot0Field (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g₀ 0 (s + 2)) :
    lowerContravariantSlot (I := I) (M := M) g₀ s
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W) = W := by
  classical
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [lowerContravariantSlot_unitModel_apply (I := I) (M := M) g₀ s
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W) x m]
  rw [cometricRaiseSlot0Field_toSection (I := I) (M := M) g₀ s W x]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
      (unitTensor (I := I) (M := M) x))
    (g0FlatCLM (I := I) g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))]
  rw [interiorProduct_toModel_apply (I := I) (M := M) (s + 1) x
    (inverseMetricSharpFib (I := I) g₀ x
      (g0FlatCLM (I := I) g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))))
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
      (unitTensor (I := I) (M := M) x)) (Matrix.vecTail m)]
  rw [inverseMetricSharpFib_g0FlatCLM]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [unitModel]
  refine congrArg _ ?_
  funext k
  refine Fin.cases rfl (fun j => rfl) k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma exists_iteratedCovGrad_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M)
    (s : ℕ) (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((s + i) + 2)),
      iteratedCovGrad (I := I) g₀ 1 (s + 1) i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W) =
        castCcTensorRank g₀ 1 (by omega : (s + i) + 1 = (s + 1) + i)
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ (s + i)
            (domDomCongrSection (I := I) g₀ σ
              (castCcTensorRank g₀ 0 (by omega : (s + 2) + i = (s + i) + 2)
                (iteratedCovGrad (I := I) g₀ 0 (s + 2) i W)))) := by
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, ?_⟩
      rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
      rw [show (castCcTensorRank g₀ 0 (by omega : (s + 2) + 0 = (s + 0) + 2) W) = W from rfl]
      rw [domDomCongrSection_refl (I := I) (M := M) g₀ W]
      rfl
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨σ', hσ'⟩ := exists_covGrad_domDomCongrSection_eq (I := I) (M := M) g₀ σ
        (castCcTensorRank g₀ 0 (by omega : (s + 2) + i = (s + i) + 2)
          (iteratedCovGrad (I := I) g₀ 0 (s + 2) i W))
      refine ⟨σ'.trans (Equiv.swap (0 : Fin ((s + i) + 2 + 1)) 1), ?_⟩
      rw [iteratedCovGrad_succ, hσ]
      rw [covGrad_castCcTensorRank (I := I) (M := M) g₀ 1
        (by omega : (s + i) + 1 = (s + 1) + i)]
      rw [covGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (s + i)]
      rw [hσ']
      rw [domDomCongrSection_comp (I := I) (M := M) g₀ σ'
        (Equiv.swap (0 : Fin ((s + i) + 2 + 1)) 1)]
      rw [covGrad_castCcTensorRank (I := I) (M := M) g₀ 0
        (by omega : (s + 2) + i = (s + i) + 2)]
      rw [← iteratedCovGrad_succ]
      rfl

end CurvatureCoefficientDifferenceJetTower

end MetricLowering

section HeadTransport

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        ((domDomCongrSection (I := I) g₀ σ S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (S.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M)
    g₀ σ S 0 x
  rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_castCcTensorRank_eq (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (W : SmoothCcTensor g₀ r a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r b x
        ((castCcTensorRank g₀ r h W).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ r a x (W.toSection x) := by
  subst h; rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma tensorRS_domDomCongr_sub {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T T' : TensorRSSpace r s I x) :
    rsDomDomCongr (I := I) (M := M) σ (T - T') =
      rsDomDomCongr (I := I) (M := M) σ T - rsDomDomCongr (I := I) (M := M) σ T' := by
  apply ContinuousLinearMap.ext
  intro d
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hL := congrArg (fun f => f v)
    (toModel_rsDomDomCongr_apply (I := I) (M := M) σ (T - T') d)
  refine hL.trans ?_
  have e1 : ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T - T') d) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d -
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T') d := rfl
  have e2 : ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        rsDomDomCongr (I := I) (M := M) σ T - rsDomDomCongr (I := I) (M := M) σ T') d) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          rsDomDomCongr (I := I) (M := M) σ T) d -
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          rsDomDomCongr (I := I) (M := M) σ T') d := rfl
  have h1 : Tensor0SSpace.toModel
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        rsDomDomCongr (I := I) (M := M) σ T) d) v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v (σ k)) := by
    have := congrArg (fun f => f v) (toModel_rsDomDomCongr_apply (I := I) (M := M) σ T d)
    refine this.trans ?_
    simp only [ContinuousMultilinearMap.domDomCongr_apply]
  have h2 : Tensor0SSpace.toModel
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        rsDomDomCongr (I := I) (M := M) σ T') d) v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T') d)
        (fun k => v (σ k)) := by
    have := congrArg (fun f => f v) (toModel_rsDomDomCongr_apply (I := I) (M := M) σ T' d)
    refine this.trans ?_
    simp only [ContinuousMultilinearMap.domDomCongr_apply]
  calc ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T - T') d)) v
      = Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T - T') d)
          (fun k => v (σ k)) := by
        simp only [ContinuousMultilinearMap.domDomCongr_apply]
    _ = Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d -
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T') d)
          (fun k => v (σ k)) := by rw [e1]
    _ = Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
          (fun k => v (σ k)) -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T') d)
          (fun k => v (σ k)) := by
        rw [Tensor0SSpace.toModel_sub]
        simp only [sub_apply]
    _ = Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            rsDomDomCongr (I := I) (M := M) σ T) d) v -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            rsDomDomCongr (I := I) (M := M) σ T') d) v := by rw [h1, h2]
    _ = Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            rsDomDomCongr (I := I) (M := M) σ T -
              rsDomDomCongr (I := I) (M := M) σ T') d) v := by
        rw [e2, Tensor0SSpace.toModel_sub]
        simp only [sub_apply]

omit [SigmaCompactSpace M] in
lemma exists_lowerContravariantSlot_head_transport (g₀ : SmoothRiemannianMetric I M)
    (σ₀ : Equiv.Perm (Fin (2 + 2)))
    (Y : SmoothCcTensor g₀ 1 (2 + 1)) (i : ℕ) (HY : SmoothCcTensor g₀ 1 ((2 + 1) + i)) :
    ∃ Hd : SmoothCcTensor g₀ 0 ((2 + 2) + i), ∀ x : M,
      (riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x (Hd.toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x (HY.toSection x)) ∧
      (riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
          ((iteratedCovGrad (I := I) g₀ 0 (2 + 2) i
              (domDomCongrSection (I := I) g₀ σ₀
                (lowerContravariantSlot (I := I) (M := M) g₀ 2 Y)) - Hd).toSection x) ≤
        2 * ((Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
              ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
              ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y - HY).toSection x)) +
        2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ∑ k ∈ Finset.range i,
              ((Module.finrank ℝ E : ℝ) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
                  ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
                  (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x))) := by
  classical
  obtain ⟨σ₂, hσ₂⟩ := exists_iteratedCovGrad_slotExtend_rsDomDomCongr (I := I) (M := M)
    g₀ 1 (2 + 1) Y i
  obtain ⟨σ₁, hσ₁⟩ := exists_iteratedCovGrad_domDomCongrSection_eq (I := I) (M := M) g₀
    σ₀ (lowerContravariantSlot (I := I) (M := M) g₀ 2 Y) i
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  set gW : SmoothCcTensor g₀ 0 2 := riemannianMetricCcTensor (I := I) (M := M) g₀ with hgW_def
  set TransHead : SmoothCcTensor g₀ (1 + 1) (((2 + 1) + 1) + i) :=
    rsDomDomCongrSection (I := I) (M := M) g₀ (1 + 1) (((2 + 1) + 1) + i) σ₂
      (castCcTensorRank g₀ (1 + 1) (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
        (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i) HY)) with hTransHead_def
  refine ⟨domDomCongrSection (I := I) g₀ σ₁
    (operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i) TransHead gW), fun x => ?_⟩
  have hgW_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (gW.toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x _
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hTransHead_riemannianFiberNormSq : ∀ (V : SmoothCcTensor g₀ 1 ((2 + 1) + i)),
      riemannianFiberNormSq (I := I) (M := M) g₀ (1 + 1) (((2 + 1) + 1) + i) x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ (1 + 1) (((2 + 1) + 1) + i) σ₂
          (castCcTensorRank g₀ (1 + 1) (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
            (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i) V))).toSection x) =
      n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x (V.toSection x) := by
    intro V
    rw [rsDomDomCongrSection_toSection]
    rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ (1 + 1)
      (((2 + 1) + 1) + i) x σ₂ _]
    rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ (1 + 1)
      (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
      (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i) V) x]
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g₀ 1 ((2 + 1) + i) V x]
  constructor
  · rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σ₁ _ x]
    rw [operatorFieldApplication_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 2
      ((2 + 2) + i) x
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace ((2 + 2) + i) I x from
        TransHead.toSection x)
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from gW.toSection x)) ?_
    rw [hTransHead_def, hTransHead_riemannianFiberNormSq HY]
    exact le_of_eq (by ring)
  · have hcorner := iteratedCovGrad_operatorFieldApplication_eq_coeffCorner_add_lower (I := I) (M := M) g₀ 2
      (2 + 2) (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) gW i
    have hlow : lowerContravariantSlot (I := I) (M := M) g₀ 2 Y =
        operatorFieldApply (I := I) (M := M) g₀ 2 (2 + 2)
          (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) gW := rfl
    have hsplit : iteratedCovGrad (I := I) g₀ 0 (2 + 2) i
          (domDomCongrSection (I := I) g₀ σ₀
            (lowerContravariantSlot (I := I) (M := M) g₀ 2 Y)) -
          domDomCongrSection (I := I) g₀ σ₁
            (operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i) TransHead gW) =
        domDomCongrSection (I := I) g₀ σ₁
          (operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i)
              (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
                (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead) gW +
            ∑ k ∈ Finset.range i,
              ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
                  (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
                (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)) := by
      rw [hσ₁, hlow, hcorner]
      rw [← domDomCongrSection_sub (I := I) (M := M) g₀ σ₁]
      refine congrArg (fun Z => domDomCongrSection (I := I) g₀ σ₁ Z) ?_
      rw [operatorFieldApplication_sub_left (I := I) (M := M) g₀ 2 ((2 + 2) + i) _ TransHead gW]
      rw [add_sub_right_comm]
    rw [hsplit]
    rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σ₁ _ x]
    rw [show (((operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i)
          (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
            (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead) gW +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
            (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x)) =
        (operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i)
          (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
            (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead) gW).toSection x +
        (∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
            (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 ((2 + 2) + i) x _ _) ?_
    have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
        ((operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i)
          (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
            (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead) gW).toSection x) ≤
        n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (gW.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y - HY).toSection x) := by
      rw [operatorFieldApplication_toSection]
      refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 2
        ((2 + 2) + i) x _ _) ?_
      have hD : riemannianFiberNormSq (I := I) (M := M) g₀ 2 ((2 + 2) + i) x
          ((iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
            (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead).toSection x) =
          n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y - HY).toSection x) := by
        rw [show ((iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead).toSection x) =
            (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y)).toSection x -
              TransHead.toSection x from by
          rw [SmoothCcTensor.toSection_sub]; rfl]
        rw [hσ₂ x]
        rw [hTransHead_def, rsDomDomCongrSection_toSection]
        rw [← tensorRS_domDomCongr_sub (I := I) (M := M) σ₂]
        rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ (1 + 1)
          (((2 + 1) + 1) + i) x σ₂ _]
        rw [show ((castCcTensorRank g₀ (1 + 1)
              (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
              (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i)
                (iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y))).toSection x -
            (castCcTensorRank g₀ (1 + 1)
              (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
              (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i) HY)).toSection x) =
            ((castCcTensorRank g₀ (1 + 1)
              (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i)
              (slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i)
                  (iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y) -
                slotExtend (I := I) (M := M) g₀ 1 ((2 + 1) + i) HY)).toSection x) from by
          rw [castCcTensorRank_sub, SmoothCcTensor.toSection_sub]; rfl]
        rw [← slotExtend_sub (I := I) (M := M) g₀ 1 ((2 + 1) + i)]
        rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ (1 + 1)
          (by omega : (((2 + 1) + i) + 1) = ((2 + 1) + 1) + i) _ x]
        rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g₀ 1 ((2 + 1) + i) _ x]
      rw [hD]
      have hgWx := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x (gW.toSection x)
      have hYd := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
        ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y - HY).toSection x)
      exact le_of_eq (by ring)
    have hcorrectionTerm : ∀ k ∈ Finset.range i,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
            (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x) ≤
        operatorFieldApplicationGdiag (E := E) i *
          ((n * riemannianFiberNormSq (I := I) (M := M) g₀ 1
              ((2 + 1) + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW).toSection x)) := by
      intro k hk
      have hk_le : k + 1 ≤ i := by
        rw [Finset.mem_range] at hk; omega
      rw [operatorFieldComposition_toSection]
      refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0
        (2 + (k + 1)) ((2 + 2) + i) x _ _) ?_
      have hΨ : riemannianFiberNormSq (I := I) (M := M) g₀ (2 + (k + 1)) ((2 + 2) + i) x
          ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
            (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1)).toSection x) ≤
          operatorFieldApplicationGdiag (E := E) i *
            (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1
              ((2 + 1) + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) := by
        have hw := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g₀ 2
          (2 + 2) (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1) 0 hk_le x
        rw [iteratedCovGrad_zero] at hw
        rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 2 (2 + 2)
          (show (i - (k + 1)) + 0 = i - (k + 1) from by omega)
          (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) x] at hw
        refine le_trans hw ?_
        exact mul_le_mul_of_nonneg_left
          (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 (2 + 1)
            Y (i - (k + 1)) x)
          (operatorFieldApplicationGdiag_nonneg (E := E) i)
      refine le_trans (mul_le_mul_of_nonneg_right hΨ
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (k + 1)) x _)) ?_
      exact le_of_eq (by ring)
    have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
              (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
            (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x) ≤
        (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i,
            (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW).toSection x) := by
      rw [SmoothCcTensor.toSection_sum_apply]
      refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 0
        ((2 + 2) + i) x (Finset.range i) _) ?_
      rw [Finset.card_range]
      calc ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
              ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
                  (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
                (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x)
          ≤ ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
              operatorFieldApplicationGdiag (E := E) i *
                ((n * riemannianFiberNormSq (I := I) (M := M) g₀ 1
                    ((2 + 1) + (i - (k + 1))) x
                    ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW).toSection x)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk => ?_))
              (Nat.cast_nonneg i)
            exact hcorrectionTerm k hk
        _ = (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
              ∑ k ∈ Finset.range i,
                (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1
                  ((2 + 1) + (i - (k + 1))) x
                  ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW).toSection x) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => by ring)
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
            ((operatorFieldApply (I := I) (M := M) g₀ 2 ((2 + 2) + i)
              (iteratedCovGrad (I := I) g₀ 2 (2 + 2) i
                (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) - TransHead) gW).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + i) x
            ((∑ k ∈ Finset.range i,
              ccOperatorFieldComp (I := I) (M := M) g₀ 0 (2 + (k + 1)) ((2 + 2) + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 2 (2 + 2)
                  (slotExtend (I := I) (M := M) g₀ 1 (2 + 1) Y) i (k + 1))
                (iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW)).toSection x)
        ≤ 2 * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (gW.toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
                ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i Y - HY).toSection x)) +
            2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
              ∑ k ∈ Finset.range i,
                (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1
                  ((2 + 1) + (i - (k + 1))) x
                  ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) Y).toSection x)) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1) gW).toSection x)) := by
          have h2 : (0 : ℝ) ≤ 2 := by norm_num
          exact add_le_add (mul_le_mul_of_nonneg_left hA h2)
            (mul_le_mul_of_nonneg_left hB h2)
      _ = _ := by rw [hgW_def, hn_def]

end CurvatureCoefficientDifferenceJetTower

end HeadTransport

section ConnectionDifferenceCarrierSplit

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma iteratedCovGrad_connectionDifferenceSection_eq_head_add_tail (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) :
    iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
          (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
          (sharpFlatEndoCc (I := I) g₀ g₁) +
        ∑ k ∈ Finset.range j,
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
            (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) (sharpFlatEndoCc (I := I) g₀ g₁)) := by
  rw [connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀ g₁]
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ 1 1 2
    (raisedKoszul (I := I) g₀ g₁) (sharpFlatEndoCc (I := I) g₀ g₁) j]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (2 + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j k)
      (iteratedCovGrad (I := I) g₀ 1 1 k (sharpFlatEndoCc (I := I) g₀ g₁))) j]
  have hf0 : ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + 0) (2 + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j 0)
      (iteratedCovGrad (I := I) g₀ 1 1 0 (sharpFlatEndoCc (I := I) g₀ g₁)) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
        (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
        (sharpFlatEndoCc (I := I) g₀ g₁) :=
    congrArg (fun Z : SmoothCcTensor g₀ 1 (2 + j) =>
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j) Z (sharpFlatEndoCc (I := I) g₀ g₁))
      (operatorFieldApplicationLeibnizPsi_zero_right_eq (I := I) (M := M) g₀ 1 2
        (raisedKoszul (I := I) g₀ g₁) j)
  rw [hf0]
  exact add_comm _ _

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_rsDomDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : Equiv.Perm (Fin s)) (Z : SmoothCcTensor g₀ r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ r s σ Z).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Z.toSection x) := by
  rw [rsDomDomCongrSection_toSection]
  exact riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ r s x σ _

end CurvatureCoefficientDifferenceJetTower

end ConnectionDifferenceCarrierSplit

end TopOrderSeparatedTransportMirrors

section TopOrderSeparatedRungRLD

namespace CurvatureCoefficientDifferenceJetTower

lemma sum_antidiagonalTupleGrid_le_boundedFactorGridWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {W₀ K W : ℕ} (hK : W₀ ≤ K + 1) (hW : W₀ ≤ W) :
    ∑ k ∈ Finset.range W₀, Combinatorics.antidiagonalTupleGrid b k ≤
      Combinatorics.boundedFactorGridWindow b K W := by
  calc ∑ k ∈ Finset.range W₀, Combinatorics.antidiagonalTupleGrid b k
      = ∑ k ∈ Finset.range W₀, Combinatorics.boundedFactorGrid b K k :=
        Finset.sum_congr rfl (fun k hk =>
          Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b
            (by rw [Finset.mem_range] at hk; omega))
    _ ≤ Combinatorics.boundedFactorGridWindow b K W := by
        rw [Combinatorics.boundedFactorGridWindow]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hW) ?_
        intro k _ _
        exact Combinatorics.boundedFactorGrid_nonneg b hb K k

lemma connectionDifferenceResidualGridSum_le_boundedFactorGridWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    ∑ k ∈ Finset.range j, b (j - k) * Combinatorics.antidiagonalTupleGrid b (k + 1) ≤
      (j : ℝ) * Combinatorics.boundedFactorGridWindow b j (j + 2) := by
  calc ∑ k ∈ Finset.range j, b (j - k) * Combinatorics.antidiagonalTupleGrid b (k + 1)
      ≤ ∑ _k ∈ Finset.range j, Combinatorics.boundedFactorGridWindow b j (j + 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        rw [Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b
          (show k + 1 ≤ j from by omega)]
        refine le_trans (Combinatorics.single_factor_mul_boundedFactorGrid_le b hb
          (k + 1) (j - k) (by omega) (by omega)) ?_
        rw [show (k + 1) + (j - k) = j + 1 from by omega]
        exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)
    _ = (j : ℝ) * Combinatorics.boundedFactorGridWindow b j (j + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [SigmaCompactSpace M] in
theorem exists_quadraticConnectionDifferenceCc_iteratedCovGrad_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (hδ₀ : δ₀ < 1) :
    ∃ KQ : ℕ → ℝ, (∀ m, 0 ≤ KQ m) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (m : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 1 3 m
              (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) ≤
          KQ m * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (m + 1) (m + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
    (I := I) (M := M) g₀ hδ₀
  refine ⟨fun m => operatorFieldApplicationGdiag (E := E) m *
      ∑ a ∈ Finset.range (m + 1),
        ((Module.finrank ℝ E : ℝ) * CA a) *
          ((∑ l ∈ Finset.range (m + 1 - a), CA l) *
            Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2)),
    fun m => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) m)
      (Finset.sum_nonneg (fun a _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hCA_nn a))
        (mul_nonneg (Finset.sum_nonneg (fun l _ => hCA_nn l))
          (Combinatorics.windowPairCellCount_nonneg _ _)))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound m x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (m + 1) (m + 3) with hWfin_def
  have hWfin_nn : 0 ≤ Wfin := Combinatorics.boundedFactorGridWindow_nonneg b hb (m + 1) (m + 3)
  have hquad : quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 3
        (termSlotEndoPassZeroCc (I := I) (M := M) g₀
          (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
        (connectionDifferenceSection (I := I) g₁ g₀) := rfl
  rw [hquad]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ m 1 2 3
    (termSlotEndoPassZeroCc (I := I) (M := M) g₀
      (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
    (connectionDifferenceSection (I := I) g₁ g₀) x) ?_
  have hterm : ∀ a ∈ Finset.range (m + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + a) x
          ((iteratedCovGrad (I := I) g₀ 2 3 a
            (termSlotEndoPassZeroCc (I := I) (M := M) g₀
              (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
        (∑ l ∈ Finset.range (m + 1 - a),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 2 l
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) ≤
      (((Module.finrank ℝ E : ℝ) * CA a) *
        ((∑ l ∈ Finset.range (m + 1 - a), CA l) *
          Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2))) * Wfin := by
    intro a ha
    rw [Finset.mem_range] at ha
    have hΦ : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + a) x
        ((iteratedCovGrad (I := I) g₀ 2 3 a
          (termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) ≤
        ((Module.finrank ℝ E : ℝ) * CA a) *
          Combinatorics.boundedFactorGridWindow b (m + 1) (a + 2) := by
      refine le_trans (riemannianFiberNormSq_iteratedCovGrad_termSlotPass_connectionDifferenceTerm_le (I := I) (M := M)
        g₀ g₁ a x) ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine le_trans (hCA g₁ T htie hδ_le hδ0 hbound a x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCA_nn a)
      exact sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (by omega)
    have hW : (∑ l ∈ Finset.range (m + 1 - a),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 2 l
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) ≤
        (∑ l ∈ Finset.range (m + 1 - a), CA l) *
          Combinatorics.boundedFactorGridWindow b (m + 1) ((m - a) + 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun l hl => ?_)
      rw [Finset.mem_range] at hl
      refine le_trans (hCA g₁ T htie hδ_le hδ0 hbound l x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l)
      exact sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (by omega)
    have hpair : Combinatorics.boundedFactorGridWindow b (m + 1) (a + 2) *
        Combinatorics.boundedFactorGridWindow b (m + 1) ((m - a) + 2) ≤
        Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2) * Wfin := by
      refine le_trans (Combinatorics.boundedFactorGridWindow_mul_le b hb (m + 1)
        (a + 2) ((m - a) + 2) (by omega) (by omega)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Combinatorics.windowPairCellCount_nonneg _ _)
      rw [hWfin_def]
      refine Combinatorics.boundedFactorGridWindow_mono b hb (le_refl _) ?_
      omega
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + a) x
            ((iteratedCovGrad (I := I) g₀ 2 3 a
              (termSlotEndoPassZeroCc (I := I) (M := M) g₀
                (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
          (∑ l ∈ Finset.range (m + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 2 l
                (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
        ≤ (((Module.finrank ℝ E : ℝ) * CA a) *
            Combinatorics.boundedFactorGridWindow b (m + 1) (a + 2)) *
          ((∑ l ∈ Finset.range (m + 1 - a), CA l) *
            Combinatorics.boundedFactorGridWindow b (m + 1) ((m - a) + 2)) := by
          refine mul_le_mul hΦ hW (Finset.sum_nonneg (fun l _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + l) x _)) ?_
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCA_nn a))
            (Combinatorics.boundedFactorGridWindow_nonneg b hb _ _)
      _ = (((Module.finrank ℝ E : ℝ) * CA a) * (∑ l ∈ Finset.range (m + 1 - a), CA l)) *
            (Combinatorics.boundedFactorGridWindow b (m + 1) (a + 2) *
              Combinatorics.boundedFactorGridWindow b (m + 1) ((m - a) + 2)) := by ring
      _ ≤ (((Module.finrank ℝ E : ℝ) * CA a) * (∑ l ∈ Finset.range (m + 1 - a), CA l)) *
            (Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2) * Wfin) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCA_nn a))
            (Finset.sum_nonneg (fun l _ => hCA_nn l))
      _ = (((Module.finrank ℝ E : ℝ) * CA a) *
            ((∑ l ∈ Finset.range (m + 1 - a), CA l) *
              Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2))) * Wfin := by ring
  change operatorFieldApplicationGdiag (E := E) m *
      (∑ a ∈ Finset.range (m + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + a) x
            ((iteratedCovGrad (I := I) g₀ 2 3 a
              (termSlotEndoPassZeroCc (I := I) (M := M) g₀
                (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
          ∑ l ∈ Finset.range (m + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 2 l
                (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) ≤
    (operatorFieldApplicationGdiag (E := E) m *
      ∑ a ∈ Finset.range (m + 1),
        ((Module.finrank ℝ E : ℝ) * CA a) *
          ((∑ l ∈ Finset.range (m + 1 - a), CA l) *
            Combinatorics.windowPairCellCount (a + 2) ((m - a) + 2))) * Wfin
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) m)
  exact Finset.sum_le_sum hterm

omit [SigmaCompactSpace M] in
theorem exists_palatiniConnectionDifferencePair_iteratedCovGrad_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (hδ₀ : δ₀ < 1) :
    ∃ KP : ℕ → ℝ, (∀ m, 0 ≤ KP m) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (m : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + m) x
            ((iteratedCovGrad (I := I) g₀ 1 3 m
              (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2)
                  (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) +
                    quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁) -
                rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3)
                  (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) +
                    quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁))).toSection x) ≤
          KP m * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (m + 2) (m + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
    (I := I) (M := M) g₀ hδ₀
  obtain ⟨KQ, hKQ_nn, hKQ⟩ := exists_quadraticConnectionDifferenceCc_iteratedCovGrad_riemannianFiberNormSq_le (I := I) (M := M) g₀ hδ₀
  refine ⟨fun m => 8 * (CA (m + 1) + KQ m),
    fun m => by have := hCA_nn (m + 1); have := hKQ_nn m; linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound m x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set A : SmoothCcTensor g₀ 1 3 :=
    covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) +
      quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁ with hA_def
  set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (m + 2) (m + 3) with hWfin_def
  have hWfin_nn : 0 ≤ Wfin :=
    Combinatorics.boundedFactorGridWindow_nonneg b hb (m + 2) (m + 3)
  have hAjets : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + m) x
      ((iteratedCovGrad (I := I) g₀ 1 3 m A).toSection x) ≤
      (2 * CA (m + 1) + 2 * KQ m) * Wfin := by
    rw [hA_def, iteratedCovGrad_add]
    rw [show ((iteratedCovGrad (I := I) g₀ 1 3 m
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)) +
        iteratedCovGrad (I := I) g₀ 1 3 m
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) =
        (iteratedCovGrad (I := I) g₀ 1 3 m
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))).toSection x +
        (iteratedCovGrad (I := I) g₀ 1 3 m
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (3 + m) x _ _) ?_
    have hcd : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 1 3 m
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
        CA (m + 1) * Wfin := by
      rw [iteratedCovGrad_covGrad_eq_castCcTensorRank (I := I) (M := M) g₀ 1 2
        (connectionDifferenceSection (I := I) g₁ g₀) m]
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 1
        (by omega : 2 + (m + 1) = (2 + 1) + m)
        (iteratedCovGrad (I := I) g₀ 1 2 (m + 1) (connectionDifferenceSection (I := I) g₁ g₀)) x]
      refine le_trans (hCA g₁ T htie hδ_le hδ0 hbound (m + 1) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCA_nn (m + 1))
      exact sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (by omega)
    have hq : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + m) x
        ((iteratedCovGrad (I := I) g₀ 1 3 m
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) ≤
        KQ m * Wfin := by
      refine le_trans (hKQ g₁ T htie hδ_le hδ0 hbound m x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKQ_nn m)
      rw [hWfin_def]
      exact Combinatorics.boundedFactorGridWindow_mono b hb (by omega) (le_refl _)
    linarith [hcd, hq]
  rw [show ((iteratedCovGrad (I := I) g₀ 1 3 m
        (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) A -
          rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) A)).toSection x) =
      (iteratedCovGrad (I := I) g₀ 1 3 m
        (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3
          (Equiv.swap (1 : Fin 3) 2) A)).toSection x -
      (iteratedCovGrad (I := I) g₀ 1 3 m
        (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) A)).toSection x from by
    rw [iteratedCovGrad_sub, SmoothCcTensor.toSection_sub]; rfl]
  refine le_trans (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 1 (3 + m) x _ _) ?_
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 1 3
    (Equiv.swap (1 : Fin 3) 2) A m x]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 1 3
    (finRotate 3) A m x]
  linarith [hAjets]

end CurvatureCoefficientDifferenceJetTower

theorem riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_topOrderSeparated_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ),
        ∃ Hd : SmoothCcTensor g₀ 0 (4 + i),
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (Hd.toSection x) ≤
              Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
                ((iteratedCovGrad (I := I) g₀ 0 4 i
                    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) -
                  Hd).toSection x) ≤
              Kc i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3)) := by
  classical
  obtain ⟨Kt0, hKt0_nn, Kc0, hKc0_nn, hbot⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le (I := I) (M := M) g₀ hδ₀
  obtain ⟨KP, hKP_nn, hKP⟩ := exists_palatiniConnectionDifferencePair_iteratedCovGrad_riemannianFiberNormSq_le (I := I) (M := M) g₀ hδ₀
  obtain ⟨KQ, hKQ_nn, hKQ⟩ := exists_quadraticConnectionDifferenceCc_iteratedCovGrad_riemannianFiberNormSq_le (I := I) (M := M) g₀ hδ₀
  obtain ⟨cg, hcg_nn, hcg⟩ := exists_backgroundJet_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 2
    (riemannianMetricCcTensor (I := I) (M := M) g₀)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨n * cg 0 * (4 * Kt0),
    mul_nonneg (mul_nonneg hn_nn (hcg_nn 0)) (mul_nonneg (by norm_num) hKt0_nn), ?_⟩
  refine ⟨fun i => 2 * (n * cg 0 *
      (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) + 2 * KQ i))) +
      2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
        ∑ k ∈ Finset.range i, (n * KP (i - (k + 1))) * cg (k + 1)),
    fun i => by
      have h1 : (0 : ℝ) ≤ Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ) :=
        mul_nonneg (hKc0_nn (i + 1)) (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) ≤ KQ i := hKQ_nn i
      have h3 : (0 : ℝ) ≤ ∑ k ∈ Finset.range i, (n * KP (i - (k + 1))) * cg (k + 1) :=
        Finset.sum_nonneg (fun k _ => mul_nonneg (mul_nonneg hn_nn (hKP_nn _)) (hcg_nn _))
      have h4 : (0 : ℝ) ≤ (i : ℝ) * operatorFieldApplicationGdiag (E := E) i :=
        mul_nonneg (Nat.cast_nonneg _) (operatorFieldApplicationGdiag_nonneg (E := E) i)
      have h5 : (0 : ℝ) ≤ n * cg 0 := mul_nonneg hn_nn (hcg_nn 0)
      linarith [mul_nonneg h4 h3, mul_nonneg h5 (by linarith : (0:ℝ) ≤ 4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) + 2 * KQ i))], ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i
  have hpal := riemannLoweredBackgroundDifference_palatini_repr (I := I) (M := M) g₀ g₁
  set A : SmoothCcTensor g₀ 1 3 :=
    covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) +
      quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁ with hA_def
  set PA : SmoothCcTensor g₀ 1 3 :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) A -
      rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) A with hPA_def
  have hswap : lowerContravariantSlot (I := I) (M := M) g₀ 2 PA =
      domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) := by
    rw [← hpal]
    exact lowerContravariantSlot_cometricRaiseSlot0Field (I := I) (M := M) g₀ 2 _
  have hCD4 : riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ =
      domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (lowerContravariantSlot (I := I) (M := M) g₀ 2 PA) := by
    rw [hswap, domDomCongrSection_comp, Equiv.swap_swap, domDomCongrSection_refl]
  set HeadCore : SmoothCcTensor g₀ 1 (2 + (i + 1)) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
      (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (raisedKoszul (I := I) g₀ g₁))
      (sharpFlatEndoCc (I := I) g₀ g₁) with hHeadCore_def
  set HA : SmoothCcTensor g₀ 1 (3 + i) :=
    castCcTensorRank g₀ 1 (by omega : 2 + (i + 1) = 3 + i) HeadCore with hHA_def
  obtain ⟨τ₁, hτ₁⟩ := exists_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M)
    g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) A i
  obtain ⟨τ₂, hτ₂⟩ := exists_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M)
    g₀ 1 3 (finRotate 3) A i
  set HPA : SmoothCcTensor g₀ 1 (3 + i) :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA -
      rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA with hHPA_def
  obtain ⟨Hd, hHd⟩ := exists_lowerContravariantSlot_head_transport (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 4) 1) PA i HPA
  refine ⟨Hd, ?_, ?_⟩
  · intro x
    have h1 := (hHd x).1
    have hHPA_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        (HPA.toSection x) ≤
        4 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
          (HeadCore.toSection x) := by
      rw [hHPA_def]
      rw [show ((rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA -
            rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA).toSection x) =
          (rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA).toSection x -
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      refine le_trans (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 1 (3 + i) x _ _) ?_
      rw [riemannianFiberNormSq_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA x,
        riemannianFiberNormSq_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA x]
      rw [hHA_def, riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 1
        (by omega : 2 + (i + 1) = 3 + i) HeadCore x]
      linarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
        (HeadCore.toSection x)]
    have hHC := (hbot g₁ T htie hδ_le hδ0 hbound (i + 1) x).1
    rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 0 2
      (show (i + 1) + 1 = i + 2 from by omega) T x] at hHC
    have hgW := hcg 0 x
    rw [show (iteratedCovGrad (I := I) g₀ 0 2 0 (riemannianMetricCcTensor (I := I) (M := M) g₀)) =
        riemannianMetricCcTensor (I := I) (M := M) g₀ from iteratedCovGrad_zero (I := I) g₀ 0 2 _] at hgW
    have hb_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)
    have hHC_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      (HeadCore.toSection x)
    have hgW_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x
      ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x)
    have hHPA_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (3 + i) x
      (HPA.toSection x)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (Hd.toSection x)
        ≤ n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x (HPA.toSection x) := h1
      _ ≤ n * cg 0 *
          (4 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
          have hstep1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
              (HPA.toSection x) ≤
              4 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) := by
            refine le_trans hHPA_riemannianFiberNormSq ?_
            linarith [hHC]
          have hng : 0 ≤ n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
              ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) :=
            mul_nonneg hn_nn hgW_nn
          calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
                ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x (HPA.toSection x)
              ≤ n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
                  ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
                (4 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) :=
                mul_le_mul_of_nonneg_left hstep1 hng
            _ ≤ n * cg 0 *
                (4 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
                refine mul_le_mul_of_nonneg_right ?_ ?_
                · exact mul_le_mul_of_nonneg_left hgW hn_nn
                · exact mul_nonneg (by norm_num) (mul_nonneg hKt0_nn hb_nn)
      _ = n * cg 0 * (4 * Kt0) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) := by ring
  · intro x
    have h2 := (hHd x).2
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
    have hb : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hWfin_def
    have hWfin_nn : 0 ≤ Wfin :=
      Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
    rw [show (iteratedCovGrad (I := I) g₀ 0 4 i
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) =
        iteratedCovGrad (I := I) g₀ 0 4 i
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (lowerContravariantSlot (I := I) (M := M) g₀ 2 PA)) from by rw [← hCD4]]
    refine le_trans h2 ?_
    have hAdiff : iteratedCovGrad (I := I) g₀ 1 3 i A - HA =
        castCcTensorRank g₀ 1 (by omega : 2 + (i + 1) = 3 + i)
          (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
            HeadCore) +
        iteratedCovGrad (I := I) g₀ 1 3 i (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁) := by
      rw [hA_def, iteratedCovGrad_add]
      rw [show (iteratedCovGrad (I := I) g₀ 1 3 i
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))) =
          castCcTensorRank g₀ 1 (by omega : 2 + (i + 1) = 3 + i)
            (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀))
          from iteratedCovGrad_covGrad_eq_castCcTensorRank (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀) i]
      rw [hHA_def]
      rw [castCcTensorRank_sub (I := I) (M := M) g₀ 1
        (by omega : 2 + (i + 1) = 3 + i)]
      exact add_sub_right_comm _ _ _
    have hdiff_pt : ((iteratedCovGrad (I := I) g₀ 1 3 i PA - HPA).toSection x :
        Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (3 + i) I x) =
        rsDomDomCongr (I := I) (M := M) τ₁
            ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x) -
          rsDomDomCongr (I := I) (M := M) τ₂
            ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x) := by
      rw [show ((iteratedCovGrad (I := I) g₀ 1 3 i PA - HPA).toSection x) =
          (iteratedCovGrad (I := I) g₀ 1 3 i PA).toSection x - HPA.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [hPA_def, iteratedCovGrad_sub]
      rw [show ((iteratedCovGrad (I := I) g₀ 1 3 i
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) A) -
          iteratedCovGrad (I := I) g₀ 1 3 i
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) A)).toSection x) =
          (iteratedCovGrad (I := I) g₀ 1 3 i
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3
              (Equiv.swap (1 : Fin 3) 2) A)).toSection x -
          (iteratedCovGrad (I := I) g₀ 1 3 i
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) A)).toSection x
          from by rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [hτ₁ x, hτ₂ x]
      rw [hHPA_def]
      rw [show ((rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA -
            rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA).toSection x) =
          (rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₁ HA).toSection x -
            (rsDomDomCongrSection (I := I) (M := M) g₀ 1 (3 + i) τ₂ HA).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [rsDomDomCongrSection_toSection, rsDomDomCongrSection_toSection]
      rw [show ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x) =
          (iteratedCovGrad (I := I) g₀ 1 3 i A).toSection x - HA.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [tensorRS_domDomCongr_sub (I := I) (M := M) τ₁, tensorRS_domDomCongr_sub (I := I) (M := M) τ₂]
      abel
    have hPAHPA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i PA - HPA).toSection x) ≤
        4 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x) := by
      rw [hdiff_pt]
      refine le_trans (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 1 (3 + i) x _ _) ?_
      rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ 1 (3 + i) x τ₁ _,
        riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ 1 (3 + i) x τ₂ _]
      linarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x)]
    have hAHA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x) ≤
        2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin + 2 * KQ i * Wfin := by
      rw [hAdiff]
      rw [show ((castCcTensorRank g₀ 1 (by omega : 2 + (i + 1) = 3 + i)
            (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
              HeadCore) +
          iteratedCovGrad (I := I) g₀ 1 3 i
            (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) =
          (castCcTensorRank g₀ 1 (by omega : 2 + (i + 1) = 3 + i)
            (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
              HeadCore)).toSection x +
          (iteratedCovGrad (I := I) g₀ 1 3 i
            (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (3 + i) x _ _) ?_
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 1
        (by omega : 2 + (i + 1) = 3 + i) _ x]
      have hres := (hbot g₁ T htie hδ_le hδ0 hbound (i + 1) x).2
      rw [hHeadCore_def]
      have hresW : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
          ((iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (connectionDifferenceSection (I := I) g₁ g₀) -
            ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
              (iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (raisedKoszul (I := I) g₀ g₁))
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          Kc0 (i + 1) * (((i + 1 : ℕ) : ℝ) * Wfin) := by
        refine le_trans hres ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKc0_nn (i + 1))
        refine le_trans (connectionDifferenceResidualGridSum_le_boundedFactorGridWindow b hb (i + 1)) ?_
        rw [show (i + 1) + 2 = i + 3 from by omega]
      have hqW := hKQ g₁ T htie hδ_le hδ0 hbound i x
      linarith [hresW, hqW, hWfin_nn, hKc0_nn (i + 1), hKQ_nn i]
    have hcorr : ∀ k ∈ Finset.range i,
        (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
          ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) PA).toSection x)) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
            (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x) ≤
        ((n * KP (i - (k + 1))) * cg (k + 1)) * Wfin := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hPAj : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + (i - (k + 1))) x
          ((iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 1)) PA).toSection x) ≤
          KP (i - (k + 1)) * Wfin := by
        rw [hPA_def, hA_def]
        refine le_trans (hKP g₁ T htie hδ_le hδ0 hbound (i - (k + 1)) x) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKP_nn (i - (k + 1)))
        rw [hWfin_def]
        exact Combinatorics.boundedFactorGridWindow_mono b hb (by omega) (by omega)
      have hgj := hcg (k + 1) x
      have hPAj_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1
        (3 + (i - (k + 1))) x
        ((iteratedCovGrad (I := I) g₀ 1 3 (i - (k + 1)) PA).toSection x)
      have hgj_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
          (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x)
      calc (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
            ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) PA).toSection x)) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
              (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x)
          ≤ (n * (KP (i - (k + 1)) * Wfin)) * cg (k + 1) := by
            refine mul_le_mul ?_ hgj hgj_nn ?_
            · exact mul_le_mul_of_nonneg_left hPAj hn_nn
            · exact mul_nonneg hn_nn (mul_nonneg (hKP_nn _) hWfin_nn)
        _ = ((n * KP (i - (k + 1))) * cg (k + 1)) * Wfin := by ring
    have hterm2 : (∑ k ∈ Finset.range i,
        (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
          ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) PA).toSection x)) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
            (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x)) ≤
        (∑ k ∈ Finset.range i, (n * KP (i - (k + 1))) * cg (k + 1)) * Wfin := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hcorr
    have hterm1 : n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
          ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i PA - HPA).toSection x) ≤
        n * cg 0 * (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin +
          2 * KQ i * Wfin)) := by
      have hgW := hcg 0 x
      rw [show (iteratedCovGrad (I := I) g₀ 0 2 0 (riemannianMetricCcTensor (I := I) (M := M) g₀)) =
          riemannianMetricCcTensor (I := I) (M := M) g₀ from iteratedCovGrad_zero (I := I) g₀ 0 2 _] at hgW
      have hd_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
          ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i PA - HPA).toSection x) ≤
          4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin + 2 * KQ i * Wfin) := by
        refine le_trans hPAHPA ?_
        linarith [hAHA, riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (3 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 3 i A - HA).toSection x)]
      have hgW_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x
        ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x)
      have hd_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
        ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i PA - HPA).toSection x)
      calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i PA - HPA).toSection x)
          ≤ n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
              ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
            (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin + 2 * KQ i * Wfin)) :=
            mul_le_mul_of_nonneg_left hd_le (mul_nonneg hn_nn hgW_nn)
        _ ≤ n * cg 0 * (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin +
            2 * KQ i * Wfin)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgW hn_nn) ?_
            have h1 : (0 : ℝ) ≤ 2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin :=
              mul_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg (hKc0_nn _) (Nat.cast_nonneg _))) hWfin_nn
            have h2 : (0 : ℝ) ≤ 2 * KQ i * Wfin :=
              mul_nonneg (mul_nonneg (by norm_num) (hKQ_nn i)) hWfin_nn
            linarith
    calc 2 * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((riemannianMetricCcTensor (I := I) (M := M) g₀).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) i PA - HPA).toSection x)) +
        2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i,
            (n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((2 + 1) + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g₀ 1 (2 + 1) (i - (k + 1)) PA).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (k + 1)
                (riemannianMetricCcTensor (I := I) (M := M) g₀)).toSection x))
        ≤ 2 * (n * cg 0 * (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) * Wfin +
            2 * KQ i * Wfin))) +
          2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ((∑ k ∈ Finset.range i, (n * KP (i - (k + 1))) * cg (k + 1)) * Wfin)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num)) ?_
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left hterm2
            (mul_nonneg (Nat.cast_nonneg _) (operatorFieldApplicationGdiag_nonneg (E := E) i))
      _ = (2 * (n * cg 0 *
            (4 * (2 * (Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ)) + 2 * KQ i))) +
          2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ∑ k ∈ Finset.range i, (n * KP (i - (k + 1))) * cg (k + 1))) * Wfin := by
          ring

end TopOrderSeparatedRungRLD

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/Transport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/CurvatureBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le riemannianFiberNormSq_sum_le_card_mul
  riemannianFiberNormSq_zero)

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (gFibreOpBound ccTensorBilinSymm ccTensorBilin ccTensorBilin_apply ccTensorModel
    ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace CurvatureCoefficientDifferenceJetTower
end CurvatureCoefficientDifferenceJetTower

open CurvatureCoefficientDifferenceJetTower

section TopOrderSeparatedRungSlotInsert



namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma cometricRaiseSlot0Field_sub (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (W W' : SmoothCcTensor g₀ 0 (s + 2)) :
    cometricRaiseSlot0Field (I := I) (M := M) g₀ s (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ s W -
        cometricRaiseSlot0Field (I := I) (M := M) g₀ s W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s W -
        cometricRaiseSlot0Field (I := I) (M := M) g₀ s W').toSection x) =
      (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W).toSection x -
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W').toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  rw [cometricRaiseSlot0Field_toSection, cometricRaiseSlot0Field_toSection,
    cometricRaiseSlot0Field_toSection]
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (W - W').toSection x) (unitTensor (I := I) (M := M) x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
          (unitTensor (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W'.toSection x)
          (unitTensor (I := I) (M := M) x) from by
    rw [show ((W - W').toSection x) = W.toSection x - W'.toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rfl]
  apply ContinuousLinearMap.ext
  intro om
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (show TensorRSSpace 1 (s + 1) I x from
          cometricRaiseSlot0Fib g₀ s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
              (unitTensor (I := I) (M := M) x))) -
        (show TensorRSSpace 1 (s + 1) I x from
          cometricRaiseSlot0Fib g₀ s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W'.toSection x)
              (unitTensor (I := I) (M := M) x)))) om) =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        cometricRaiseSlot0Fib g₀ s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
            (unitTensor (I := I) (M := M) x))) om -
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        cometricRaiseSlot0Fib g₀ s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W'.toSection x)
            (unitTensor (I := I) (M := M) x))) om from rfl]
  rw [cometricRaiseSlot0Fib_clm_apply, cometricRaiseSlot0Fib_clm_apply,
    cometricRaiseSlot0Fib_clm_apply]
  set DW : Tensor0SSpace (s + 2) I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W.toSection x)
      (unitTensor (I := I) (M := M) x) with hDW_def
  set DW' : Tensor0SSpace (s + 2) I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from W'.toSection x)
      (unitTensor (I := I) (M := M) x) with hDW'_def
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  calc Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om) (DW - DW')) w
      = Tensor0SSpace.toModel (DW - DW')
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om)) w) :=
        interiorProduct_toModel_apply (I := I) (M := M) (s + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om) (DW - DW') w
    _ = Tensor0SSpace.toModel DW
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om)) w) -
        Tensor0SSpace.toModel DW'
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om)) w) := by
        rw [Tensor0SSpace.toModel_sub]
        simp only [sub_apply]
    _ = Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) DW) w -
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) DW') w := by
        rw [interiorProduct_toModel_apply (I := I) (M := M) (s + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om) DW w]
        rw [interiorProduct_toModel_apply (I := I) (M := M) (s + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om) DW' w]
    _ = Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) DW -
          Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) DW') w := by
        rw [Tensor0SSpace.toModel_sub]
        simp only [sub_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g₀ 0 (s + 2)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (s + 1) x
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s W).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 2) x (W.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s W 0 x
  rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma iteratedCovGrad_operatorFieldComposition_eq_coefficient_head_add_tail (g₀ : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g₀ b c) (W : SmoothCcTensor g₀ a b) (j : ℕ) :
    iteratedCovGrad (I := I) g₀ a c j (ccOperatorFieldComp (I := I) (M := M) g₀ a b c Φ W) =
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j)
          (iteratedCovGrad (I := I) g₀ b c j Φ) W +
        ∑ k ∈ Finset.range j,
          ccOperatorFieldComp (I := I) (M := M) g₀ a (b + (k + 1)) (c + j)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j (k + 1))
            (iteratedCovGrad (I := I) g₀ a b (k + 1) W) := by
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ a b c Φ W j]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g₀ a (b + k) (c + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j k)
      (iteratedCovGrad (I := I) g₀ a b k W)) j]
  have hf0 : ccOperatorFieldComp (I := I) (M := M) g₀ a (b + 0) (c + j)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ b c Φ j 0)
      (iteratedCovGrad (I := I) g₀ a b 0 W) =
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j)
        (iteratedCovGrad (I := I) g₀ b c j Φ) W :=
    congrArg (fun Z : SmoothCcTensor g₀ b (c + j) =>
      ccOperatorFieldComp (I := I) (M := M) g₀ a b (c + j) Z W)
      (operatorFieldApplicationLeibnizPsi_zero_right_eq (I := I) (M := M) g₀ b c Φ j)
  rw [hf0]
  exact add_comm _ _

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_operatorFieldComposition_parallel_argument_head_le (g₀ : SmoothRiemannianMetric I M) (p a b : ℕ)
    (Φ : SmoothCcTensor g₀ a b) (i : ℕ) (HX : SmoothCcTensor g₀ p (a + i)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ p (b + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i) HX).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ a b x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ p (a + i) x (HX.toSection x) :=
  riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ p a b Φ i HX x

omit [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_operatorFieldComposition_parallel_argument_residual_le (g₀ : SmoothRiemannianMetric I M) (p a b : ℕ)
    (Φ : SmoothCcTensor g₀ a b)
    (hΦ : covGrad (I := I) (M := M) g₀ a b Φ = 0)
    (X : SmoothCcTensor g₀ p a) (i : ℕ) (HX : SmoothCcTensor g₀ p (a + i)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ p (b + i) x
        ((iteratedCovGrad (I := I) g₀ p b i (ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ X) -
          ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i) HX).toSection x) ≤
      2 * (riemannianFiberNormSq (I := I) (M := M) g₀ a b x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ p (a + i) x
          ((iteratedCovGrad (I := I) g₀ p a i X - HX).toSection x)) := by
  have hsplit : iteratedCovGrad (I := I) g₀ p b i
        (ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ X) -
        ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i) HX =
      ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i)
          (iteratedCovGrad (I := I) g₀ p a i X - HX) +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ p (a + k) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i k)
            (iteratedCovGrad (I := I) g₀ p a k X) := by
    rw [iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ p a b Φ X i]
    rw [operatorFieldComposition_sub_right_cc (I := I) (M := M) g₀ p (a + i) (b + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i)
      (iteratedCovGrad (I := I) g₀ p a i X) HX]
    exact add_sub_right_comm _ _ _
  rw [hsplit]
  rw [show (((ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i)
        (iteratedCovGrad (I := I) g₀ p a i X - HX) +
      ∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ p (a + k) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i k)
          (iteratedCovGrad (I := I) g₀ p a k X)).toSection x)) =
      (ccOperatorFieldComp (I := I) (M := M) g₀ p (a + i) (b + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i i)
        (iteratedCovGrad (I := I) g₀ p a i X - HX)).toSection x +
      (∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ p (a + k) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i k)
          (iteratedCovGrad (I := I) g₀ p a k X)).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ p (b + i) x _ _) ?_
  have hcorr : riemannianFiberNormSq (I := I) (M := M) g₀ p (b + i) x
      ((∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ p (a + k) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ a b Φ i k)
          (iteratedCovGrad (I := I) g₀ p a k X)).toSection x) ≤ 0 := by
    refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ p a b Φ X i x) ?_
    have hzero : ∀ k ∈ Finset.range i,
        riemannianFiberNormSq (I := I) (M := M) g₀ a (b + (i - k)) x
            ((iteratedCovGrad (I := I) g₀ a b (i - k) Φ).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ p (a + k) x
            ((iteratedCovGrad (I := I) g₀ p a k X).toSection x) = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show i - k = (i - k - 1) + 1 from by omega]
      rw [iteratedCovGrad_zero_of_covGrad_zero (I := I) (M := M) g₀ a b Φ hΦ (i - k - 1)]
      rw [SmoothCcTensor.toSection_zero]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
      rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀ a (b + ((i - k - 1) + 1)) x]
      ring
    rw [Finset.sum_congr rfl hzero, Finset.sum_const, smul_zero, mul_zero]
  have hhead := le_trans
    (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ p a b Φ i
      (iteratedCovGrad (I := I) g₀ p a i X - HX) x) (le_refl _)
  linarith [hhead, hcorr]

end CurvatureCoefficientDifferenceJetTower

theorem exists_ricEndoBackgroundDifferenceField_top_order_split
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ),
        ∃ Hd : SmoothCcTensor g₀ 1 (1 + i),
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x (Hd.toSection x) ≤
              Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
                ((iteratedCovGrad (I := I) g₀ 1 1 i
                    (slotInsertEndoCc (I := I) (M := M) g₀ 0
                      (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)) -
                  Hd).toSection x) ≤
              Kc i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3)) := by
  classical
  obtain ⟨KtA, hKtA_nn, KcA, hKcA_nn, hA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_topOrderSeparated_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨S, hS_nn, hS⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨CDel, hCDel_nn, hCDel⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciMixedSharpBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cPhi, hcPhi_nn, hcPhi⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
  obtain ⟨cB, hcB_nn, hcB⟩ := exists_backgroundJet_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 1 1
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricEndoRaisedField (I := I) (M := M) g₀))
  obtain ⟨cId, hcId_nn, hcId⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  refine ⟨cPhi * KtA * S 0,
    mul_nonneg (mul_nonneg hcPhi_nn hKtA_nn) (hS_nn 0), ?_⟩
  refine ⟨fun i => 4 * (cPhi * (KcA i) * S 0) +
      4 * ((i : ℝ) * ∑ k ∈ Finset.range i,
        operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
          Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) +
      4 * (operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
        cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l))),
    fun i => by
      have h1 : (0 : ℝ) ≤ cPhi * (KcA i) * S 0 :=
        mul_nonneg (mul_nonneg hcPhi_nn (hKcA_nn i)) (hS_nn 0)
      have h2 : (0 : ℝ) ≤ (i : ℝ) * ∑ k ∈ Finset.range i,
          operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
            Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2) :=
        mul_nonneg (Nat.cast_nonneg i) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
            (hCDel_nn _)) (hS_nn _)) (Combinatorics.windowPairCellCount_nonneg _ _))
      have h3 : (0 : ℝ) ≤ operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
          cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l)) :=
        mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (Finset.sum_nonneg fun a' _ =>
          mul_nonneg (hcB_nn a') (Finset.sum_nonneg fun l _ => by
            have := hS_nn 0; have := hS_nn l; linarith))
      linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i
  obtain ⟨HdA, hHdA_head, hHdA_res⟩ := hA g₁ T htie hδ_le hδ0 hbound i
  set dTr : SmoothCcTensor g₀ 4 2 := cometricDoubleTraceField (I := I) g₀ 2 with hdTr_def
  set RLD : SmoothCcTensor g₀ 0 4 :=
    riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ with hRLD_def
  set Z : SmoothCcTensor g₀ 0 2 := ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 2 dTr RLD with hZ_def
  set ZS : SmoothCcTensor g₀ 0 2 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) Z with hZS_def
  set sF : SmoothCcTensor g₀ 1 1 := sharpFlatEndoCc (I := I) g₀ g₁ with hsF_def
  set B0f : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricEndoRaisedField (I := I) (M := M) g₀)
    with hB0f_def
  set Dg : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hDg_def
  set InsId : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)
    with hInsId_def
  set Delta : SmoothCcTensor g₀ 1 1 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
      slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricEndoRaisedField (I := I) (M := M) g₀)
    with hDelta_def
  have hdTr_par : covGrad (I := I) (M := M) g₀ 4 2 dTr = 0 :=
    cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ 2
  have hsF_split : sF = Dg + InsId := by
    rw [hsF_def, hDg_def, hInsId_def,
      sharpFlatEndoCc_eq_slotInsert_fullRaised (I := I) (M := M) g₀ g₁,
      metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
      slotInsertEndoCc_add_endo (I := I) (M := M) g₀ 0]
  have hDg_eq : Dg = sF - InsId := eq_sub_of_add_eq hsF_split.symm
  have hBmix : slotInsertEndoCc (I := I) (M := M) g₀ 0
      (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) = Delta + B0f := by
    rw [hDelta_def, hB0f_def]; abel
  have hDeltaDg : ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta Dg =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta sF -
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta InsId := by
    rw [hDg_eq]
    exact operatorFieldComposition_sub_right_cc (I := I) (M := M) g₀ 1 1 1 Delta sF InsId
  have hInsRet : ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta InsId = Delta := by
    rw [hInsId_def]
    exact operatorFieldComposition_slotInsert_id_eq (I := I) (M := M) g₀ 0 1 Delta
  have hXsplit : slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta sF +
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg := by
    calc slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)
        = (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
            slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀)) +
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) :=
          slotInsertEndoCc_zero_ricEndoBackgroundDifference_telescope (I := I) (M := M) g₀ g₁
      _ = Delta + ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 (Delta + B0f) Dg := by
          rw [← hDelta_def, ← hDg_def, hBmix]
      _ = Delta + (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta Dg +
            ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg) := by
          rw [operatorFieldComposition_add_left_cc (I := I) (M := M) g₀ 1 1 1 Delta B0f Dg]
      _ = Delta + ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta sF - Delta) +
            ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg) := by
          rw [hDeltaDg, hInsRet]
      _ = ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta sF +
            ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg := by abel
  have hΔrepr := slotInsert_ricMixedSharp_sub_ricEndoRaised_eq_raise_doubleTrace
    (I := I) (M := M) g₀ g₁
  obtain ⟨σs, hσs⟩ := exists_iteratedCovGrad_domDomCongrSection_eq (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1) Z i
  obtain ⟨σr, hσr⟩ := exists_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M)
    g₀ 0 ZS i
  set HdZ : SmoothCcTensor g₀ 0 (2 + i) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (2 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 2 dTr i i) HdA with hHdZ_def
  set HdD : SmoothCcTensor g₀ 1 (1 + i) :=
    castCcTensorRank g₀ 1 (by omega : (0 + i) + 1 = (0 + 1) + i)
      (cometricRaiseSlot0Field (I := I) (M := M) g₀ (0 + i)
        (domDomCongrSection (I := I) g₀ σr
          (castCcTensorRank g₀ 0 (by omega : (0 + 2) + i = (0 + i) + 2)
            (domDomCongrSection (I := I) g₀ σs HdZ)))) with hHdD_def
  refine ⟨ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (1 + i) HdD sF, ?_, ?_⟩
  · intro x
    have hHdD_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        (HdD.toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x (HdZ.toSection x) := by
      rw [hHdD_def]
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 1
        (by omega : (0 + i) + 1 = (0 + 1) + i) _ x]
      rw [riemannianFiberNormSq_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (0 + i) _ x]
      rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σr _ x]
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 0
        (by omega : (0 + 2) + i = (0 + i) + 2) _ x]
      rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σs _ x]
    rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 1 (1 + i) HdD sF x]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1 (1 + i) x
      _ _) ?_
    have hHdZ_le : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        (HdZ.toSection x) ≤
        cPhi * (KtA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) := by
      rw [hHdZ_def]
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_parallel_argument_head_le (I := I) (M := M) g₀ 0 4 2 dTr i HdA x) ?_
      exact mul_le_mul (hcPhi x) (hHdA_head x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + i) x _) hcPhi_nn
    have hsF0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (sF.toSection x) ≤ S 0 := by
      have h := hS g₁ T htie hδ_le hδ0 hbound 0 x
      rw [iteratedCovGrad_zero] at h
      rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
      exact h
    have hb_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)
    have hHdD_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + i) x
      (HdD.toSection x)
    have hsF_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x (sF.toSection x)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x (HdD.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (sF.toSection x)
        ≤ (cPhi * (KtA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) * S 0 := by
          refine mul_le_mul ?_ hsF0 hsF_nn ?_
          · rw [hHdD_riemannianFiberNormSq]; exact hHdZ_le
          · exact mul_nonneg hcPhi_nn (mul_nonneg hKtA_nn hb_nn)
      _ = cPhi * KtA * S 0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) := by ring
  · intro x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
    have hb : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hWfin_def
    have hWfin_nn : 0 ≤ Wfin :=
      Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
    have hWfin_one : 1 ≤ Wfin :=
      Combinatorics.one_le_boundedFactorGridWindow b hb (by omega)
    have hNdDiff : iteratedCovGrad (I := I) g₀ 1 1 i Delta - HdD =
        castCcTensorRank g₀ 1 (by omega : (0 + i) + 1 = (0 + 1) + i)
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ (0 + i)
            (domDomCongrSection (I := I) g₀ σr
              (castCcTensorRank g₀ 0 (by omega : (0 + 2) + i = (0 + i) + 2)
                (domDomCongrSection (I := I) g₀ σs
                  (iteratedCovGrad (I := I) g₀ 0 2 i Z - HdZ))))) := by
      have hNdDelta : iteratedCovGrad (I := I) g₀ 1 1 i Delta =
          castCcTensorRank g₀ 1 (by omega : (0 + i) + 1 = (0 + 1) + i)
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ (0 + i)
              (domDomCongrSection (I := I) g₀ σr
                (castCcTensorRank g₀ 0 (by omega : (0 + 2) + i = (0 + i) + 2)
                  (domDomCongrSection (I := I) g₀ σs
                    (iteratedCovGrad (I := I) g₀ 0 2 i Z))))) := by
        calc iteratedCovGrad (I := I) g₀ 1 1 i Delta
            = iteratedCovGrad (I := I) g₀ 1 (0 + 1) i
                (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 ZS) := by
              rw [hDelta_def, hΔrepr, hZS_def, hZ_def, hdTr_def, hRLD_def]
          _ = castCcTensorRank g₀ 1 (by omega : (0 + i) + 1 = (0 + 1) + i)
                (cometricRaiseSlot0Field (I := I) (M := M) g₀ (0 + i)
                  (domDomCongrSection (I := I) g₀ σr
                    (castCcTensorRank g₀ 0 (by omega : (0 + 2) + i = (0 + i) + 2)
                      (iteratedCovGrad (I := I) g₀ 0 (0 + 2) i ZS)))) := hσr
          _ = _ := by
              rw [show (iteratedCovGrad (I := I) g₀ 0 (0 + 2) i ZS) =
                  domDomCongrSection (I := I) g₀ σs
                    (iteratedCovGrad (I := I) g₀ 0 2 i Z) from by
                rw [← hσs, hZS_def]]
      rw [hNdDelta, hHdD_def]
      rw [← castCcTensorRank_sub (I := I) (M := M) g₀ 1
        (by omega : (0 + i) + 1 = (0 + 1) + i)]
      rw [← cometricRaiseSlot0Field_sub (I := I) (M := M) g₀ (0 + i)]
      rw [← domDomCongrSection_sub (I := I) (M := M) g₀ σr]
      rw [← castCcTensorRank_sub (I := I) (M := M) g₀ 0
        (by omega : (0 + 2) + i = (0 + i) + 2)]
      rw [← domDomCongrSection_sub (I := I) (M := M) g₀ σs]
    have hΔres : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 1 i Delta - HdD).toSection x) ≤
        2 * (cPhi * (KcA i * Wfin)) := by
      rw [hNdDiff]
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 1
        (by omega : (0 + i) + 1 = (0 + 1) + i) _ x]
      rw [riemannianFiberNormSq_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (0 + i) _ x]
      rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σr _ x]
      rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ 0
        (by omega : (0 + 2) + i = (0 + i) + 2) _ x]
      rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σs _ x]
      rw [hHdZ_def, hZ_def]
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_parallel_argument_residual_le (I := I) (M := M) g₀ 0 4 2 dTr
        hdTr_par RLD i HdA x) ?_
      have hres := hHdA_res x
      have hd_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 4 i RLD - HdA).toSection x)
      have hKcW_nn : 0 ≤ KcA i * Wfin := mul_nonneg (hKcA_nn i) hWfin_nn
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine mul_le_mul (hcPhi x) ?_ hd_nn hcPhi_nn
      exact hres
    set P1t := ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (1 + i)
        (iteratedCovGrad (I := I) g₀ 1 1 i Delta - HdD) sF with hP1t_def
    set P2t := ∑ k ∈ Finset.range i,
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (1 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1))
          (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF) with hP2t_def
    set P3t := iteratedCovGrad (I := I) g₀ 1 1 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg) with hP3t_def
    have hsplit : iteratedCovGrad (I := I) g₀ 1 1 i
          (slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)) -
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (1 + i) HdD sF =
        P1t + (P2t + P3t) := by
      rw [hP1t_def, hP2t_def, hP3t_def, hXsplit]
      rw [iteratedCovGrad_add (I := I) g₀ 1 1 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 Delta sF)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1 B0f Dg)]
      rw [iteratedCovGrad_operatorFieldComposition_eq_coefficient_head_add_tail (I := I) (M := M) g₀ 1 1 1 Delta sF i]
      rw [operatorFieldComposition_sub_left_cc (I := I) (M := M) g₀ 1 1 (1 + i)
        (iteratedCovGrad (I := I) g₀ 1 1 i Delta) HdD sF]
      abel
    rw [hsplit]
    rw [show ((P1t + (P2t + P3t)).toSection x) =
        P1t.toSection x + (P2t + P3t).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + i) x _ _) ?_
    rw [show ((P2t + P3t).toSection x) = P2t.toSection x + P3t.toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    have hP1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        (P1t.toSection x) ≤ 2 * (cPhi * (KcA i)) * S 0 * Wfin := by
      rw [hP1t_def]
      rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 1 (1 + i)
        (iteratedCovGrad (I := I) g₀ 1 1 i Delta - HdD) sF x]
      refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1
        (1 + i) x _ _) ?_
      have hsF0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (sF.toSection x) ≤
          S 0 := by
        have h := hS g₁ T htie hδ_le hδ0 hbound 0 x
        rw [iteratedCovGrad_zero] at h
        rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
        exact h
      have hsF_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x
        (sF.toSection x)
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i Delta - HdD).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (sF.toSection x)
          ≤ (2 * (cPhi * (KcA i * Wfin))) * S 0 := by
            refine mul_le_mul hΔres hsF0 hsF_nn ?_
            exact mul_nonneg (by norm_num)
              (mul_nonneg hcPhi_nn (mul_nonneg (hKcA_nn i) hWfin_nn))
        _ = 2 * (cPhi * (KcA i)) * S 0 * Wfin := by ring
    have hP2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        (P2t.toSection x) ≤
        ((i : ℝ) * ∑ k ∈ Finset.range i,
          operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
            Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin := by
      rw [hP2t_def]
      rw [SmoothCcTensor.toSection_sum_apply]
      refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 1
        (1 + i) x (Finset.range i) _) ?_
      rw [Finset.card_range]
      have hterm : ∀ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (1 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1))
              (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF)).toSection x) ≤
          (operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
            Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 (1 + (k + 1)) (1 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1))
          (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF) x]
        refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1
          (1 + (k + 1)) (1 + i) x _ _) ?_
        have hPsi : riemannianFiberNormSq (I := I) (M := M) g₀ (1 + (k + 1)) (1 + i) x
            ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1)).toSection x) ≤
            operatorFieldApplicationGdiag (E := E) i *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (i - (k + 1))) x
                ((iteratedCovGrad (I := I) g₀ 1 1 (i - (k + 1)) Delta).toSection x) := by
          have hw := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g₀ 1 1
            Delta i (k + 1) 0 (by omega) x
          rw [iteratedCovGrad_zero] at hw
          rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 1 1
            (show (i - (k + 1)) + 0 = i - (k + 1) from by omega) Delta x] at hw
          exact hw
        have hDeltaJets : riemannianFiberNormSq (I := I) (M := M) g₀ 1
            (1 + (i - (k + 1))) x
            ((iteratedCovGrad (I := I) g₀ 1 1 (i - (k + 1)) Delta).toSection x) ≤
            CDel (i - (k + 1)) *
              Combinatorics.boundedFactorGridWindow b (i + 1) ((i - (k + 1)) + 3) := by
          refine le_trans (hCDel g₁ T htie hδ_le hδ0 hbound (i - (k + 1)) x) ?_
          refine mul_le_mul_of_nonneg_left ?_ (hCDel_nn (i - (k + 1)))
          exact sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (by omega)
        have hsFjet : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (k + 1)) x
            ((iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF).toSection x) ≤
            S (k + 1) * Combinatorics.boundedFactorGridWindow b (i + 1) (k + 2) := by
          refine le_trans (hS g₁ T htie hδ_le hδ0 hbound (k + 1) x) ?_
          refine mul_le_mul_of_nonneg_left ?_ (hS_nn (k + 1))
          rw [Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b
            (show k + 1 ≤ i + 1 from by omega)]
          exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)
        have hpair : Combinatorics.boundedFactorGridWindow b (i + 1) ((i - (k + 1)) + 3) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (k + 2) ≤
            Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2) * Wfin := by
          refine le_trans (Combinatorics.boundedFactorGridWindow_mul_le b hb (i + 1)
            ((i - (k + 1)) + 3) (k + 2) (by omega) (by omega)) ?_
          refine mul_le_mul_of_nonneg_left ?_
            (Combinatorics.windowPairCellCount_nonneg _ _)
          rw [hWfin_def]
          refine Combinatorics.boundedFactorGridWindow_mono b hb (le_refl _) ?_
          omega
        calc riemannianFiberNormSq (I := I) (M := M) g₀ (1 + (k + 1)) (1 + i) x
              ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF).toSection x)
            ≤ (operatorFieldApplicationGdiag (E := E) i *
                (CDel (i - (k + 1)) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) ((i - (k + 1)) + 3))) *
              (S (k + 1) * Combinatorics.boundedFactorGridWindow b (i + 1) (k + 2)) := by
              refine mul_le_mul ?_ hsFjet
                (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + (k + 1)) x _) ?_
              · refine le_trans hPsi ?_
                exact mul_le_mul_of_nonneg_left hDeltaJets (operatorFieldApplicationGdiag_nonneg (E := E) i)
              · exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
                  (mul_nonneg (hCDel_nn _)
                    (Combinatorics.boundedFactorGridWindow_nonneg b hb _ _))
          _ = (operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1)) *
              (Combinatorics.boundedFactorGridWindow b (i + 1) ((i - (k + 1)) + 3) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (k + 2)) := by ring
          _ ≤ (operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1)) *
              (Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2) * Wfin) := by
              refine mul_le_mul_of_nonneg_left hpair ?_
              exact mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
                (hCDel_nn _)) (hS_nn _)
          _ = (operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
              Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin := by
              ring
      calc ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
              ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (1 + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1 Delta i (k + 1))
                (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) sF)).toSection x)
          ≤ ((i : ℕ) : ℝ) * ∑ k ∈ Finset.range i,
              (operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
                Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg i)
        _ = ((i : ℝ) * ∑ k ∈ Finset.range i,
              operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
                Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin := by
            rw [← Finset.sum_mul]
            ring
    have hP3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        (P3t.toSection x) ≤
        (operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
          cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l))) * Wfin := by
      rw [hP3t_def]
      refine le_trans (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
        (I := I) (M := M) g₀ i 1 1 1 B0f Dg x) ?_
      have hDjet : ∀ l : ℕ, l ≤ i →
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l Dg).toSection x) ≤
          (2 * S 0 + 2 * cId + S l) * Wfin := by
        intro l hl
        match l with
        | 0 =>
          rw [iteratedCovGrad_zero]
          have hDx : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (Dg.toSection x) ≤
              2 * S 0 + 2 * cId := by
            rw [hDg_eq]
            rw [show ((sF - InsId).toSection x) = sF.toSection x - InsId.toSection x from by
              rw [SmoothCcTensor.toSection_sub]; rfl]
            refine le_trans (riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 1 1 x _ _) ?_
            have hsF0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
                (sF.toSection x) ≤ S 0 := by
              have h := hS g₁ T htie hδ_le hδ0 hbound 0 x
              rw [iteratedCovGrad_zero] at h
              rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
              exact h
            have hIdx := hcId x
            rw [hInsId_def] at *
            linarith
          calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (Dg.toSection x)
              ≤ 2 * S 0 + 2 * cId := hDx
            _ = (2 * S 0 + 2 * cId) * 1 := by ring
            _ ≤ (2 * S 0 + 2 * cId + S 0) * Wfin := by
                refine mul_le_mul ?_ hWfin_one (by norm_num) ?_
                · have := hS_nn 0; linarith
                · have := hS_nn 0; have := hcId_nn; linarith
        | (l' + 1) =>
          have hNdD : iteratedCovGrad (I := I) g₀ 1 1 (l' + 1) Dg =
              iteratedCovGrad (I := I) g₀ 1 1 (l' + 1) sF := by
            rw [hDg_eq, iteratedCovGrad_sub (I := I) g₀ 1 1 (l' + 1) sF InsId]
            rw [hInsId_def,
              iteratedCovGrad_slotInsert_fullRaised_id_succ_eq_zero (I := I) (M := M) g₀ l']
            rw [sub_zero]
          rw [hNdD]
          refine le_trans (hS g₁ T htie hδ_le hδ0 hbound (l' + 1) x) ?_
          have hgrid : Combinatorics.antidiagonalTupleGrid b (l' + 1) ≤ Wfin := by
            rw [Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b
              (show l' + 1 ≤ i + 1 from by omega)]
            rw [hWfin_def]
            exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)
          calc S (l' + 1) * Combinatorics.antidiagonalTupleGrid b (l' + 1)
              ≤ S (l' + 1) * Wfin := mul_le_mul_of_nonneg_left hgrid (hS_nn (l' + 1))
            _ ≤ (2 * S 0 + 2 * cId + S (l' + 1)) * Wfin := by
                refine mul_le_mul_of_nonneg_right ?_ hWfin_nn
                have := hS_nn 0
                linarith [hcId_nn]
      have hterm : ∀ a' ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + a') x
              ((iteratedCovGrad (I := I) g₀ 1 1 a' B0f).toSection x) *
            (∑ l ∈ Finset.range (i + 1 - a'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 1 1 l Dg).toSection x)) ≤
          (cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l))) * Wfin := by
        intro a' ha'
        rw [Finset.mem_range] at ha'
        have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + a') x
            ((iteratedCovGrad (I := I) g₀ 1 1 a' B0f).toSection x) ≤ cB a' := by
          have h := hcB a' x
          rw [hB0f_def]
          exact h
        have hDsum : (∑ l ∈ Finset.range (i + 1 - a'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 1 l Dg).toSection x)) ≤
            (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l)) * Wfin := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun l hl => ?_)
          rw [Finset.mem_range] at hl
          exact hDjet l (by omega)
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + a') x
              ((iteratedCovGrad (I := I) g₀ 1 1 a' B0f).toSection x) *
            (∑ l ∈ Finset.range (i + 1 - a'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 1 1 l Dg).toSection x))
            ≤ cB a' * ((∑ l ∈ Finset.range (i + 1 - a'),
                (2 * S 0 + 2 * cId + S l)) * Wfin) := by
              refine mul_le_mul hB hDsum ?_ (hcB_nn a')
              exact Finset.sum_nonneg (fun l _ =>
                riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x _)
          _ = (cB a' * (∑ l ∈ Finset.range (i + 1 - a'),
                (2 * S 0 + 2 * cId + S l))) * Wfin := by ring
      calc operatorFieldApplicationGdiag (E := E) i *
            ∑ a' ∈ Finset.range (i + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + a') x
                  ((iteratedCovGrad (I := I) g₀ 1 1 a' B0f).toSection x) *
                ∑ l ∈ Finset.range (i + 1 - a'),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                    ((iteratedCovGrad (I := I) g₀ 1 1 l Dg).toSection x)
          ≤ operatorFieldApplicationGdiag (E := E) i *
            ∑ a' ∈ Finset.range (i + 1),
              (cB a' * (∑ l ∈ Finset.range (i + 1 - a'),
                (2 * S 0 + 2 * cId + S l))) * Wfin :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
              (operatorFieldApplicationGdiag_nonneg (E := E) i)
        _ = (operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
              cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l))) *
            Wfin := by
            rw [← Finset.sum_mul]
            ring
    have hP23 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        (P2t.toSection x + P3t.toSection x) ≤
        2 * (((i : ℝ) * ∑ k ∈ Finset.range i,
            operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
              Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin) +
        2 * ((operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
            cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l))) * Wfin) := by
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + i) x _ _) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hP2 (by norm_num))
        (mul_le_mul_of_nonneg_left hP3 (by norm_num))
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x (P1t.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          (P2t.toSection x + P3t.toSection x)
        ≤ 2 * (2 * (cPhi * (KcA i)) * S 0 * Wfin) +
          2 * (2 * (((i : ℝ) * ∑ k ∈ Finset.range i,
              operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
                Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) * Wfin) +
            2 * ((operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
              cB a' * (∑ l ∈ Finset.range (i + 1 - a'),
                (2 * S 0 + 2 * cId + S l))) * Wfin)) :=
          add_le_add (mul_le_mul_of_nonneg_left hP1 (by norm_num))
            (mul_le_mul_of_nonneg_left hP23 (by norm_num))
      _ = (4 * (cPhi * (KcA i) * S 0) +
          4 * ((i : ℝ) * ∑ k ∈ Finset.range i,
            operatorFieldApplicationGdiag (E := E) i * CDel (i - (k + 1)) * S (k + 1) *
              Combinatorics.windowPairCellCount ((i - (k + 1)) + 3) (k + 2)) +
          4 * (operatorFieldApplicationGdiag (E := E) i * ∑ a' ∈ Finset.range (i + 1),
            cB a' * (∑ l ∈ Finset.range (i + 1 - a'), (2 * S 0 + 2 * cId + S l)))) *
          Wfin := by ring

end TopOrderSeparatedRungSlotInsert

section TopOrderSeparatedRungLoweringSplit



theorem riemannianFiberNormSq_iteratedCovGrad_riemannG1LoweringDifference_topOrderSeparated_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ),
        ∃ Hd : SmoothCcTensor g₀ 0 (4 + i),
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (Hd.toSection x) ≤
              Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
                ((iteratedCovGrad (I := I) g₀ 0 4 i
                    (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                      riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) -
                  Hd).toSection x) ≤
              Kc i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3)) := by
  classical
  obtain ⟨KtA, hKtA_nn, KcA, hKcA_nn, hA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_topOrderSeparated_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cfix, hcfix_nn, hcfix⟩ := exists_backgroundJet_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 4
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨n ^ 5 * KtA, mul_nonneg (pow_nonneg hn_nn 5) hKtA_nn, ?_⟩
  refine ⟨fun i => 2 * (n ^ 5 * (2 * KcA i + 2 * cfix i)) +
      2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
        ∑ k ∈ Finset.range i, 2 * n ^ 3 * (CA k + cfix k)),
    fun i => by
      have h1 : (0 : ℝ) ≤ n ^ 5 * (2 * KcA i + 2 * cfix i) :=
        mul_nonneg (pow_nonneg hn_nn 5) (by have := hKcA_nn i; have := hcfix_nn i; linarith)
      have h2 : (0 : ℝ) ≤ (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i, 2 * n ^ 3 * (CA k + cfix k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (operatorFieldApplicationGdiag_nonneg (E := E) i))
          (Finset.sum_nonneg fun k _ => mul_nonneg
            (mul_nonneg (by norm_num) (pow_nonneg hn_nn 3))
            (by have := hCA_nn k; have := hcfix_nn k; linarith))
      linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i
  obtain ⟨HdA, hHdA_head, hHdA_res⟩ := hA g₁ T htie hδ_le hδ0 hbound i
  set Dress : SmoothCcTensor g₀ 4 4 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 3
      (perturbationSharpEndoField (I := I) (M := M) g₀ T) with hDress_def
  set RLCmix : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁
    with hRLCmix_def
  set RLCfix : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀
    with hRLCfix_def
  set RLD : SmoothCcTensor g₀ 0 4 :=
    riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ with hRLD_def
  have hmix_split : RLCmix = RLD + RLCfix := by
    rw [hRLD_def, riemannLoweredBackgroundDifference, ← hRLCmix_def, ← hRLCfix_def]
    abel
  set WS : SmoothCcTensor g₀ 0 4 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1) RLCmix with hWS_def
  set Ybig : SmoothCcTensor g₀ 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4 Dress WS with hYbig_def
  have hrepr : riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
      riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁ =
      domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1) Ybig := by
    rw [hYbig_def, hWS_def, hRLCmix_def, hDress_def]
    exact riemannG1LoweringDifference_slotInsert_repr (I := I) (M := M) g₀ g₁ T htie
  obtain ⟨σo, hσo⟩ := exists_iteratedCovGrad_domDomCongrSection_eq (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 4) 1) Ybig i
  obtain ⟨σw, hσw⟩ := exists_iteratedCovGrad_domDomCongrSection_eq (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 4) 1) RLCmix i
  set Hd0 : SmoothCcTensor g₀ 0 (4 + i) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
      (domDomCongrSection (I := I) g₀ σw HdA) with hHd0_def
  have hDress0 : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 y (Dress.toSection y) ≤ n ^ 5 := by
    intro y
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsert3_perturbationSharp_le (I := I) (M := M)
      g₀ T 0 y
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h1
    have h2 := riemannianFiberNormSq_ccTensor02Symm_zero_le_of_ball (I := I) (M := M) g₀ T hδ0 hbound y
    have hδ1 : δ ^ 2 ≤ 1 := by
      have hδle1 : δ ≤ 1 := le_of_lt (lt_of_le_of_lt hδ_le hδ₀)
      exact pow_le_one₀ hδ0 hδle1
    have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection y) ≤ n ^ 2 := by
      refine le_trans h2 ?_
      calc n ^ 2 * δ ^ 2 ≤ n ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hδ1 (pow_nonneg hn_nn 2)
        _ = n ^ 2 := by ring
    rw [hDress_def]
    refine le_trans h1 ?_
    calc n ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 y
          ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection y)
        ≤ n ^ 3 * n ^ 2 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hn_nn 3)
      _ = n ^ 5 := by ring
  refine ⟨domDomCongrSection (I := I) g₀ σo Hd0, ?_, ?_⟩
  · intro x
    rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σo Hd0 x]
    rw [hHd0_def]
    refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 0 4 4
      Dress i (domDomCongrSection (I := I) g₀ σw HdA) x) ?_
    rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σw HdA x]
    have hb_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (Dress.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (HdA.toSection x)
        ≤ n ^ 5 * (KtA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) := by
          refine mul_le_mul (hDress0 x) (hHdA_head x) ?_ (pow_nonneg hn_nn 5)
          exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + i) x _
      _ = n ^ 5 * KtA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) := by ring
  · intro x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
    have hb : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hWfin_def
    have hWfin_nn : 0 ≤ Wfin :=
      Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
    have hWfin_one : 1 ≤ Wfin :=
      Combinatorics.one_le_boundedFactorGridWindow b hb (by omega)
    have hdiff : iteratedCovGrad (I := I) g₀ 0 4 i
          (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
            riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) -
          domDomCongrSection (I := I) g₀ σo Hd0 =
        domDomCongrSection (I := I) g₀ σo
          (iteratedCovGrad (I := I) g₀ 0 4 i Ybig - Hd0) := by
      rw [hrepr, hσo]
      rw [domDomCongrSection_sub (I := I) (M := M) g₀ σo]
    rw [hdiff]
    rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σo _ x]
    have hWSsplit : iteratedCovGrad (I := I) g₀ 0 4 i WS -
        domDomCongrSection (I := I) g₀ σw HdA =
        domDomCongrSection (I := I) g₀ σw
          ((iteratedCovGrad (I := I) g₀ 0 4 i RLD - HdA) +
            iteratedCovGrad (I := I) g₀ 0 4 i RLCfix) := by
      rw [hWS_def, hσw]
      rw [← domDomCongrSection_sub (I := I) (M := M) g₀ σw]
      rw [show iteratedCovGrad (I := I) g₀ 0 4 i RLCmix =
          iteratedCovGrad (I := I) g₀ 0 4 i RLD +
            iteratedCovGrad (I := I) g₀ 0 4 i RLCfix from by
        rw [← iteratedCovGrad_add (I := I) g₀ 0 4 i RLD RLCfix, ← hmix_split]]
      rw [add_sub_right_comm]
    have hfirst : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
          (iteratedCovGrad (I := I) g₀ 0 4 i WS -
            domDomCongrSection (I := I) g₀ σw HdA)).toSection x) ≤
        n ^ 5 * ((2 * KcA i + 2 * cfix i) * Wfin) := by
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 0 4 4
        Dress i _ x) ?_
      have hinner : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 4 i WS -
            domDomCongrSection (I := I) g₀ σw HdA).toSection x) ≤
          (2 * KcA i + 2 * cfix i) * Wfin := by
        rw [hWSsplit]
        rw [riemannianFiberNormSq_domDomCongrSection_eq (I := I) (M := M) g₀ σw _ x]
        rw [show (((iteratedCovGrad (I := I) g₀ 0 4 i RLD - HdA) +
              iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) =
            (iteratedCovGrad (I := I) g₀ 0 4 i RLD - HdA).toSection x +
              (iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x from by
          rw [SmoothCcTensor.toSection_add]; rfl]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + i)
          x _ _) ?_
        have h1 := hHdA_res x
        have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) ≤
            cfix i * Wfin := by
          have h2a : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) ≤ cfix i := by
            rw [hRLCfix_def]
            exact hcfix i x
          calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
                ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x)
              ≤ cfix i := h2a
            _ = cfix i * 1 := by ring
            _ ≤ cfix i * Wfin := mul_le_mul_of_nonneg_left hWfin_one (hcfix_nn i)
        calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i RLD - HdA).toSection x) +
            2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x)
            ≤ 2 * (KcA i * Wfin) + 2 * (cfix i * Wfin) := by
              refine add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ = (2 * KcA i + 2 * cfix i) * Wfin := by ring
      refine mul_le_mul (hDress0 x) hinner
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + i) x _)
        (pow_nonneg hn_nn 5)
    have hcorr : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + k) (4 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i k)
            (iteratedCovGrad (I := I) g₀ 0 4 k WS)).toSection x) ≤
        (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i, (2 * n ^ 3 * (CA k + cfix k)) * Wfin := by
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ 0 4 4 Dress WS i x) ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hDjet : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + (i - k)) x
          ((iteratedCovGrad (I := I) g₀ 4 4 (i - k) Dress).toSection x) ≤
          n ^ 3 * b (i - k) := by
        rw [hDress_def]
        refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsert3_perturbationSharp_le
          (I := I) (M := M) g₀ T (i - k) x) ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_nn 3)
        exact riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_pointwise (I := I) (M := M) g₀ T (i - k) x
      have hWjet : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
          ((iteratedCovGrad (I := I) g₀ 0 4 k WS).toSection x) ≤
          2 * (CA k * (∑ k' ∈ Finset.range (k + 3),
            Combinatorics.antidiagonalTupleGrid b k')) + 2 * cfix k := by
        rw [hWS_def]
        rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M)
          g₀ (Equiv.swap (0 : Fin 4) 1) RLCmix k x]
        rw [show iteratedCovGrad (I := I) g₀ 0 4 k RLCmix =
            iteratedCovGrad (I := I) g₀ 0 4 k RLD +
              iteratedCovGrad (I := I) g₀ 0 4 k RLCfix from by
          rw [← iteratedCovGrad_add (I := I) g₀ 0 4 k RLD RLCfix, ← hmix_split]]
        rw [show ((iteratedCovGrad (I := I) g₀ 0 4 k RLD +
              iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x) =
            (iteratedCovGrad (I := I) g₀ 0 4 k RLD).toSection x +
              (iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x from by
          rw [SmoothCcTensor.toSection_add]; rfl]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + k)
          x _ _) ?_
        have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
            ((iteratedCovGrad (I := I) g₀ 0 4 k RLD).toSection x) ≤
            CA k * (∑ k' ∈ Finset.range (k + 3),
              Combinatorics.antidiagonalTupleGrid b k') := by
          have h := hCA g₁ T htie hδ_le hδ0 hbound k x
          rw [hRLD_def]
          exact h
        have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
            ((iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x) ≤ cfix k := by
          rw [hRLCfix_def]; exact hcfix k x
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have hbW : b (i - k) * (∑ k' ∈ Finset.range (k + 3),
          Combinatorics.antidiagonalTupleGrid b k') ≤ Wfin := by
        refine le_trans (mul_le_mul_of_nonneg_left
          (sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (show k + 3 ≤ (i + 1) + 1 from by omega)
            (le_refl (k + 3))) (hb (i - k))) ?_
        refine le_trans (Combinatorics.single_factor_mul_boundedFactorGridWindow_le b hb
          (show 1 ≤ i - k from by omega) (show i - k ≤ i + 1 from by omega)) ?_
        rw [hWfin_def]
        refine Combinatorics.boundedFactorGridWindow_mono b hb (le_refl _) ?_
        omega
      have hbAlone : b (i - k) ≤ Wfin := by
        have h1 := Combinatorics.single_factor_mul_boundedFactorGrid_le b hb 0 (i - k)
          (show 1 ≤ i - k from by omega) (show i - k ≤ i + 1 from by omega)
        rw [Combinatorics.boundedFactorGrid_zero, mul_one] at h1
        refine le_trans h1 ?_
        rw [show 0 + (i - k) = i - k from by omega, hWfin_def]
        exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + (i - k)) x
            ((iteratedCovGrad (I := I) g₀ 4 4 (i - k) Dress).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
            ((iteratedCovGrad (I := I) g₀ 0 4 k WS).toSection x)
          ≤ (n ^ 3 * b (i - k)) *
            (2 * (CA k * (∑ k' ∈ Finset.range (k + 3),
              Combinatorics.antidiagonalTupleGrid b k')) + 2 * cfix k) := by
            refine mul_le_mul hDjet hWjet ?_ ?_
            · exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + k) x _
            · exact mul_nonneg (pow_nonneg hn_nn 3) (hb (i - k))
        _ = 2 * n ^ 3 * CA k *
              (b (i - k) * (∑ k' ∈ Finset.range (k + 3),
                Combinatorics.antidiagonalTupleGrid b k')) +
            2 * n ^ 3 * cfix k * b (i - k) := by ring
        _ ≤ 2 * n ^ 3 * CA k * Wfin + 2 * n ^ 3 * cfix k * Wfin := by
            refine add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_left hbW ?_
              exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hn_nn 3)) (hCA_nn k)
            · refine mul_le_mul_of_nonneg_left hbAlone ?_
              exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hn_nn 3))
                (hcfix_nn k)
        _ = (2 * n ^ 3 * (CA k + cfix k)) * Wfin := by ring
    have hsplitY : iteratedCovGrad (I := I) g₀ 0 4 i Ybig - Hd0 =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
            (iteratedCovGrad (I := I) g₀ 0 4 i WS -
              domDomCongrSection (I := I) g₀ σw HdA) +
          ∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + k) (4 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i k)
              (iteratedCovGrad (I := I) g₀ 0 4 k WS) := by
      rw [hYbig_def]
      rw [iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ 0 4 4
        Dress WS i]
      rw [hHd0_def]
      rw [operatorFieldComposition_sub_right_cc (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
        (iteratedCovGrad (I := I) g₀ 0 4 i WS)
        (domDomCongrSection (I := I) g₀ σw HdA)]
      exact add_sub_right_comm _ _ _
    rw [hsplitY]
    rw [show ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
          (iteratedCovGrad (I := I) g₀ 0 4 i WS -
            domDomCongrSection (I := I) g₀ σw HdA) +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + k) (4 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i k)
            (iteratedCovGrad (I := I) g₀ 0 4 k WS)).toSection x) =
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
          (iteratedCovGrad (I := I) g₀ 0 4 i WS -
            domDomCongrSection (I := I) g₀ σw HdA)).toSection x +
        (∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + k) (4 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i k)
            (iteratedCovGrad (I := I) g₀ 0 4 k WS)).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + i) x _ _) ?_
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + i) (4 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i i)
            (iteratedCovGrad (I := I) g₀ 0 4 i WS -
              domDomCongrSection (I := I) g₀ σw HdA)).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g₀ 0 (4 + k) (4 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 4 4 Dress i k)
              (iteratedCovGrad (I := I) g₀ 0 4 k WS)).toSection x)
        ≤ 2 * (n ^ 5 * ((2 * KcA i + 2 * cfix i) * Wfin)) +
          2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ∑ k ∈ Finset.range i, (2 * n ^ 3 * (CA k + cfix k)) * Wfin) :=
        add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num))
          (mul_le_mul_of_nonneg_left hcorr (by norm_num))
      _ = (2 * (n ^ 5 * (2 * KcA i + 2 * cfix i)) +
          2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ∑ k ∈ Finset.range i, 2 * n ^ 3 * (CA k + cfix k))) * Wfin := by
          rw [← Finset.sum_mul]
          ring

end TopOrderSeparatedRungLoweringSplit

section TopOrderSeparatedRungCurvCoeff



namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma slotInsertEndoCc_succ_eq_reindex_slotExtend
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    slotInsertEndoCc (I := I) (M := M) g₀ (s + 1) Λ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
        (rsDomDomCongrSection (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
          (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
          (slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ s Λ)))
        (Equiv.swap (0 : Fin (s + 1 + 1)) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 1 + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (slotInsertEndoCc (I := I) (M := M) g₀ (s + 1) Λ).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 1 + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
          (rsDomDomCongrSection (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
            (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
            (slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ s Λ)))
          (Equiv.swap (0 : Fin (s + 1 + 1)) 1)).toSection x) D) m
  rw [slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval]
  rw [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply, rsDomDomCongrSection_toSection,
    toModel_rsDomDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply, slotExtend_toSection]
  rw [show (fun k : Fin (s + 1 + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
      Fin.cons (m 1) (fun j : Fin (s + 1) =>
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ j))) from by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero, Equiv.swap_apply_left]
    · simp only [Fin.cons_succ]]
  rw [slotExtendFib_apply_eval]
  rw [slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval,
    TensorMultilinear.tensor0S_curry_toModel_apply,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  have hswap_succ0 : (Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (0 : Fin (s + 1))) = 0 := by
    rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
  rw [hswap_succ0]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k₁ => ?_) k
  · rw [Equiv.swap_apply_left,
      show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl, Fin.cons_succ,
      Function.update_self, Function.update_self]
  · refine Fin.cases ?_ (fun k₂ => ?_) k₁
    · have h10 : (1 : Fin (s + 1 + 1)) ≠ 0 := by
        rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact Fin.succ_ne_zero _
      rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl,
        Function.update_of_ne h10, Equiv.swap_apply_right, Fin.cons_zero]
    · have hne0 : (Fin.succ (Fin.succ k₂) : Fin (s + 1 + 1)) ≠ 0 := Fin.succ_ne_zero _
      have hne1 : (Fin.succ (Fin.succ k₂) : Fin (s + 1 + 1)) ≠ 1 := by
        rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      rw [Function.update_of_ne hne0, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.cons_succ,
        Function.update_of_ne (Fin.succ_ne_zero k₂)]
      change m (Fin.succ (Fin.succ k₂)) =
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k₂)))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_reindexCoefficientInputSlots_eq (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ' : Equiv.Perm (Fin r)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ r s R σ').toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ r s x (R.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ r s R σ' 0 x
  rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
  exact h

omit [SigmaCompactSpace M] in
lemma exists_slotExtend_head_transport (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : SmoothCcTensor g₀ r s) (i : ℕ) (HV : SmoothCcTensor g₀ r (s + i)) :
    ∃ HW : SmoothCcTensor g₀ (r + 1) ((s + 1) + i),
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) x
            (HW.toSection x) ≤
          (Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x (HV.toSection x)) ∧
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ (r + 1) (s + 1) i
                (slotExtend (I := I) (M := M) g₀ r s V) - HW).toSection x) ≤
          (Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x
              ((iteratedCovGrad (I := I) g₀ r s i V - HV).toSection x)) := by
  obtain ⟨σa, hσa⟩ := exists_iteratedCovGrad_slotExtend_rsDomDomCongr (I := I) (M := M)
    g₀ r s V i
  refine ⟨rsDomDomCongrSection (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) σa
    (castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
      (slotExtend (I := I) (M := M) g₀ r (s + i) HV)), ?_, ?_⟩
  · intro x
    rw [riemannianFiberNormSq_rsDomDomCongrSection_eq (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) σa _ x]
    rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i) _ x]
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g₀ r (s + i) HV x]
  · intro x
    have hpt : ((iteratedCovGrad (I := I) g₀ (r + 1) (s + 1) i
          (slotExtend (I := I) (M := M) g₀ r s V) -
        rsDomDomCongrSection (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) σa
          (castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g₀ r (s + i) HV))).toSection x) =
        rsDomDomCongr (I := I) (M := M) σa
          ((castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g₀ r (s + i)
              (iteratedCovGrad (I := I) g₀ r s i V - HV))).toSection x) := by
      rw [show ((iteratedCovGrad (I := I) g₀ (r + 1) (s + 1) i
            (slotExtend (I := I) (M := M) g₀ r s V) -
          rsDomDomCongrSection (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) σa
            (castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g₀ r (s + i) HV))).toSection x) =
          (iteratedCovGrad (I := I) g₀ (r + 1) (s + 1) i
            (slotExtend (I := I) (M := M) g₀ r s V)).toSection x -
          (rsDomDomCongrSection (I := I) (M := M) g₀ (r + 1) ((s + 1) + i) σa
            (castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g₀ r (s + i) HV))).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [hσa x, rsDomDomCongrSection_toSection]
      rw [← tensorRS_domDomCongr_sub (I := I) (M := M) σa]
      rw [show ((castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g₀ r (s + i)
              (iteratedCovGrad (I := I) g₀ r s i V))).toSection x -
          (castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g₀ r (s + i) HV)).toSection x) =
          ((castCcTensorRank g₀ (r + 1) (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g₀ r (s + i)
                (iteratedCovGrad (I := I) g₀ r s i V) -
              slotExtend (I := I) (M := M) g₀ r (s + i) HV)).toSection x) from by
        rw [castCcTensorRank_sub, SmoothCcTensor.toSection_sub]; rfl]
      rw [← slotExtend_sub (I := I) (M := M) g₀ r (s + i)]
    rw [hpt]
    rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ (r + 1)
      ((s + 1) + i) x σa _]
    rw [riemannianFiberNormSq_castCcTensorRank_eq (I := I) (M := M) g₀ (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i) _ x]
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g₀ r (s + i) _ x]

omit [SigmaCompactSpace M] in
lemma exists_rsDomDomCongrSection_head_transport (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (σ : Equiv.Perm (Fin s)) (V : SmoothCcTensor g₀ r s) (i : ℕ)
    (HV : SmoothCcTensor g₀ r (s + i)) :
    ∃ HW : SmoothCcTensor g₀ r (s + i),
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x (HW.toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x (HV.toSection x)) ∧
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x
            ((iteratedCovGrad (I := I) g₀ r s i
                (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ V) - HW).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x
            ((iteratedCovGrad (I := I) g₀ r s i V - HV).toSection x)) := by
  obtain ⟨σ', hσ'⟩ := exists_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M)
    g₀ r s σ V i
  refine ⟨rsDomDomCongrSection (I := I) (M := M) g₀ r (s + i) σ' HV, ?_, ?_⟩
  · intro x
    rw [riemannianFiberNormSq_rsDomDomCongrSection_eq (I := I) (M := M) g₀ r (s + i) σ' HV x]
  · intro x
    have hpt : ((iteratedCovGrad (I := I) g₀ r s i
          (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ V) -
        rsDomDomCongrSection (I := I) (M := M) g₀ r (s + i) σ' HV).toSection x) =
        rsDomDomCongr (I := I) (M := M) σ'
          ((iteratedCovGrad (I := I) g₀ r s i V - HV).toSection x) := by
      rw [show ((iteratedCovGrad (I := I) g₀ r s i
            (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ V) -
          rsDomDomCongrSection (I := I) (M := M) g₀ r (s + i) σ' HV).toSection x) =
          (iteratedCovGrad (I := I) g₀ r s i
            (rsDomDomCongrSection (I := I) (M := M) g₀ r s σ V)).toSection x -
          (rsDomDomCongrSection (I := I) (M := M) g₀ r (s + i) σ' HV).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [hσ' x, rsDomDomCongrSection_toSection]
      rw [← tensorRS_domDomCongr_sub (I := I) (M := M) σ']
      rw [show ((iteratedCovGrad (I := I) g₀ r s i V).toSection x - HV.toSection x) =
          ((iteratedCovGrad (I := I) g₀ r s i V - HV).toSection x) from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
    rw [hpt]
    rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g₀ r (s + i) x σ' _]

end CurvatureCoefficientDifferenceJetTower

theorem exists_ricciOrderZeroCurvCoeff_sub_top_order_split
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ),
        ∃ Hd : SmoothCcTensor g₀ 2 (2 + i),
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Hd.toSection x) ≤
              Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
                ((iteratedCovGrad (I := I) g₀ 2 2 i
                    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
                      ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) -
                  Hd).toSection x) ≤
              Kc i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3)) := by
  classical
  obtain ⟨KtB, hKtB_nn, KcB, hKcB_nn, hB⟩ :=
    exists_ricEndoBackgroundDifferenceField_top_order_split
      (I := I) (M := M) g₀ hδ₀
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨4 * (n * KtB), by positivity, ?_⟩
  refine ⟨fun i => 4 * (n * KcB i),
    fun i => by have := hKcB_nn i; positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i
  obtain ⟨HdB, hB_head, hB_res⟩ := hB g₁ T htie hδ_le hδ0 hbound i
  set Lam := ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ with hLam_def
  set X : SmoothCcTensor g₀ 1 1 := slotInsertEndoCc (I := I) (M := M) g₀ 0 Lam with hX_def
  set V : SmoothCcTensor g₀ 2 2 := slotInsertEndoCc (I := I) (M := M) g₀ 1 Lam with hV_def
  have hVrepr : V =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotExtend (I := I) (M := M) g₀ 1 1 X))
        (Equiv.swap (0 : Fin 2) 1) := by
    rw [hV_def, hX_def]
    exact slotInsertEndoCc_succ_eq_reindex_slotExtend (I := I) (M := M) g₀ 0 Lam
  obtain ⟨HdX1, hX1_head, hX1_res⟩ := exists_slotExtend_head_transport (I := I) (M := M)
    g₀ 1 1 X i HdB
  obtain ⟨HdX2, hX2_head, hX2_res⟩ := exists_rsDomDomCongrSection_head_transport (I := I) (M := M)
    g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) (slotExtend (I := I) (M := M) g₀ 1 1 X) i HdX1
  set HdV : SmoothCcTensor g₀ 2 (2 + i) :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 (2 + i) HdX2 (Equiv.swap (0 : Fin 2) 1)
    with hHdV_def
  have hHdV_head : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (HdV.toSection x) ≤
        n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x (HdB.toSection x) := by
    intro x
    rw [hHdV_def, riemannianFiberNormSq_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 (2 + i) HdX2 _ x]
    exact le_trans (hX2_head x) (hX1_head x)
  have hHdV_res : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i V - HdV).toSection x) ≤
        n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 1 i X - HdB).toSection x) := by
    intro x
    have hVd : iteratedCovGrad (I := I) g₀ 2 2 i V - HdV =
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 (2 + i)
          (iteratedCovGrad (I := I) g₀ 2 2 i
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (slotExtend (I := I) (M := M) g₀ 1 1 X)) - HdX2)
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [hVrepr, hHdV_def]
      rw [iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2 _ _ i]
      rw [reindexCoefficientInputSlots_sub (I := I) (M := M) (r := 2) (s := 2 + i) g₀]
    rw [hVd]
    rw [riemannianFiberNormSq_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 (2 + i) _ _ x]
    exact le_trans (hX2_res x) (hX1_res x)
  obtain ⟨HdV2i, h2i_head, h2i_res⟩ := exists_rsDomDomCongrSection_head_transport (I := I) (M := M)
    g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) V i HdV
  set HdV2 : SmoothCcTensor g₀ 2 (2 + i) :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 (2 + i) HdV2i (Equiv.swap (0 : Fin 2) 1)
    with hHdV2_def
  set V2 : SmoothCcTensor g₀ 2 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) V)
      (Equiv.swap (0 : Fin 2) 1) with hV2_def
  have hHdV2_head : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (HdV2.toSection x) ≤
        n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x (HdB.toSection x) := by
    intro x
    rw [hHdV2_def, riemannianFiberNormSq_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 (2 + i) HdV2i _ x]
    exact le_trans (h2i_head x) (hHdV_head x)
  have hHdV2_res : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2).toSection x) ≤
        n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 1 i X - HdB).toSection x) := by
    intro x
    have hV2d : iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2 =
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 (2 + i)
          (iteratedCovGrad (I := I) g₀ 2 2 i
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) V) -
            HdV2i)
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [hV2_def, hHdV2_def]
      rw [iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2 _ _ i]
      rw [reindexCoefficientInputSlots_sub (I := I) (M := M) (r := 2) (s := 2 + i) g₀]
    rw [hV2d]
    rw [riemannianFiberNormSq_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 2 (2 + i) _ _ x]
    exact le_trans (h2i_res x) (hHdV_res x)
  refine ⟨HdV + HdV2, ?_, ?_⟩
  · intro x
    rw [show ((HdV + HdV2).toSection x) = HdV.toSection x + HdV2.toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
    have h1 := le_trans (hHdV_head x) (mul_le_mul_of_nonneg_left (hB_head x) hn_nn)
    have h2 := le_trans (hHdV2_head x) (mul_le_mul_of_nonneg_left (hB_head x) hn_nn)
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (HdV.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (HdV2.toSection x)
        ≤ 2 * (n * (KtB * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) +
          2 * (n * (KtB * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = 4 * (n * KtB) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) := by ring
  · intro x
    have hdecomp := ricciOrderZeroCurvCoeff_backgroundDifference_decomp (I := I) (M := M)
      g₀ g₁
    have hsplit : iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) -
          (HdV + HdV2) =
        (iteratedCovGrad (I := I) g₀ 2 2 i V - HdV) +
          (iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2) := by
      rw [show (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) = V + V2 from by
        rw [hV_def, hV2_def, hLam_def]
        exact hdecomp]
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i V V2]
      abel
    rw [hsplit]
    rw [show (((iteratedCovGrad (I := I) g₀ 2 2 i V - HdV) +
          (iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2)).toSection x) =
        (iteratedCovGrad (I := I) g₀ 2 2 i V - HdV).toSection x +
          (iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
    have h1 := le_trans (hHdV_res x) (mul_le_mul_of_nonneg_left (hB_res x) hn_nn)
    have h2 := le_trans (hHdV2_res x) (mul_le_mul_of_nonneg_left (hB_res x) hn_nn)
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i V - HdV).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i V2 - HdV2).toSection x)
        ≤ 2 * (n * (KcB i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))) +
          2 * (n * (KcB i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = 4 * (n * KcB i) * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
          ring

end TopOrderSeparatedRungCurvCoeff

section TopOrderSeparatedRungRiemannCoeff



private lemma ts_two_mul_add_mul_factor (a b x : ℝ) :
    2 * (a * x) + 2 * (b * x) = (2 * a + 2 * b) * x := by
  ring

private lemma ts_head_bound_factor (d p n k x : ℝ) :
    (2 : ℝ) ^ 2 * (2 * (d * ((n * n) * (k * x))) + 2 * (p * ((n * n) * (k * x)))) =
      8 * (n * n) * (d + p) * k * x := by
  ring

private lemma ts_twice_pair_plus_factor (a b c x : ℝ) :
    2 * ((2 * a + 2 * b) * x) + 2 * (c * x) = (4 * a + 4 * b + 2 * c) * x := by
  ring

private lemma ts_grid_sum_factor (a b c x : ℝ) :
    2 * (a * x) + 2 * (2 * (b * x) + 2 * c) = (2 * a + 4 * b) * x + 4 * c := by
  ring

private lemma ts_product_sum_expand (a n b c x y : ℝ) :
    (a * x) * (n * (b * y + c)) = a * n * b * (x * y) + a * n * c * x := by
  ring

private lemma ts_product_sum_factor (a n b c p x : ℝ) :
    a * n * b * (p * x) + a * n * c * x = (a * n * (b * p + c)) * x := by
  ring

private lemma ts_residual_bound_factor (a b c d x : ℝ) :
    (2 : ℝ) ^ 2 * (2 * (2 * (a * x) + 2 * (b * x)) + 2 * (2 * (c * (d * x)))) =
      (4 * (2 * (2 * a + 2 * b) + 2 * (2 * c * d))) * x := by
  ring

private lemma ts_residual_sum_factor {α : Type*} (s : Finset α) (f : α → ℝ)
    (a b x : ℝ) :
    2 * (a * x) + 2 * (b * (∑ k ∈ s, f k * x)) =
      2 * (a * x) + 2 * ((b * (∑ k ∈ s, f k)) * x) := by
  rw [← Finset.sum_mul]
  ring

private lemma ts_nested_mul_assoc (c n d w : ℝ) :
    2 * (c * (n * (d * w))) = 2 * ((c * n) * (d * w)) := by
  ring

omit [SigmaCompactSpace M] in
private lemma ts_riemann_coeff_sub_head_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ)
    (Dpt phiDt : SmoothCcTensor g₀ 6 2) (WBig WVd : SmoothCcTensor g₀ 2 6)
    (HdT1 HdT2 : SmoothCcTensor g₀ 2 (2 + i))
    (hRiemD : ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig +
        (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd) :
    iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) -
        (2 : ℝ) • (HdT1 + HdT2) =
      (2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig) - HdT1) +
        (iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd) - HdT2)) := by
  rw [hRiemD]
  rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _]
  rw [iteratedCovGrad_smul_pt (I := I) (M := M) g₀ 2 2 i 2 _]
  rw [iteratedCovGrad_smul_pt (I := I) (M := M) g₀ 2 2 i 2 _]
  simp only [smul_add, smul_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ts_combine_riemannianFiberNormSq_residual
    (g₀ : SmoothRiemannianMetric I M) (i : ℕ) (x : M)
    (R Z₁ Z₂ H₁ H₂ : SmoothCcTensor g₀ 2 (2 + i)) (a b c d w : ℝ)
    (hR : R - (2 : ℝ) • (H₁ + H₂) = (2 : ℝ) • ((Z₁ - H₁) + (Z₂ - H₂)))
    (h₁ : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((Z₁ - H₁).toSection x) ≤ 2 * (a * w) + 2 * (b * w))
    (h₂ : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((Z₂ - H₂).toSection x) ≤ 2 * (c * (d * w))) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((R - (2 : ℝ) • (H₁ + H₂)).toSection x) ≤
      (4 * (2 * (2 * a + 2 * b) + 2 * (2 * c * d))) * w := by
  rw [hR]
  rw [show (((2 : ℝ) • ((Z₁ - H₁) + (Z₂ - H₂))).toSection x) =
      (2 : ℝ) • (((Z₁ - H₁) + (Z₂ - H₂)).toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [riemannianFiberNormSq_smul_pt (I := I) (M := M) g₀ 2 (2 + i) x 2 _]
  rw [show (((Z₁ - H₁) + (Z₂ - H₂)).toSection x) =
      (Z₁ - H₁).toSection x + (Z₂ - H₂).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  calc (2 : ℝ) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((Z₁ - H₁).toSection x + (Z₂ - H₂).toSection x)
      ≤ (2 : ℝ) ^ 2 *
          (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              ((Z₁ - H₁).toSection x) +
            2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              ((Z₂ - H₂).toSection x)) :=
        mul_le_mul_of_nonneg_left
          (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
          (by norm_num)
    _ ≤ (2 : ℝ) ^ 2 *
          (2 * (2 * (a * w) + 2 * (b * w)) + 2 * (2 * (c * (d * w)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = (4 * (2 * (2 * a + 2 * b) + 2 * (2 * c * d))) * w :=
      ts_residual_bound_factor a b c d w

theorem exists_ricciOrderZeroRiemannCoeff_sub_top_order_split
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ),
        ∃ Hd : SmoothCcTensor g₀ 2 (2 + i),
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Hd.toSection x) ≤
              Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
                ((iteratedCovGrad (I := I) g₀ 2 2 i
                    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) -
                  Hd).toSection x) ≤
              Kc i * Combinatorics.boundedFactorGridWindow
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3)) := by
  classical
  obtain ⟨KtA, hKtA_nn, KcA, hKcA_nn, hA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_topOrderSeparated_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨KtA', hKtA'_nn, KcA', hKcA'_nn, hA'⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannG1LoweringDifference_topOrderSeparated_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨C1, hC1_nn, hC1⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannG1LoweringDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CD, hCD_nn, hCD⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_pairTraceOp_diff_grid
    (I := I) (M := M) g₀ hδ₀
  obtain ⟨cfix, hcfix_nn, hcfix⟩ := exists_backgroundJet_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 4
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)
  obtain ⟨cP, hcP_nn, hcP⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 6 2 (CurvatureCoefficientDifferenceJetTower.pairTraceOp (I := I) (M := M) g₀ g₀)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨8 * (n * n) * (CD 0 + cP) * (2 * KtA' + 2 * KtA),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hn_nn hn_nn))
      (add_nonneg (hCD_nn 0) hcP_nn))
        (add_nonneg (mul_nonneg (by norm_num) hKtA'_nn)
          (mul_nonneg (by norm_num) hKtA_nn)), ?_⟩
  refine ⟨fun i => 4 * (2 * (2 * (CD 0 * (n * n) *
        (4 * KcA' i + 4 * KcA i + 2 * cfix i)) +
      2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
        ∑ k ∈ Finset.range i, CD (i - k) * (n * n) *
          ((2 * C1 k + 4 * CA k) *
              Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k))) +
      2 * (2 * (cP * (n * n)) * (2 * KcA' i + 2 * KcA i))),
    fun i => by
      have hp1 : (0 : ℝ) ≤ CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i) :=
        mul_nonneg (mul_nonneg (hCD_nn 0) (mul_nonneg hn_nn hn_nn))
          (add_nonneg
            (add_nonneg (mul_nonneg (by norm_num) (hKcA'_nn i))
              (mul_nonneg (by norm_num) (hKcA_nn i)))
            (mul_nonneg (by norm_num) (hcfix_nn i)))
      have hp2 : (0 : ℝ) ≤ (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i, CD (i - k) * (n * n) *
            ((2 * C1 k + 4 * CA k) *
                Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (operatorFieldApplicationGdiag_nonneg (E := E) i))
          (Finset.sum_nonneg fun k _ => mul_nonneg
            (mul_nonneg (hCD_nn _) (mul_nonneg hn_nn hn_nn))
            (add_nonneg
              (mul_nonneg
                (add_nonneg (mul_nonneg (by norm_num) (hC1_nn k))
                  (mul_nonneg (by norm_num) (hCA_nn k)))
                (Combinatorics.windowPairCellCount_nonneg _ _))
              (mul_nonneg (by norm_num) (hcfix_nn k))))
      have hp3 : (0 : ℝ) ≤ 2 * (cP * (n * n)) * (2 * KcA' i + 2 * KcA i) :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hcP_nn (mul_nonneg hn_nn hn_nn)))
          (add_nonneg (mul_nonneg (by norm_num) (hKcA'_nn i))
            (mul_nonneg (by norm_num) (hKcA_nn i)))
      exact mul_nonneg (by norm_num)
        (add_nonneg
          (mul_nonneg (by norm_num)
            (add_nonneg (mul_nonneg (by norm_num) hp1) (mul_nonneg (by norm_num) hp2)))
          (mul_nonneg (by norm_num) hp3)), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i
  obtain ⟨HdA, hHdA_head, hHdA_res⟩ := hA g₁ T htie hδ_le hδ0 hbound i
  obtain ⟨HdA', hHdA'_head, hHdA'_res⟩ := hA' g₁ T htie hδ_le hδ0 hbound i
  set RLC11 : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁
    with hRLC11_def
  set RLC01 : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁
    with hRLC01_def
  set RLCfix : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀
    with hRLCfix_def
  set Vd : SmoothCcTensor g₀ 0 4 := RLC11 - RLCfix with hVd_def
  set phiDt : SmoothCcTensor g₀ 6 2 := CurvatureCoefficientDifferenceJetTower.pairTraceOp (I := I) (M := M) g₀ g₀ with hphiDt_def
  set Dpt : SmoothCcTensor g₀ 6 2 :=
    CurvatureCoefficientDifferenceJetTower.pairTraceOp (I := I) (M := M) g₀ g₁ - CurvatureCoefficientDifferenceJetTower.pairTraceOp (I := I) (M := M) g₀ g₀ with hDpt_def
  have hphiDt_par : covGrad (I := I) (M := M) g₀ 6 2 phiDt = 0 := by
    rw [hphiDt_def, pairTraceOp_self_eq (I := I) (M := M) g₀]
    exact phiDtPair_covGrad_zero (I := I) (M := M) g₀
  have hIter2 : ∀ Z : SmoothCcTensor g₀ 0 4,
      slotExtendIter (I := I) (M := M) g₀ 0 4 2 Z =
        slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4 Z) :=
    fun Z => rfl
  set WBig : SmoothCcTensor g₀ 2 6 :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 sigmaE0
      (slotExtend (I := I) (M := M) g₀ 1 5
        (slotExtend (I := I) (M := M) g₀ 0 4 RLC11)) with hWBig_def
  set WVd : SmoothCcTensor g₀ 2 6 :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 sigmaE0
      (slotExtend (I := I) (M := M) g₀ 1 5
        (slotExtend (I := I) (M := M) g₀ 0 4 Vd)) with hWVd_def
  have hWfix_sub : rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 sigmaE0
        (slotExtend (I := I) (M := M) g₀ 1 5
          (slotExtend (I := I) (M := M) g₀ 0 4 RLCfix)) =
      WBig - WVd := by
    rw [hWBig_def, hWVd_def, hVd_def]
    rw [slotExtend_sub (I := I) (M := M) g₀ 0 4 RLC11 RLCfix]
    rw [slotExtend_sub (I := I) (M := M) g₀ 1 5]
    rw [rsDomDomCongrSection_sub_cc (I := I) (M := M) g₀ 2 6 sigmaE0]
    abel
  have hRiemD : ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig +
        (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd := by
    have hL1 := riemannCoeff_eq_pairTrace_L11 (I := I) (M := M) g₀ g₁
    have hL0 := riemannCoeff_eq_pairTrace_L11 (I := I) (M := M) g₀ g₀
    rw [hIter2 (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁)] at hL1
    rw [hIter2 (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)] at hL0
    rw [hL1, hL0]
    rw [show (CurvatureCoefficientDifferenceJetTower.pairTraceOp (I := I) (M := M) g₀ g₁) = Dpt + phiDt from by
      rw [hDpt_def, hphiDt_def]; abel]
    rw [operatorFieldComposition_add_left_cc (I := I) (M := M) g₀ 2 6 2 Dpt phiDt]
    rw [← hWBig_def, ← hRLCfix_def, hWfix_sub]
    rw [← hphiDt_def]
    rw [operatorFieldComposition_sub_right (I := I) (M := M) g₀ 2 6 2 phiDt WBig WVd]
    rw [smul_add, smul_sub]
    abel
  obtain ⟨HW1c, h1c_head, h1c_res⟩ := exists_slotExtend_head_transport (I := I) (M := M)
    g₀ 0 4 RLC11 i (HdA' + HdA)
  obtain ⟨HW2c, h2c_head, h2c_res⟩ := exists_slotExtend_head_transport (I := I) (M := M)
    g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4 RLC11) i HW1c
  obtain ⟨HW11, h11_head, h11_res⟩ := exists_rsDomDomCongrSection_head_transport (I := I) (M := M)
    g₀ 2 6 sigmaE0
    (slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4 RLC11))
    i HW2c
  obtain ⟨HW1d, h1d_head, h1d_res⟩ := exists_slotExtend_head_transport (I := I) (M := M)
    g₀ 0 4 Vd i (HdA' + HdA)
  obtain ⟨HW2d, h2d_head, h2d_res⟩ := exists_slotExtend_head_transport (I := I) (M := M)
    g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4 Vd) i HW1d
  obtain ⟨HWd, hWd_head, hWd_res⟩ := exists_rsDomDomCongrSection_head_transport (I := I) (M := M)
    g₀ 2 6 sigmaE0
    (slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4 Vd))
    i HW2d
  set HdT1 : SmoothCcTensor g₀ 2 (2 + i) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i) HW11 with hHdT1_def
  set HdT2 : SmoothCcTensor g₀ 2 (2 + i) :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 phiDt i i) HWd with hHdT2_def
  have hHVc_head : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x ((HdA' + HdA).toSection x) ≤
        (2 * KtA' + 2 * KtA) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) := by
    intro x
    rw [show ((HdA' + HdA).toSection x) = HdA'.toSection x + HdA.toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + i) x _ _) ?_
    have h1 := hHdA'_head x
    have h2 := hHdA_head x
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (HdA'.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x (HdA.toSection x)
        ≤ 2 * (KtA' * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) +
          2 * (KtA * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = (2 * KtA' + 2 * KtA) * riemannianFiberNormSq (I := I) (M := M) g₀ 0
            (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) :=
          ts_two_mul_add_mul_factor KtA' KtA _
  refine ⟨(2 : ℝ) • (HdT1 + HdT2), ?_, ?_⟩
  · intro x
    rw [show (((2 : ℝ) • (HdT1 + HdT2)).toSection x) =
        (2 : ℝ) • ((HdT1 + HdT2).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rw [riemannianFiberNormSq_smul_pt (I := I) (M := M) g₀ 2 (2 + i) x 2 _]
    rw [show ((HdT1 + HdT2).toSection x) = HdT1.toSection x + HdT2.toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    have hb_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
      ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)
    have hHVchain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
        (HW11.toSection x) ≤
        (n * n) * ((2 * KtA' + 2 * KtA) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) := by
      refine le_trans (h11_head x) ?_
      refine le_trans (h2c_head x) ?_
      calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x (HW1c.toSection x)
          ≤ n * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((HdA' + HdA).toSection x)) :=
            mul_le_mul_of_nonneg_left (h1c_head x) hn_nn
        _ ≤ n * (n * ((2 * KtA' + 2 * KtA) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_nn
            exact mul_le_mul_of_nonneg_left (hHVc_head x) hn_nn
        _ = (n * n) * ((2 * KtA' + 2 * KtA) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) :=
            (mul_assoc n n _).symm
    have hHWdchain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
        (HWd.toSection x) ≤
        (n * n) * ((2 * KtA' + 2 * KtA) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) := by
      refine le_trans (hWd_head x) ?_
      refine le_trans (h2d_head x) ?_
      calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x (HW1d.toSection x)
          ≤ n * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((HdA' + HdA).toSection x)) :=
            mul_le_mul_of_nonneg_left (h1d_head x) hn_nn
        _ ≤ n * (n * ((2 * KtA' + 2 * KtA) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_nn
            exact mul_le_mul_of_nonneg_left (hHVc_head x) hn_nn
        _ = (n * n) * ((2 * KtA' + 2 * KtA) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)) :=
            (mul_assoc n n _).symm
    have hDpt0 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x (Dpt.toSection x) ≤
        CD 0 := by
      have h := hCD g₁ T htie hδ_le hδ0 hbound 0 x
      rw [iteratedCovGrad_zero] at h
      rw [Finset.sum_range_one, Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
      rw [hDpt_def]
      exact h
    have hT1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        (HdT1.toSection x) ≤
        CD 0 * ((n * n) * ((2 * KtA' + 2 * KtA) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
      rw [hHdT1_def]
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 2 6 2
        Dpt i HW11 x) ?_
      refine mul_le_mul hDpt0 hHVchain
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + i) x _) (hCD_nn 0)
    have hT2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        (HdT2.toSection x) ≤
        cP * ((n * n) * ((2 * KtA' + 2 * KtA) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))) := by
      rw [hHdT2_def]
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 2 6 2
        phiDt i HWd x) ?_
      refine mul_le_mul ?_ hHWdchain
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + i) x _) hcP_nn
      rw [hphiDt_def]
      exact hcP x
    calc (2 : ℝ) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          (HdT1.toSection x + HdT2.toSection x)
        ≤ (2 : ℝ) ^ 2 * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            (HdT1.toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (HdT2.toSection x)) :=
          mul_le_mul_of_nonneg_left
            (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
            (by norm_num)
      _ ≤ (2 : ℝ) ^ 2 * (2 * (CD 0 * ((n * n) * ((2 * KtA' + 2 * KtA) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x)))) +
          2 * (cP * ((n * n) * ((2 * KtA' + 2 * KtA) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_left hT1 (by norm_num))
            (mul_le_mul_of_nonneg_left hT2 (by norm_num))
      _ = 8 * (n * n) * (CD 0 + cP) * (2 * KtA' + 2 * KtA) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T).toSection x) :=
          ts_head_bound_factor (CD 0) cP n (2 * KtA' + 2 * KtA) _
  · intro x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
    have hb : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set Wfin : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hWfin_def
    have hWfin_nn : 0 ≤ Wfin :=
      Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
    have hWfin_one : 1 ≤ Wfin :=
      Combinatorics.one_le_boundedFactorGridWindow b hb (by omega)
    have hVd_res : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)).toSection x) ≤
        (2 * KcA' i + 2 * KcA i) * Wfin := by
      have hVd_split : iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA) =
          (iteratedCovGrad (I := I) g₀ 0 4 i (RLC11 - RLC01) - HdA') +
            (iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) - HdA) := by
        rw [show (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) =
            RLC01 - RLCfix from by
          rw [riemannLoweredBackgroundDifference, hRLC01_def, hRLCfix_def]]
        rw [show Vd = (RLC11 - RLC01) + (RLC01 - RLCfix) from by rw [hVd_def]; abel]
        rw [iteratedCovGrad_add (I := I) g₀ 0 4 i (RLC11 - RLC01) (RLC01 - RLCfix)]
        abel
      rw [hVd_split]
      rw [show (((iteratedCovGrad (I := I) g₀ 0 4 i (RLC11 - RLC01) - HdA') +
            (iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) -
              HdA)).toSection x) =
          (iteratedCovGrad (I := I) g₀ 0 4 i (RLC11 - RLC01) - HdA').toSection x +
            (iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) -
              HdA).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + i) x _ _) ?_
      have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 4 i (RLC11 - RLC01) - HdA').toSection x) ≤
          KcA' i * Wfin := by
        have h := hHdA'_res x
        rw [hRLC11_def, hRLC01_def]
        exact h
      have h2 := hHdA_res x
      calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i (RLC11 - RLC01) - HdA').toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) -
              HdA).toSection x)
          ≤ 2 * (KcA' i * Wfin) + 2 * (KcA i * Wfin) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = (2 * KcA' i + 2 * KcA i) * Wfin :=
          ts_two_mul_add_mul_factor (KcA' i) (KcA i) Wfin
    have hRLC11_res : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 4 i RLC11 - (HdA' + HdA)).toSection x) ≤
        (4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin := by
      have hsplit : iteratedCovGrad (I := I) g₀ 0 4 i RLC11 - (HdA' + HdA) =
          (iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)) +
            iteratedCovGrad (I := I) g₀ 0 4 i RLCfix := by
        rw [show RLC11 = Vd + RLCfix from by rw [hVd_def]; abel]
        rw [iteratedCovGrad_add (I := I) g₀ 0 4 i Vd RLCfix]
        abel
      rw [hsplit]
      rw [show (((iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)) +
            iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) =
          (iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)).toSection x +
            (iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + i) x _ _) ?_
      have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) ≤ cfix i * Wfin := by
        have h2a : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x) ≤ cfix i := by
          rw [hRLCfix_def]
          exact hcfix i x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x)
            ≤ cfix i := h2a
          _ = cfix i * 1 := (mul_one (cfix i)).symm
          _ ≤ cfix i * Wfin := mul_le_mul_of_nonneg_left hWfin_one (hcfix_nn i)
      calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 4 i RLCfix).toSection x)
          ≤ 2 * ((2 * KcA' i + 2 * KcA i) * Wfin) + 2 * (cfix i * Wfin) :=
            add_le_add (mul_le_mul_of_nonneg_left hVd_res (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = (4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin :=
          ts_twice_pair_plus_factor (KcA' i) (KcA i) (cfix i) Wfin
    have hT2res : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd) - HdT2).toSection x) ≤
        2 * (cP * ((n * n) * ((2 * KcA' i + 2 * KcA i) * Wfin))) := by
      rw [hHdT2_def]
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_parallel_argument_residual_le (I := I) (M := M) g₀ 2 6 2
        phiDt hphiDt_par WVd i HWd x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hchain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 6 i WVd - HWd).toSection x) ≤
          (n * n) * ((2 * KcA' i + 2 * KcA i) * Wfin) := by
        have hs1 := hWd_res x
        rw [← hWVd_def] at hs1
        refine le_trans hs1 ?_
        refine le_trans (h2d_res x) ?_
        calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x
              ((iteratedCovGrad (I := I) g₀ 1 5 i
                (slotExtend (I := I) (M := M) g₀ 0 4 Vd) - HW1d).toSection x)
            ≤ n * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
                ((iteratedCovGrad (I := I) g₀ 0 4 i Vd - (HdA' + HdA)).toSection x)) :=
              mul_le_mul_of_nonneg_left (h1d_res x) hn_nn
          _ ≤ n * (n * ((2 * KcA' i + 2 * KcA i) * Wfin)) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_nn
              exact mul_le_mul_of_nonneg_left hVd_res hn_nn
          _ = (n * n) * ((2 * KcA' i + 2 * KcA i) * Wfin) :=
            (mul_assoc n n _).symm
      have hp0 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x (phiDt.toSection x) ≤
          cP := by
        rw [hphiDt_def]; exact hcP x
      refine mul_le_mul hp0 hchain
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + i) x _) hcP_nn
    have hT1res : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig) - HdT1).toSection x) ≤
        2 * ((CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i)) * Wfin) +
        2 * ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
          ∑ k ∈ Finset.range i, (CD (i - k) * (n * n) *
            ((2 * C1 k + 4 * CA k) *
                Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k)) *
            Wfin) := by
      have hsplitT1 : iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig) - HdT1 =
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i)
              (iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11) +
            ∑ k ∈ Finset.range i,
              ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i k)
                (iteratedCovGrad (I := I) g₀ 2 6 k WBig) := by
        rw [iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ 2 6 2
          Dpt WBig i]
        rw [hHdT1_def]
        rw [operatorFieldComposition_sub_right_cc (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i)
          (iteratedCovGrad (I := I) g₀ 2 6 i WBig) HW11]
        exact add_sub_right_comm _ _ _
      rw [hsplitT1]
      rw [show ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i)
            (iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11) +
          ∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i k)
              (iteratedCovGrad (I := I) g₀ 2 6 k WBig)).toSection x) =
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i)
            (iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11)).toSection x +
          (∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i k)
              (iteratedCovGrad (I := I) g₀ 2 6 k WBig)).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
      have hDpt0 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x (Dpt.toSection x) ≤
          CD 0 := by
        have h := hCD g₁ T htie hδ_le hδ0 hbound 0 x
        rw [iteratedCovGrad_zero] at h
        rw [Finset.sum_range_one, Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
        rw [hDpt_def]
        exact h
      have hpiece1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + i) (2 + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i i)
            (iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11)).toSection x) ≤
          CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin := by
        refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 2 6 2
          Dpt i _ x) ?_
        have hchain : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11).toSection x) ≤
            (n * n) * ((4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin) := by
          have hs1 := h11_res x
          rw [← hWBig_def] at hs1
          refine le_trans hs1 ?_
          refine le_trans (h2c_res x) ?_
          calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + i) x
                ((iteratedCovGrad (I := I) g₀ 1 5 i
                  (slotExtend (I := I) (M := M) g₀ 0 4 RLC11) - HW1c).toSection x)
              ≤ n * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 i RLC11 -
                    (HdA' + HdA)).toSection x)) :=
                mul_le_mul_of_nonneg_left (h1c_res x) hn_nn
            _ ≤ n * (n * ((4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin)) := by
                refine mul_le_mul_of_nonneg_left ?_ hn_nn
                exact mul_le_mul_of_nonneg_left hRLC11_res hn_nn
            _ = (n * n) * ((4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin) :=
              (mul_assoc n n _).symm
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x (Dpt.toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + i) x
                ((iteratedCovGrad (I := I) g₀ 2 6 i WBig - HW11).toSection x)
            ≤ CD 0 * ((n * n) * ((4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin)) := by
              refine mul_le_mul hDpt0 hchain
                (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + i) x _)
                (hCD_nn 0)
          _ = CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i) * Wfin := by
            simp only [mul_assoc]
      have hpiece2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((∑ k ∈ Finset.range i,
            ccOperatorFieldComp (I := I) (M := M) g₀ 2 (6 + k) (2 + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 6 2 Dpt i k)
              (iteratedCovGrad (I := I) g₀ 2 6 k WBig)).toSection x) ≤
          (i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
            ∑ k ∈ Finset.range i, (CD (i - k) * (n * n) *
              ((2 * C1 k + 4 * CA k) *
                  Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k)) *
              Wfin := by
        refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ 2 6 2 Dpt WBig i x) ?_
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
        refine Finset.sum_le_sum (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        have hDptjet : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + (i - k)) x
            ((iteratedCovGrad (I := I) g₀ 6 2 (i - k) Dpt).toSection x) ≤
            CD (i - k) * (∑ l ∈ Finset.range ((i - k) + 1),
              Combinatorics.antidiagonalTupleGrid b l) := by
          have h := hCD g₁ T htie hδ_le hδ0 hbound (i - k) x
          rw [hDpt_def]
          exact h
        have hWjet : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + k) x
            ((iteratedCovGrad (I := I) g₀ 2 6 k WBig).toSection x) ≤
            (n * n) * ((2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
              Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k) := by
          rw [hWBig_def]
          rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
            sigmaE0 _ k x]
          refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
            (slotExtend (I := I) (M := M) g₀ 0 4 RLC11) k x) ?_
          have hinner : riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((4 + 1) + k) x
              ((iteratedCovGrad (I := I) g₀ 1 (4 + 1) k
                (slotExtend (I := I) (M := M) g₀ 0 4 RLC11)).toSection x) ≤
              n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                ((iteratedCovGrad (I := I) g₀ 0 4 k RLC11).toSection x) :=
            riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4 RLC11 k x
          have hRLC11jet : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
              ((iteratedCovGrad (I := I) g₀ 0 4 k RLC11).toSection x) ≤
              (2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
                Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k := by
            have hsplit11 : iteratedCovGrad (I := I) g₀ 0 4 k RLC11 =
                iteratedCovGrad (I := I) g₀ 0 4 k (RLC11 - RLC01) +
                  (iteratedCovGrad (I := I) g₀ 0 4 k
                    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) +
                    iteratedCovGrad (I := I) g₀ 0 4 k RLCfix) := by
              rw [← iteratedCovGrad_add (I := I) g₀ 0 4 k
                (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) RLCfix]
              rw [← iteratedCovGrad_add (I := I) g₀ 0 4 k (RLC11 - RLC01) _]
              refine congrArg (fun Z => iteratedCovGrad (I := I) g₀ 0 4 k Z) ?_
              rw [show (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) =
                  RLC01 - RLCfix from by
                rw [riemannLoweredBackgroundDifference, hRLC01_def, hRLCfix_def]]
              abel
            rw [hsplit11]
            rw [show ((iteratedCovGrad (I := I) g₀ 0 4 k (RLC11 - RLC01) +
                  (iteratedCovGrad (I := I) g₀ 0 4 k
                    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) +
                    iteratedCovGrad (I := I) g₀ 0 4 k RLCfix)).toSection x) =
                (iteratedCovGrad (I := I) g₀ 0 4 k (RLC11 - RLC01)).toSection x +
                  ((iteratedCovGrad (I := I) g₀ 0 4 k
                    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x +
                    (iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x) from by
              rw [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_add]; rfl]
            refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + k)
              x _ _) ?_
            have hd1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                ((iteratedCovGrad (I := I) g₀ 0 4 k (RLC11 - RLC01)).toSection x) ≤
                C1 k * (∑ k' ∈ Finset.range (k + 3),
                  Combinatorics.antidiagonalTupleGrid b k') := by
              have h := hC1 g₁ T htie hδ_le hδ0 hbound k x
              rw [hRLC11_def, hRLC01_def]
              exact h
            have hd23 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                ((iteratedCovGrad (I := I) g₀ 0 4 k
                    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x +
                  (iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x) ≤
                2 * (CA k * (∑ k' ∈ Finset.range (k + 3),
                  Combinatorics.antidiagonalTupleGrid b k')) + 2 * cfix k := by
              refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0
                (4 + k) x _ _) ?_
              have hd2 := hCA g₁ T htie hδ_le hδ0 hbound k x
              have hd3 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x) ≤ cfix k := by
                rw [hRLCfix_def]; exact hcfix k x
              exact add_le_add (mul_le_mul_of_nonneg_left hd2 (by norm_num))
                (mul_le_mul_of_nonneg_left hd3 (by norm_num))
            calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 k (RLC11 - RLC01)).toSection x) +
                2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 k
                      (riemannLoweredBackgroundDifference (I := I) (M := M)
                        g₀ g₁)).toSection x +
                    (iteratedCovGrad (I := I) g₀ 0 4 k RLCfix).toSection x)
                ≤ 2 * (C1 k * (∑ k' ∈ Finset.range (k + 3),
                    Combinatorics.antidiagonalTupleGrid b k')) +
                  2 * (2 * (CA k * (∑ k' ∈ Finset.range (k + 3),
                    Combinatorics.antidiagonalTupleGrid b k')) + 2 * cfix k) :=
                  add_le_add (mul_le_mul_of_nonneg_left hd1 (by norm_num))
                    (mul_le_mul_of_nonneg_left hd23 (by norm_num))
              _ = (2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
                    Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k :=
                ts_grid_sum_factor (C1 k) (CA k) (cfix k) _
          calc n * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((4 + 1) + k) x
                ((iteratedCovGrad (I := I) g₀ 1 (4 + 1) k
                  (slotExtend (I := I) (M := M) g₀ 0 4 RLC11)).toSection x)
              ≤ n * (n * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + k) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 k RLC11).toSection x)) :=
                mul_le_mul_of_nonneg_left hinner hn_nn
            _ ≤ n * (n * ((2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
                  Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k)) := by
                refine mul_le_mul_of_nonneg_left ?_ hn_nn
                exact mul_le_mul_of_nonneg_left hRLC11jet hn_nn
            _ = (n * n) * ((2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
                  Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k) :=
              (mul_assoc n n _).symm
        have hDptW : (∑ l ∈ Finset.range ((i - k) + 1),
            Combinatorics.antidiagonalTupleGrid b l) ≤
            Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1) :=
          sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (le_refl _)
        have htgW : (∑ k' ∈ Finset.range (k + 3),
            Combinatorics.antidiagonalTupleGrid b k') ≤
            Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3) :=
          sum_antidiagonalTupleGrid_le_boundedFactorGridWindow b hb (by omega) (le_refl _)
        have hWpair : Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3) ≤
            Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) * Wfin := by
          refine le_trans (Combinatorics.boundedFactorGridWindow_mul_le b hb (i + 1)
            ((i - k) + 1) (k + 3) (by omega) (by omega)) ?_
          refine mul_le_mul_of_nonneg_left ?_
            (Combinatorics.windowPairCellCount_nonneg _ _)
          rw [hWfin_def]
          refine Combinatorics.boundedFactorGridWindow_mono b hb (le_refl _) ?_
          omega
        have hDptWfin : Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1) ≤
            Wfin := by
          rw [hWfin_def]
          exact Combinatorics.boundedFactorGridWindow_mono b hb (le_refl _) (by omega)
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + (i - k)) x
              ((iteratedCovGrad (I := I) g₀ 6 2 (i - k) Dpt).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + k) x
              ((iteratedCovGrad (I := I) g₀ 2 6 k WBig).toSection x)
            ≤ (CD (i - k) * (∑ l ∈ Finset.range ((i - k) + 1),
                Combinatorics.antidiagonalTupleGrid b l)) *
              ((n * n) * ((2 * C1 k + 4 * CA k) * (∑ k' ∈ Finset.range (k + 3),
                Combinatorics.antidiagonalTupleGrid b k') + 4 * cfix k)) := by
              refine mul_le_mul hDptjet hWjet
                (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + k) x _) ?_
              exact mul_nonneg (hCD_nn _) (Finset.sum_nonneg fun l _ =>
                Combinatorics.antidiagonalTupleGrid_nonneg b hb l)
          _ ≤ (CD (i - k) * Combinatorics.boundedFactorGridWindow b (i + 1)
                ((i - k) + 1)) *
              ((n * n) * ((2 * C1 k + 4 * CA k) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3) + 4 * cfix k)) := by
              refine mul_le_mul ?_ ?_ ?_ ?_
              · exact mul_le_mul_of_nonneg_left hDptW (hCD_nn _)
              · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn_nn hn_nn)
                refine add_le_add ?_ (le_refl _)
                refine mul_le_mul_of_nonneg_left htgW ?_
                exact add_nonneg (mul_nonneg (by norm_num) (hC1_nn k))
                  (mul_nonneg (by norm_num) (hCA_nn k))
              · refine mul_nonneg (mul_nonneg hn_nn hn_nn) ?_
                refine add_nonneg ?_ ?_
                · refine mul_nonneg ?_ (Finset.sum_nonneg fun k' _ =>
                    Combinatorics.antidiagonalTupleGrid_nonneg b hb k')
                  exact add_nonneg (mul_nonneg (by norm_num) (hC1_nn k))
                    (mul_nonneg (by norm_num) (hCA_nn k))
                · exact mul_nonneg (by norm_num) (hcfix_nn k)
              · exact mul_nonneg (hCD_nn _)
                  (Combinatorics.boundedFactorGridWindow_nonneg b hb _ _)
          _ = CD (i - k) * (n * n) * (2 * C1 k + 4 * CA k) *
                (Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3)) +
              CD (i - k) * (n * n) * (4 * cfix k) *
                Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1) :=
              ts_product_sum_expand (CD (i - k)) (n * n) (2 * C1 k + 4 * CA k)
                (4 * cfix k)
                (Combinatorics.boundedFactorGridWindow b (i + 1) ((i - k) + 1))
                (Combinatorics.boundedFactorGridWindow b (i + 1) (k + 3))
          _ ≤ CD (i - k) * (n * n) * (2 * C1 k + 4 * CA k) *
                (Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) * Wfin) +
              CD (i - k) * (n * n) * (4 * cfix k) * Wfin := by
              refine add_le_add ?_ ?_
              · refine mul_le_mul_of_nonneg_left hWpair ?_
                refine mul_nonneg (mul_nonneg (hCD_nn _) (mul_nonneg hn_nn hn_nn)) ?_
                exact add_nonneg (mul_nonneg (by norm_num) (hC1_nn k))
                  (mul_nonneg (by norm_num) (hCA_nn k))
              · refine mul_le_mul_of_nonneg_left hDptWfin ?_
                refine mul_nonneg (mul_nonneg (hCD_nn _) (mul_nonneg hn_nn hn_nn)) ?_
                exact mul_nonneg (by norm_num) (hcfix_nn k)
          _ = (CD (i - k) * (n * n) *
              ((2 * C1 k + 4 * CA k) *
                  Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k)) *
              Wfin :=
            ts_product_sum_factor (CD (i - k)) (n * n) (2 * C1 k + 4 * CA k)
              (4 * cfix k) (Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3)) Wfin
      have htwo : (0 : ℝ) ≤ 2 := by norm_num
      exact add_le_add (mul_le_mul_of_nonneg_left hpiece1 htwo)
        (mul_le_mul_of_nonneg_left hpiece2 htwo)
    have hsmul_diff : iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) -
          (2 : ℝ) • (HdT1 + HdT2) =
        (2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig) - HdT1) +
          (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd) - HdT2)) :=
      ts_riemann_coeff_sub_head_eq g₀ g₁ i Dpt phiDt WBig WVd HdT1 HdT2 hRiemD
    have hT1res' := hT1res.trans_eq
      (ts_residual_sum_factor (Finset.range i)
        (fun k => CD (i - k) * (n * n) *
          ((2 * C1 k + 4 * CA k) *
              Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k))
        (CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i))
        ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i) Wfin)
    have hT2res' := hT2res.trans_eq
      (ts_nested_mul_assoc cP (n * n) (2 * KcA' i + 2 * KcA i) Wfin)
    exact ts_combine_riemannianFiberNormSq_residual g₀ i x
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 Dpt WBig))
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 phiDt WVd))
      HdT1 HdT2
      (CD 0 * (n * n) * (4 * KcA' i + 4 * KcA i + 2 * cfix i))
      ((i : ℝ) * operatorFieldApplicationGdiag (E := E) i *
        ∑ k ∈ Finset.range i, CD (i - k) * (n * n) *
          ((2 * C1 k + 4 * CA k) *
              Combinatorics.windowPairCellCount ((i - k) + 1) (k + 3) + 4 * cfix k))
      (cP * (n * n)) (2 * KcA' i + 2 * KcA i) Wfin hsmul_diff hT1res' hT2res'

end TopOrderSeparatedRungRiemannCoeff

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/CurvatureCoefficientDifferenceJetTower/TopOrder/CurvatureBounds.lean ======
