-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/SymmetricCoefficientBounds.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/FiberNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/SymmetricCoefficientBounds.lean ======
section


open DifferentialGeometry.TensorMetric (fiberNormSqComponent fiberNormSqSummand
  fiberNormSqSummand_eq_component_sq riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg tensorInnerPointwise
  tensorInnerPointwise_add_left tensorInnerPointwise_add_right tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right tensorInnerPointwise_sq_le_mul tensorInnerPointwise_symm)
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.TensorRSNabla

section NormedReindexing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_le_of_sq_le_mul {c A : ℝ} (hA : 0 ≤ A) (h : c ^ 2 ≤ A * A) :
    c ≤ A := by
  nlinarith [h, hA, sq_nonneg (c - A), sq_nonneg (c + A)]

private lemma real_half_average_le {c A B : ℝ} (hcA : c ≤ A) (hBA : B = A) :
    1 / 2 * (1 / 2 * A + 1 / 2 * c) + 1 / 2 * (1 / 2 * c + 1 / 2 * B) ≤ A := by
  rw [hBA]; linarith

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ofModel_domDomCongr_toModel_eq {r : ℕ} {x : M} (σ' : Equiv.Perm (Fin r))
    (d : Tensor0SSpace r I x) :
    (Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ'
        (Tensor0SSpace.toModel d)) : Tensor0SSpace r I x) =
      Tensor0SSpace.domDomCongr d σ' := by
  rfl

private lemma domDomCongr_perm_fin0_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (σ : Equiv.Perm (Fin 0)) (f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => A) ℝ) :
    ContinuousMultilinearMap.domDomCongr σ f = f := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  exact k.elim0

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma reindexCoefficientInputSlotsFiber_fin0 {s : ℕ} {x : M} (σ' : Equiv.Perm (Fin 0))
    (A : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x) :
    reindexCoefficientInputSlotsFiber (I := I) 0 s σ' x A = A := by
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply]
  congr 1
  rw [domDomCongr_perm_fin0_apply, Tensor0SSpace.ofModel_toModel]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma reindexCoefficientInputSlots_fin0 (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (R : SmoothCcTensor g₀ 0 s) (σ' : Equiv.Perm (Fin 0)) :
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 0 s R σ' = R := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [reindexCoefficientInputSlots_toSection]
  exact reindexCoefficientInputSlotsFiber_fin0 (I := I) σ' (R.toSection x)

private def reindexInputSection {r : ℕ} (σ' : Equiv.Perm (Fin r))
    (w : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun y : M => Tensor0SSpace r I y)⟯) :
    Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun y : M => Tensor0SSpace r I y)⟯ :=
  ContMDiffSection.mk
    (fun y => Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.domDomCongr σ' (Tensor0SSpace.toModel (w y))))
    (by
      refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
        (fun x => (Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr σ'
              (Tensor0SBundle.Tensor0SSpace.toModel (w x))) :
              Tensor0SBundle.Tensor0SSpace r I x))).mpr ?_
      have hYcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
        (fun x => w x)).mp w.contMDiff
      intro τ x₀
      refine (hYcoord (τ ∘ σ') x₀).congr_of_eventuallyEq ?_
      filter_upwards [Filter.univ_mem] with x _
      rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
      change (ContinuousMultilinearMap.domDomCongr σ'
          (Tensor0SBundle.Tensor0SSpace.toModel (w x)))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
              ((Module.finBasis ℝ E) (τ j)))) = _
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma reindexInputSection_apply {r : ℕ} (σ' : Equiv.Perm (Fin r))
    (w : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun y : M => Tensor0SSpace r I y)⟯) (y : M) :
    (reindexInputSection (I := I) (M := M) σ' w) y =
      Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr σ' (Tensor0SSpace.toModel (w y))) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma section_tensorSectionMDiffAt {n : ℕ}
    (w : Cₛ^∞⟮I; Tensor0SModel n ℝ E, (fun y : M => Tensor0SSpace n I y)⟯) (x : M) :
    DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt (I := I) n (fun y => w y) x :=
  (w.contMDiff.contMDiffAt).mdifferentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma tensorCovDerivAt_reindexCoefficientInputSlots (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g r s) (σ' : Equiv.Perm (Fin r)) (x : M) (v0 : E) :
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g r s
          (reindexCoefficientInputSlots (I := I) (M := M) g r s R σ') x v0) =
      reindexCoefficientInputSlotsFiber (I := I) r s σ' x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s R x v0) := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply]
  rcases r with _ | r'
  · rw [reindexCoefficientInputSlots_fin0 (I := I) (M := M) g s R σ']
    congr 1
    rw [domDomCongr_perm_fin0_apply, Tensor0SSpace.ofModel_toModel]
  · obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := Tensor0SModel (r' + 1) ℝ E) (V := fun y : M => Tensor0SSpace (r' + 1) I y)
      (n := (⊤ : ℕ∞)) x D
    set ŵ := reindexInputSection (I := I) (M := M) σ' w with hŵ_def
    have hŵ_apply : ∀ y : M, ŵ y =
        Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr σ' (Tensor0SSpace.toModel (w y))) := by
      intro y; rw [hŵ_def, reindexInputSection_apply]
    have hŵx : ŵ x = Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr σ' (Tensor0SSpace.toModel (w x))) := hŵ_apply x
    have hL1 := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) (r' + 1) s
      (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
      (reindexCoefficientInputSlots (I := I) (M := M) g (r' + 1) s R σ').toSection w x v0
    have hL2 := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) (r' + 1) s
      (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
      R.toSection ŵ x v0
    have hF : (fun y : M =>
          (show Tensor0SSpace (r' + 1) I y →L[ℝ] Tensor0SSpace s I y from
            (reindexCoefficientInputSlots (I := I) (M := M) g (r' + 1) s R σ').toSection y) (w y)) =
        (fun y : M =>
          (show Tensor0SSpace (r' + 1) I y →L[ℝ] Tensor0SSpace s I y from R.toSection y)
            (ŵ y)) := by
      funext y
      rw [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply, hŵ_apply]
    have hcomm : Tensor0SNabla.tensor0SCovariantDerivative I M (r' + 1)
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (fun y => ŵ y) x v0 =
        Tensor0SSpace.ofModel (ContinuousMultilinearMap.domDomCongr σ'
          (Tensor0SSpace.toModel
            (Tensor0SNabla.tensor0SCovariantDerivative I M (r' + 1)
              (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (fun y => w y) x v0))) := by
      have hrel : ∀ y : M, (fun z => ŵ z) y =
          ContinuousMultilinearMap.domDomCongr σ'
            (show ContinuousMultilinearMap ℝ (fun _ : Fin (r' + 1) => TangentSpace I y) ℝ from
              (fun z => w z) y) := by
        intro y
        change ŵ y = ContinuousMultilinearMap.domDomCongr σ'
          (show ContinuousMultilinearMap ℝ (fun _ : Fin (r' + 1) => TangentSpace I y) ℝ from w y)
        rw [hŵ_apply]
        exact ofModel_domDomCongr_toModel_eq (I := I) σ' (w y)
      have hd := tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) r' g σ'
        (fun y => w y) (fun y => ŵ y) x v0
        (section_tensorSectionMDiffAt (I := I) (M := M) w x)
        (section_tensorSectionMDiffAt (I := I) (M := M) ŵ x)
        hrel
      exact hd.trans (ofModel_domDomCongr_toModel_eq (I := I) σ'
        (Tensor0SNabla.tensor0SCovariantDerivative I M (r' + 1)
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (fun y => w y) x v0)).symm
    rw [← hw, ← hŵx]
    change (show Tensor0SSpace (r' + 1) I x →L[ℝ] Tensor0SSpace s I x from
          TensorRSNabla.tensorRSCovariantDerivative I M (r' + 1) s
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (reindexCoefficientInputSlots (I := I) (M := M) g (r' + 1) s R σ').toSection x v0) (w x) =
        (show Tensor0SSpace (r' + 1) I x →L[ℝ] Tensor0SSpace s I x from
          TensorRSNabla.tensorRSCovariantDerivative I M (r' + 1) s
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            R.toSection x v0) (ŵ x)
    rw [hL1, hL2, hF]
    congr 1
    rw [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply]
    congr 1
    exact hcomm.symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma covGrad_reindexCoefficientInputSlots (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g r s) (σ' : Equiv.Perm (Fin r)) :
    covGrad (I := I) (M := M) g r s (reindexCoefficientInputSlots (I := I) (M := M) g r s R σ') =
      reindexCoefficientInputSlots (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s R) σ' := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [covGrad_toSection_apply_eval, reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply,
    covGrad_toSection_apply_eval]
  have hop := tensorCovDerivAt_reindexCoefficientInputSlots (I := I) (M := M) g r s R σ' x (v 0)
  have hopD := DFunLike.congr_fun hop D
  rw [reindexCoefficientInputSlotsFiber_apply] at hopD
  rw [hopD]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma iteratedCovGrad_reindexCoefficientInputSlots (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g r s) (σ' : Equiv.Perm (Fin r)) (k : ℕ) :
    iteratedCovGrad (I := I) g r s k (reindexCoefficientInputSlots (I := I) (M := M) g r s R σ') =
      reindexCoefficientInputSlots (I := I) (M := M) g r (s + k)
        (iteratedCovGrad (I := I) g r s k R) σ' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedCovGrad_succ, ih, covGrad_reindexCoefficientInputSlots]
    rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma domDomCongr_compMkPiAlgebra_eq (g : SmoothRiemannianMetric I M) (r : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (σ' : Equiv.Perm (Fin r)) :
    Tensor0SSpace.domDomCongr
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K k))))) σ' =
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K (σ'.symm k))))) := by
  classical
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval
      (Tensor0SSpace.domDomCongr
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K k))))) σ') v =
    Tensor0SSpace.eval
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K (σ'.symm k)))))) v
  rw [Tensor0SSpace.eval_domDomCongr, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq,
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply]
  change (∏ k : Fin r, g.inner x (e (K k)) ((v ∘ σ') k)) =
    ∏ k : Fin r, g.inner x (e (K (σ'.symm k))) (v k)
  rw [← Equiv.prod_comp σ' (fun j => g.inner x (e (K (σ'.symm j))) (v j))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [Equiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_reindexCoefficientInputSlotsFiber (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) (σ' : Equiv.Perm (Fin r))
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s
        (show TensorRSSpace r s I x from reindexCoefficientInputSlotsFiber (I := I) r s σ' x A) n e K J =
      fiberNormSqComponent (I := I) (M := M) g x r s
        (show TensorRSSpace r s I x from A) n e (fun k => K (σ'.symm k)) J := by
  classical
  rw [fiberNormSqComponent, fiberNormSqComponent]
  rw [reindexCoefficientInputSlotsFiber_apply]
  congr 1
  rw [ofModel_domDomCongr_toModel_eq (I := I) σ']
  rw [domDomCongr_compMkPiAlgebra_eq (I := I) (M := M) g r x e K σ']

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (σ' : Equiv.Perm (Fin r)) (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        (show TensorRSSpace r s I x from reindexCoefficientInputSlotsFiber (I := I) r s σ' x A) =
      riemannianFiberNormSq (I := I) (M := M) g r s x
        (show TensorRSSpace r s I x from A) := by
  classical
  obtain ⟨n, e, _hn, _horth, _hpars, hsum⟩ :=
    exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g r s x
  rw [hsum (show TensorRSSpace r s I x from reindexCoefficientInputSlotsFiber (I := I) r s σ' x A),
    hsum (show TensorRSSpace r s I x from A)]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ' (Equiv.refl (Fin n)))
    (fun K => ∑ J : Fin s → Fin n,
      fiberNormSqSummand (I := I) (M := M) g x r s
        (show TensorRSSpace r s I x from reindexCoefficientInputSlotsFiber (I := I) r s σ' x A) n e K J)
    (fun K => ∑ J : Fin s → Fin n,
      fiberNormSqSummand (I := I) (M := M) g x r s
        (show TensorRSSpace r s I x from A) n e K J)
    (fun K => ?_)
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [fiberNormSqSummand_eq_component_sq, fiberNormSqSummand_eq_component_sq]
  rw [fiberNormSqComponent_reindexCoefficientInputSlotsFiber (I := I) (M := M) g r s x A σ' e K J]
  have hev : (Equiv.arrowCongr σ' (Equiv.refl (Fin n))) K = (fun k => K (σ'.symm k)) := by
    funext a; simp [Equiv.arrowCongr]
  rw [hev]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma norm_reindexCoefficientInputSlots_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g r s) (σ' : Equiv.Perm (Fin r)) :
    ‖reindexCoefficientInputSlots (I := I) (M := M) g r s W σ'‖ = ‖W‖ := by
  classical
  have hpt : ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g r s x
          ((reindexCoefficientInputSlots (I := I) (M := M) g r s W σ').toFun x)
          ((reindexCoefficientInputSlots (I := I) (M := M) g r s W σ').toFun x) =
        tensorInnerPointwise (I := I) (M := M) g r s x (W.toFun x) (W.toFun x) := by
    intro x
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x
        ((reindexCoefficientInputSlots (I := I) (M := M) g r s W σ').toSection x),
      ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (W.toSection x),
      reindexCoefficientInputSlots_toSection]
    exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g r s x σ' (W.toSection x)
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def]
  unfold tensorL2Norm tensorL2Inner
  simp_rw [hpt]

end NormedReindexing

section RiemannianBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGrad_smul_aux (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem symmAbsorbedCoeff_riemannianFiberNormSq_le (g₀ : SmoothRiemannianMetric I M) (i : ℕ)
    (R : SmoothCcTensor g₀ (2 + i) 2) (σ' : Equiv.Perm (Fin (2 + i))) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ (2 + i) 2 x
        ((symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ').toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ (2 + i) 2 x (R.toSection x) := by
  classical
  set Rm : TensorRSModel (2 + i) 2 ℝ E :=
    TensorRSSpace.toModel (R.toSection x) with hRm
  set Pm : TensorRSModel (2 + i) 2 ℝ E :=
    TensorRSSpace.toModel
      ((reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ').toSection x) with hPm
  have htoModel : TensorRSSpace.toModel
      ((symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ').toSection x) =
      (1 / 2 : ℝ) • Rm + (1 / 2 : ℝ) • Pm := by
    have hsec : (symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ').toSection x =
        (1 / 2 : ℝ) • (R.toSection x) +
          (1 / 2 : ℝ) • ((reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ').toSection x) := rfl
    rw [hsec, TensorRSSpace.toModel_add, TensorRSSpace.toModel_smul, TensorRSSpace.toModel_smul,
      ← hRm, ← hPm]
  have hBA : tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Pm Pm =
      tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Rm := by
    rw [hPm, hRm,
      ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ').toSection x),
      ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x
        (R.toSection x),
      reindexCoefficientInputSlots_toSection]
    exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ (2 + i) 2 x σ'
      (R.toSection x)
  have hA_nn : 0 ≤ tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Rm := by
    rw [hRm, ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x
      (R.toSection x)]
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (2 + i) 2 x (R.toSection x)
  have hCS : tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Pm ^ 2 ≤
      tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Rm *
        tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Pm Pm :=
    tensorInnerPointwise_sq_le_mul (I := I) (M := M) g₀ (2 + i) 2 x Rm Pm
  have hCA : tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Pm ≤
      tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x Rm Rm := by
    rw [hBA] at hCS
    exact real_le_of_sq_le_mul hA_nn hCS
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x
      ((symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ').toSection x),
    htoModel,
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ (2 + i) 2 x (R.toSection x),
    ← hRm]
  simp only [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
    tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
  rw [tensorInnerPointwise_symm (I := I) (M := M) g₀ (2 + i) 2 x Pm Rm]
  exact real_half_average_le hCA hBA

omit [NeZero (Module.finrank ℝ E)] in
theorem symmAbsorbedCoeff_jet_le (g₀ : SmoothRiemannianMetric I M) (i n : ℕ)
    (R : SmoothCcTensor g₀ (2 + i) 2) (σ' : Equiv.Perm (Fin (2 + i))) :
    (∑ k ∈ Finset.range n,
        ‖iteratedCovGrad (I := I) g₀ (2 + i) 2 k (symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ')‖ ^
          2) ≤
      ∑ k ∈ Finset.range n, ‖iteratedCovGrad (I := I) g₀ (2 + i) 2 k R‖ ^ 2 := by
  classical
  refine Finset.sum_le_sum (fun k _ => ?_)
  set X : SmoothCcTensor g₀ (2 + i) (2 + k) :=
    iteratedCovGrad (I := I) g₀ (2 + i) 2 k R with hX
  set Y : SmoothCcTensor g₀ (2 + i) (2 + k) :=
    iteratedCovGrad (I := I) g₀ (2 + i) 2 k
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ') with hY
  have hsymm : iteratedCovGrad (I := I) g₀ (2 + i) 2 k
      (symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ') = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := by
    rw [hX, hY, symmAbsorbedCoeff, iteratedCovGrad_add, iteratedCovGrad_smul_aux,
      iteratedCovGrad_smul_aux]
  have hY_norm : ‖Y‖ = ‖X‖ := by
    rw [hY, iteratedCovGrad_reindexCoefficientInputSlots, ← hX]
    exact norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ (2 + i) (2 + k) X σ'
  have htri : ‖(1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y‖ ≤ ‖X‖ := by
    calc ‖(1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y‖
        ≤ ‖(1 / 2 : ℝ) • X‖ + ‖(1 / 2 : ℝ) • Y‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖X‖ + (1 / 2 : ℝ) * ‖Y‖ := by
          rw [norm_smul, norm_smul]; norm_num
      _ = (1 / 2 : ℝ) * ‖X‖ + (1 / 2 : ℝ) * ‖X‖ := by rw [hY_norm]
      _ = ‖X‖ := by ring
  rw [hsymm]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

end RiemannianBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/SymmetricCoefficientBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/FiberNorm.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem exists_iteratedCovGrad_rs_toModel_domDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : Equiv.Perm (Fin s))
    (Φ Φ' : SmoothCcTensor g r s)
    (hrel : ∀ (y : M) (d : Tensor0SSpace r I y),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ'.toSection y) d) =
        ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ.toSection y) d)))
    (i : ℕ) :
    ∃ τ : Equiv.Perm (Fin (s + i)), ∀ (x : M) (d : Tensor0SSpace r I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + i) I x from
            (iteratedCovGrad (I := I) g r s i Φ').toSection x) d) =
        ContinuousMultilinearMap.domDomCongr τ
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + i) I x from
              (iteratedCovGrad (I := I) g r s i Φ).toSection x) d)) := by
  induction i with
  | zero =>
    refine ⟨σ, fun x d => ?_⟩
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
    exact hrel x d
  | succ i ih =>
    obtain ⟨τ, hτ⟩ := ih
    refine ⟨Equiv.Perm.decomposeFin.symm (0, τ), fun x d => ?_⟩
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ]
    apply ContinuousMultilinearMap.ext
    intro v
    exact DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_rs_toModel_domDomCongr
      (I := I) (M := M) g r (s + i) τ
      (iteratedCovGrad (I := I) g r s i Φ) (iteratedCovGrad (I := I) g r s i Φ')
      hτ x d v

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : Equiv.Perm (Fin s))
    (Φ Φ' : SmoothCcTensor g r s)
    (hrel : ∀ (y : M) (d : Tensor0SSpace r I y),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ'.toSection y) d) =
        ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel
            ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from Φ.toSection y) d)))
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i Φ').toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i Φ).toSection x) := by
  classical
  obtain ⟨τ, hτ⟩ :=
    exists_iteratedCovGrad_rs_toModel_domDomCongr (I := I) (M := M) g r s σ Φ Φ' hrel i
  have hsec : (iteratedCovGrad (I := I) g r s i Φ').toSection x =
      tensorRSDomDomCongr τ ((iteratedCovGrad (I := I) g r s i Φ).toSection x) := by
    apply ContinuousLinearMap.ext
    intro d
    apply Tensor0SSpace.toModel_injective
    change Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + i) I x from
          (iteratedCovGrad (I := I) g r s i Φ').toSection x) d) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + i) I x from
          tensorRSDomDomCongr τ ((iteratedCovGrad (I := I) g r s i Φ).toSection x)) d)
    rw [toModel_rsDomDomCongr_apply]
    exact hτ x d
  rw [hsec]
  exact riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g r (s + i) x τ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g r s) (σ' : Equiv.Perm (Fin r)) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.reindexCoefficientInputSlots
            (I := I) (M := M) g r s R σ')).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i R).toSection x) := by
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.iteratedCovGrad_reindexCoefficientInputSlots
        (I := I) (M := M) g r s R σ' i,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.reindexCoefficientInputSlots_toSection,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g r s) (σ : Equiv.Perm (Fin r)) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g r s i
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.reindexCoefficientInputSlots
          (I := I) (M := M) g r s R σ)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s i R‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.iteratedCovGrad_reindexCoefficientInputSlots
      (I := I) (M := M) g r s R σ i,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.norm_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g r (s + i)]

end Spectral
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Integral.Connection

alias exists_iteratedCovGrad_rs_toModel_domDomCongr :=
  DifferentialGeometry.Analysis.Spectral.exists_iteratedCovGrad_rs_toModel_domDomCongr
alias riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr :=
  DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
alias riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq :=
  DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Permutation/FiberNorm.lean ======
