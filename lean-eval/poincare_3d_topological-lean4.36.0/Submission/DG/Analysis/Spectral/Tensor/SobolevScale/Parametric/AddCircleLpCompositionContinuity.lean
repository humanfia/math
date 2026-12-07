-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/ProductDifference.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLocalComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleContinuousComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Separable.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTameComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLpCompositionContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.Multiplication
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacianNorm
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.ScalarComposition
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.Product
import Submission.DG.Topology.MetricSpace.DenseExtension
import Submission.DG.Topology.ContinuousMap.CompactRange
import Mathlib.Topology.UniformSpace.HeineCantor
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuousInjective
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Defs
import Submission.DG.Analysis.Spectral.Intrinsic.CompactResolvent
import Submission.DG.Analysis.Integration.Lp.Lifting
import Submission.DG.Analysis.Integration.Lp.BoundedConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/ProductDifference.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

theorem scalar_product_sub_hs_bound (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D T : SmoothCcTensor g 0 0,
      ‖ccTensorToHs g 0 (n : ℝ)
        (ccOperatorFieldComp g 0 0 0 A B - ccOperatorFieldComp g 0 0 0 D T)‖ ≤
        C * (‖ccTensorToHs g 0 (n : ℝ) A‖ * ‖ccTensorToHs g 0 (n : ℝ) (B - T)‖ +
          ‖ccTensorToHs g 0 (n : ℝ) (A - D)‖ * ‖ccTensorToHs g 0 (n : ℝ) T‖) := by
  obtain ⟨C, hC, hbound⟩ := scalar_product_hs_bound g n hn
  refine ⟨C, hC, ?_⟩
  intro A B D T
  have heq : ccOperatorFieldComp g 0 0 0 A B - ccOperatorFieldComp g 0 0 0 D T =
      ccOperatorFieldComp g 0 0 0 A (B - T) +
        ccOperatorFieldComp g 0 0 0 (A - D) T := by
    rw [ccOperatorFieldComp_sub_right, operatorFieldComposition_sub_left]
    abel
  rw [heq, ccTensorToHs_add]
  calc
    _ ≤ ‖ccTensorToHs g 0 (n : ℝ) (ccOperatorFieldComp g 0 0 0 A (B - T))‖ +
        ‖ccTensorToHs g 0 (n : ℝ) (ccOperatorFieldComp g 0 0 0 (A - D) T)‖ :=
      norm_add_le _ _
    _ ≤ C * ‖ccTensorToHs g 0 (n : ℝ) A‖ * ‖ccTensorToHs g 0 (n : ℝ) (B - T)‖ +
        C * ‖ccTensorToHs g 0 (n : ℝ) (A - D)‖ * ‖ccTensorToHs g 0 (n : ℝ) T‖ :=
      add_le_add (hbound A (B - T)) (hbound (A - D) T)
    _ = _ := by ring

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/ProductDifference.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleComposition.lean ======
section


noncomputable section

open scoped Manifold ContDiff BigOperators

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private theorem scalar0_ccOperatorFieldComp
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S T : SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
    TensorRSField.scalar0 (ccOperatorFieldComp g 0 0 0 S T).toSection x =
      TensorRSField.scalar0 S.toSection x * TensorRSField.scalar0 T.toSection x := by
  let f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
    ⟨TensorRSField.scalar0 S.toSection, TensorRSField.scalar0_smooth S.toSection⟩
  have hS : scalarCc g f = S := SmoothCcTensor.ext_scalar0 (scalar0_scalarCc g f)
  rw [← hS, operatorFieldComposition_zero_eq_operatorFieldApply, app_scalarCc,
    scalar0_smul_cc, scalar0_scalarCc]

private theorem scalar0_sum {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (s : Finset ι) (u : ι → SmoothCcTensor g 0 0) :
    TensorRSField.scalar0 (∑ i ∈ s, u i).toSection =
      ∑ i ∈ s, TensorRSField.scalar0 (u i).toSection := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, SmoothCcTensor.toSection_zero,
      TensorRSField.scalar0_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, SmoothCcTensor.toSection_add,
      TensorRSField.scalar0_add, ih]

open scoped Classical in
theorem parameterDerivativeCcTensor_scalarCompOn
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U) :
    parameterDerivativeCcTensor g (SmoothCcTensor.scalarCompOn u F hF hu) =
      ∑ i, ccOperatorFieldComp g 0 0 0
        (SmoothCcTensor.scalarCompOn u
          (fun z => fderiv ℝ F z (Pi.single i 1))
          ((hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) hu)
        (parameterDerivativeCcTensor g (u i)) := by
  classical
  apply SmoothCcTensor.ext_scalar0
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [scalar0_parameterDerivativeCcTensor_coe, SmoothCcTensor.scalar0_scalarCompOn,
    scalar0_sum]
  simp only [Finset.sum_apply, scalar0_ccOperatorFieldComp,
    SmoothCcTensor.scalar0_scalarCompOn, scalar0_parameterDerivativeCcTensor_coe]
  let v : ℝ → ι → ℝ := fun t i => TensorRSField.scalar0 (u i).toSection (t : AddCircle (1 : ℝ))
  have hv (i : ι) : DifferentiableAt ℝ (fun t => v t i) x :=
    (((TensorRSField.scalar0_smooth (u i).toSection).comp contMDiff_coe).contDiff).differentiable (by simp) x
  have hFx : DifferentiableAt ℝ F (v x) :=
    (hF.contDiffAt (hU.mem_nhds (hu (x : AddCircle (1 : ℝ))))).differentiableAt (by simp)
  have hchain := hFx.hasFDerivAt.comp_hasDerivAt x
    ((differentiableAt_pi.mpr hv).hasDerivAt)
  change deriv (F ∘ v) x = _
  rw [hchain.deriv, deriv_pi hv, pi_eq_sum_univ' (fun i => deriv (fun t => v t i) x), map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul]
  exact mul_comm _ _

theorem parameterDerivativeCcTensor_sub
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S T : SmoothCcTensor g 0 0) :
    parameterDerivativeCcTensor g (S - T) =
      parameterDerivativeCcTensor g S - parameterDerivativeCcTensor g T := by
  simp only [parameterDerivativeCcTensor, covGrad_sub, operatorFieldApplication_sub_right]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem norm_parameterDerivativeCcTensor_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 0,
      ‖ccTensorToHs g 0 (n : ℝ) (parameterDerivativeCcTensor g S)‖ ≤
        C * ‖ccTensorToHs g 0 ((n : ℝ) + 1) S‖ := by
  refine ⟨‖parameterDerivativeHs g n‖, norm_nonneg _, ?_⟩
  intro S
  have h := (parameterDerivativeHs g n).le_opNorm
    (ccTensorToHs g 0 ((n : ℝ) + 1) S)
  rw [parameterDerivativeHs_apply_ccTensorToHs] at h
  exact h

private theorem scalar0_sub_norm_le_sum_hs {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (hσ : 1 ≤ σ)
    (u v : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
    ‖(fun i => TensorRSField.scalar0 (u i).toSection x) -
      (fun i => TensorRSField.scalar0 (v i).toSection x)‖ ≤
      ‖scalarH1ToContinuous g‖ * ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hh := ((ContinuousMap.norm_coe_le_norm
    (scalarH1ToContinuous g (ccTensorToHs g 0 1 (u i - v i))) x).trans
      ((scalarH1ToContinuous g).le_opNorm (ccTensorToHs g 0 1 (u i - v i))))
  rw [scalarH1ToContinuous_apply_ccTensorToHs, SmoothCcTensor.toSection_sub,
    TensorRSField.scalar0_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((ccToHs_norm_mono g 0 hσ _).trans
      (Finset.single_le_sum (fun j _ => norm_nonneg (ccTensorToHs g 0 σ (u j - v j)))
        (Finset.mem_univ i))) (norm_nonneg _))

private theorem absolute_bound_of_difference {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (σ : ℝ) (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hKU : K ⊆ U) (R C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 σ (u i)‖) ≤ R →
      (∑ i, ‖ccTensorToHs g 0 σ (v i)‖) ≤ R →
      ‖ccTensorToHs g 0 σ
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
        C * ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 σ (u i)‖) ≤ R →
      ‖ccTensorToHs g 0 σ
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))‖ ≤ A := by
  classical
  by_cases hex : ∃ v : ι → SmoothCcTensor g 0 0,
      (∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K) ∧
      (∑ i, ‖ccTensorToHs g 0 σ (v i)‖) ≤ R
  · obtain ⟨v, hv, hnv⟩ := hex
    let B := ‖ccTensorToHs g 0 σ
      (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖
    have hR : 0 ≤ R := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hnv
    refine ⟨C * (2 * R) + B, by positivity, ?_⟩
    intro u hu hnu
    have hsum : ∑ i, ‖ccTensorToHs g 0 σ (u i - v i)‖ ≤ 2 * R := by
      calc
        _ ≤ ∑ i, (‖ccTensorToHs g 0 σ (u i)‖ + ‖ccTensorToHs g 0 σ (v i)‖) := by
          apply Finset.sum_le_sum
          intro i _
          rw [show ccTensorToHs g 0 σ (u i - v i) =
            ccTensorToHs g 0 σ (u i) - ccTensorToHs g 0 σ (v i) from
              (ccToHsLin g 0 σ).map_sub _ _]
          exact norm_sub_le _ _
        _ ≤ 2 * R := by rw [Finset.sum_add_distrib]; linarith
    have hd := (hbound u v hu hv hnu hnv).trans (mul_le_mul_of_nonneg_left hsum hC)
    have h := norm_le_norm_sub_add (ccTensorToHs g 0 σ
      (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))))
      (ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))))
    have heq := (ccToHsLin g 0 σ).map_sub
      (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))
      (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))
    change ccTensorToHs g 0 σ _ =
      ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))) -
      ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))) at heq
    rw [← heq] at h
    exact h.trans (add_le_add hd le_rfl)
  · exact ⟨0, le_rfl, fun u hu hnu => False.elim (hex ⟨u, hu, hnu⟩)⟩

theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i)‖) ≤ R →
      (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (v i)‖) ≤ R →
      ‖ccTensorToHs g 0 ((n : ℝ) + 1)
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
        C * ∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i - v i)‖ := by
  classical
  by_cases hR : 0 ≤ R
  case neg =>
    refine ⟨0, le_rfl, ?_⟩
    intro u v hu hv hnu hnv
    exact False.elim (hR ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hnu))
  case pos =>
    have hnorm {a b : ℝ} (h : a = b) (W : SmoothCcTensor g 0 0) :
        ‖ccTensorToHs g 0 a W‖ = ‖ccTensorToHs g 0 b W‖ :=
      congrArg (fun σ : ℝ => ‖ccTensorToHs g 0 σ W‖) h
    change ∀ ⦃z⦄, z ∈ K → z ∈ U at hKU
    induction n generalizing F with
    | zero =>
        simp_rw [hnorm (show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num)]
        obtain ⟨C, hC, hc⟩ :=
          DifferentialGeometry.Analysis.Spectral.exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
            g F hF hU hK hKU
        let E := ‖scalarH1ToContinuous g‖
        refine ⟨C * (1 + E * R), by positivity, ?_⟩
        intro u v hu hv _ hnv
        let d := ∑ i, ‖ccTensorToHs g 0 1 (u i - v i)‖
        have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have h := hc u v hu hv (E * d) (by positivity)
          (fun x => scalar0_sub_norm_le_sum_hs g le_rfl u v x)
        calc
          _ ≤ C * (d + E * d * ∑ i, ‖ccTensorToHs g 0 1 (v i)‖) := h
          _ ≤ C * (d + E * d * R) := by gcongr
          _ = _ := by ring
    | succ n ih =>
        simp_rw [hnorm (show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 by norm_num)]
        let G (i : ι) (z : ι → ℝ) := fderiv ℝ F z (Pi.single i 1)
        have hG (i : ι) : ContDiffOn ℝ ∞ (G i) U :=
          (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        choose B hB hb using fun i => ih (G i) (hG i)
        choose A hA ha using fun i =>
          absolute_bound_of_difference g ((n : ℝ) + 1) (G i) (hG i) hKU R (B i) (hB i) (hb i)
        let A₀ := ∑ i, A i
        let B₀ := ∑ i, B i
        have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg (fun i _ => hA i)
        have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg (fun i _ => hB i)
        have hAi (i : ι) : A i ≤ A₀ := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
        have hBi (i : ι) : B i ≤ B₀ := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
        obtain ⟨V, hV, hvb⟩ := ih F hF
        obtain ⟨D, hD, hd'⟩ := norm_parameterDerivativeCcTensor_le g (n + 1)
        have hd (W : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g W)‖ ≤
              D * ‖ccTensorToHs g 0 ((n : ℝ) + 1 + 1) W‖ := by
          simpa only [hnorm (show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num),
            hnorm (show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 by norm_num)] using hd' W
        obtain ⟨P, hP, hp'⟩ := scalar_product_sub_hs_bound g (n + 1) (by simp)
        have hp (A B D T : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1)
              (ccOperatorFieldComp g 0 0 0 A B - ccOperatorFieldComp g 0 0 0 D T)‖ ≤
              P * (‖ccTensorToHs g 0 ((n : ℝ) + 1) A‖ *
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (B - T)‖ +
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (A - D)‖ *
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) T‖) := by
          simpa only [hnorm (show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num)] using hp' A B D T
        obtain ⟨H, hH, hh'⟩ := exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative g n
        have hh (W : SmoothCcTensor g 0 0) :
            ‖ccTensorToHs g 0 ((n : ℝ) + 1 + 1) W‖ ≤
              H * (‖ccTensorToHs g 0 (n : ℝ) W‖ +
                ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g W)‖) := by
          rw [hnorm (show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring)]
          exact hh' W
        let Q := P * (A₀ * D + B₀ * D * R)
        have hQ : 0 ≤ Q := by positivity
        refine ⟨H * (V + Q), by positivity, ?_⟩
        intro u v hu hv hnu hnv
        let L₁ := ccToHsLin g 0 ((n : ℝ) + 1)
        let L₂ := ccToHsLin g 0 ((n : ℝ) + 1 + 1)
        let d := ∑ i, ‖L₂ (u i - v i)‖
        have hd₀ : 0 ≤ d := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        have hlo (w : ι → SmoothCcTensor g 0 0) :
            (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (w i)‖) ≤
              ∑ i, ‖L₂ (w i)‖ :=
          Finset.sum_le_sum (fun _ _ => ccToHs_norm_mono g 0 (by linarith) _)
        let Pu := SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))
        let Pv := SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))
        let Gu (i : ι) := SmoothCcTensor.scalarCompOn u (G i) (hG i) (fun x => hKU (hu x))
        let Gv (i : ι) := SmoothCcTensor.scalarCompOn v (G i) (hG i) (fun x => hKU (hv x))
        have habs (i : ι) : ‖L₁ (Gu i)‖ ≤ A₀ :=
          (ha i u hu ((hlo u).trans hnu)).trans (hAi i)
        have hdiff (i : ι) : ‖L₁ (Gu i - Gv i)‖ ≤ B₀ * d :=
          (hb i u v hu hv ((hlo u).trans hnu) ((hlo v).trans hnv)).trans
            (mul_le_mul (hBi i) (hlo (fun j => u j - v j))
              (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hB₀)
        have hprod (i : ι) :
            ‖L₁ (ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
              ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i)))‖ ≤
              P * (A₀ * (D * ‖L₂ (u i - v i)‖) +
                (B₀ * d) * (D * ‖L₂ (v i)‖)) := by
          have h := hp (Gu i) (parameterDerivativeCcTensor g (u i))
            (Gv i) (parameterDerivativeCcTensor g (v i))
          rw [← parameterDerivativeCcTensor_sub] at h
          exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul (habs i) (hd (u i - v i)) (norm_nonneg _) hA₀)
            (mul_le_mul (hdiff i) (hd (v i)) (norm_nonneg _) (mul_nonneg hB₀ hd₀))) hP)
        have hder : ‖L₁ (parameterDerivativeCcTensor g (Pu - Pv))‖ ≤ Q * d := by
          have heq : parameterDerivativeCcTensor g (Pu - Pv) =
              ∑ i, (ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
                ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i))) := by
            rw [parameterDerivativeCcTensor_sub]
            dsimp only [Pu, Pv]
            rw [parameterDerivativeCcTensor_scalarCompOn g u F hF hU,
              parameterDerivativeCcTensor_scalarCompOn g v F hF hU]
            exact (Finset.sum_sub_distrib _ _).symm
          rw [heq, map_sum]
          calc
            _ ≤ ∑ i, ‖L₁ (ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) -
                ccOperatorFieldComp g 0 0 0 (Gv i) (parameterDerivativeCcTensor g (v i)))‖ :=
              norm_sum_le _ _
            _ ≤ ∑ i, P * (A₀ * (D * ‖L₂ (u i - v i)‖) +
                (B₀ * d) * (D * ‖L₂ (v i)‖)) := Finset.sum_le_sum (fun i _ => hprod i)
            _ = P * (A₀ * (D * d) + (B₀ * d) * (D * ∑ i, ‖L₂ (v i)‖)) := by
              simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              rfl
            _ ≤ P * (A₀ * (D * d) + (B₀ * d) * (D * R)) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnv hD)
                  (mul_nonneg hB₀ hd₀))) hP
            _ = Q * d := by dsimp only [Q]; ring
        have hval : ‖ccTensorToHs g 0 (n : ℝ) (Pu - Pv)‖ ≤ V * d :=
          (ccToHs_norm_mono g 0 (by linarith) _).trans
            ((hvb u v hu hv ((hlo u).trans hnu) ((hlo v).trans hnv)).trans
              (mul_le_mul_of_nonneg_left (hlo (fun j => u j - v j)) hV))
        calc
          _ ≤ H * (‖ccTensorToHs g 0 (n : ℝ) (Pu - Pv)‖ +
              ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g (Pu - Pv))‖) := hh _
          _ ≤ H * (V * d + Q * d) := mul_le_mul_of_nonneg_left (add_le_add hval hder) hH
          _ = _ := by change H * (V * d + Q * d) = H * (V + Q) * d; ring

theorem exists_norm_ccTensorToHs_scalarCompOn_h2_sub_le_of_isCompact
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 2 (u i)‖) ≤ R →
      (∑ i, ‖ccTensorToHs g 0 2 (v i)‖) ≤ R →
      ‖ccTensorToHs g 0 2
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
        C * ∑ i, ‖ccTensorToHs g 0 2 (u i - v i)‖ := by
  have hn (W : SmoothCcTensor g 0 0) :
      ‖ccTensorToHs g 0 (((1 : ℕ) : ℝ) + 1) W‖ = ‖ccTensorToHs g 0 2 W‖ :=
    congrArg (fun σ : ℝ => ‖ccTensorToHs g 0 σ W‖) (by norm_num)
  simpa only [hn] using
    exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact g 1 F hF hU hK hKU R


theorem exists_norm_ccTensorToHs_scalarCompOn_add_two_le_of_add_one_bound
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i)‖) ≤ R →
      ‖ccTensorToHs g 0 ((n : ℝ) + 2)
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))‖ ≤
        C * (1 + ∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖) := by
  classical
  have hnorm {a b : ℝ} (h : a = b) (W : SmoothCcTensor g 0 0) :
      ‖ccTensorToHs g 0 a W‖ = ‖ccTensorToHs g 0 b W‖ :=
    congrArg (fun σ : ℝ => ‖ccTensorToHs g 0 σ W‖) h
  have habs (G : (ι → ℝ) → ℝ) (hG : ContDiffOn ℝ ∞ G U) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
        (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
        (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (u i)‖) ≤ R →
        ‖ccTensorToHs g 0 ((n : ℝ) + 1)
          (SmoothCcTensor.scalarCompOn u G hG (fun x => hKU (hu x)))‖ ≤ A := by
    obtain ⟨C, hC, hc⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
      g n G hG hU hK hKU R
    exact absolute_bound_of_difference g ((n : ℝ) + 1) G hG hKU R C hC hc
  obtain ⟨V, hV, hv⟩ := habs F hF
  let G (i : ι) (z : ι → ℝ) := fderiv ℝ F z (Pi.single i 1)
  have hG (i : ι) : ContDiffOn ℝ ∞ (G i) U :=
    (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  choose A hA ha using fun i => habs (G i) (hG i)
  let A₀ := ∑ i, A i
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg (fun i _ => hA i)
  have hAi (i : ι) : A i ≤ A₀ :=
    Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨P, hP, hp⟩ := scalar_product_hs_bound g (n + 1) (by norm_num)
  obtain ⟨D, hD, hd⟩ := norm_parameterDerivativeCcTensor_le g (n + 1)
  obtain ⟨H, hH, hh⟩ := exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative g n
  let Q := P * A₀ * D
  have hQ : 0 ≤ Q := by positivity
  refine ⟨H * (V + Q), by positivity, ?_⟩
  intro u hu hnu
  let Pu := SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))
  let Gu (i : ι) := SmoothCcTensor.scalarCompOn u (G i) (hG i) (fun x => hKU (hu x))
  let L₁ := ccToHsLin g 0 ((n : ℝ) + 1)
  let N := ∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖
  have hN : 0 ≤ N := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hGu (i : ι) : ‖ccTensorToHs g 0 ((n : ℝ) + 1) (Gu i)‖ ≤ A₀ :=
    (ha i u hu hnu).trans (hAi i)
  have hDu (i : ι) :
      ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g (u i))‖ ≤
        D * ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖ := by
    simpa only [hnorm (by norm_num : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1),
      hnorm (by norm_num; ring : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2)] using hd (u i)
  have hprod (i : ι) :
      ‖L₁ (ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)))‖ ≤
        Q * ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖ := by
    have h := hp (Gu i) (parameterDerivativeCcTensor g (u i))
    simp_rw [hnorm (by norm_num : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1)] at h
    change ‖L₁ _‖ ≤ P * ‖ccTensorToHs g 0 ((n : ℝ) + 1) (Gu i)‖ *
      ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g (u i))‖ at h
    calc
      _ ≤ P * ‖ccTensorToHs g 0 ((n : ℝ) + 1) (Gu i)‖ *
          ‖ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g (u i))‖ := h
      _ ≤ P * A₀ * (D * ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hGu i) hP) (hDu i)
          (norm_nonneg _) (mul_nonneg hP hA₀)
      _ = Q * ‖ccTensorToHs g 0 ((n : ℝ) + 2) (u i)‖ := by dsimp only [Q]; ring
  have hder : ‖L₁ (parameterDerivativeCcTensor g Pu)‖ ≤ Q * N := by
    have heq : parameterDerivativeCcTensor g Pu =
        ∑ i, ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) :=
      parameterDerivativeCcTensor_scalarCompOn g u F hF hU (fun x => hKU (hu x))
    rw [heq, map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hprod i)).trans_eq
      (Finset.mul_sum _ _ _).symm)
  have hval : ‖ccTensorToHs g 0 (n : ℝ) Pu‖ ≤ V :=
    (ccToHs_norm_mono g 0 (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) Pu).trans (hv u hu hnu)
  have hgraph : ‖ccTensorToHs g 0 ((n : ℝ) + 2) Pu‖ ≤
      H * (‖ccTensorToHs g 0 (n : ℝ) Pu‖ + ‖L₁ (parameterDerivativeCcTensor g Pu)‖) := by
    exact hh Pu
  calc
    _ ≤ H * (‖ccTensorToHs g 0 (n : ℝ) Pu‖ + ‖L₁ (parameterDerivativeCcTensor g Pu)‖) := hgraph
    _ ≤ H * (V + Q * N) := mul_le_mul_of_nonneg_left (add_le_add hval hder) hH
    _ ≤ H * ((V + Q) * (1 + N)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      nlinarith [mul_nonneg hV hN]
    _ = (H * (V + Q)) * (1 + N) := by ring


theorem exists_norm_ccTensorToHs_scalarCompOn_h2_le_of_h1_bound
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
      (∑ i, ‖ccTensorToHs g 0 1 (u i)‖) ≤ R →
      ‖ccTensorToHs g 0 2
        (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)))‖ ≤
        C * (1 + ∑ i, ‖ccTensorToHs g 0 2 (u i)‖) := by
  classical
  have hnorm {a b : ℝ} (h : a = b) (W : SmoothCcTensor g 0 0) :
      ‖ccTensorToHs g 0 a W‖ = ‖ccTensorToHs g 0 b W‖ :=
    congrArg (fun σ : ℝ => ‖ccTensorToHs g 0 σ W‖) h
  have habs (G : (ι → ℝ) → ℝ) (hG : ContDiffOn ℝ ∞ G U) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ι → SmoothCcTensor g 0 0)
        (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K),
        (∑ i, ‖ccTensorToHs g 0 1 (u i)‖) ≤ R →
        ‖ccTensorToHs g 0 1
          (SmoothCcTensor.scalarCompOn u G hG (fun x => hKU (hu x)))‖ ≤ A := by
    obtain ⟨C, hC, hc⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
      g 0 G hG hU hK hKU R
    simp_rw [hnorm (by norm_num : ((0 : ℕ) : ℝ) + 1 = 1)] at hc
    exact absolute_bound_of_difference g 1 G hG hKU R C hC hc
  obtain ⟨V, hV, hv⟩ := habs F hF
  let G (i : ι) (z : ι → ℝ) := fderiv ℝ F z (Pi.single i 1)
  have hG (i : ι) : ContDiffOn ℝ ∞ (G i) U :=
    (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  choose A hA ha using fun i => habs (G i) (hG i)
  let A₀ := ∑ i, A i
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg (fun i _ => hA i)
  have hAi (i : ι) : A i ≤ A₀ :=
    Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨P, hP, hp⟩ := scalar_product_hs_bound g 1 (by norm_num)
  obtain ⟨D, hD, hd⟩ := norm_parameterDerivativeCcTensor_le g 1
  obtain ⟨H, hH, hh⟩ := exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative g 0
  let Q := P * A₀ * D
  have hQ : 0 ≤ Q := by positivity
  refine ⟨H * (V + Q), by positivity, ?_⟩
  intro u hu hnu
  let Pu := SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x))
  let Gu (i : ι) := SmoothCcTensor.scalarCompOn u (G i) (hG i) (fun x => hKU (hu x))
  let L₁ := ccToHsLin g 0 1
  let N := ∑ i, ‖ccTensorToHs g 0 2 (u i)‖
  have hN : 0 ≤ N := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hGu (i : ι) : ‖ccTensorToHs g 0 1 (Gu i)‖ ≤ A₀ :=
    (ha i u hu hnu).trans (hAi i)
  have hDu (i : ι) :
      ‖ccTensorToHs g 0 1 (parameterDerivativeCcTensor g (u i))‖ ≤
        D * ‖ccTensorToHs g 0 2 (u i)‖ := by
    simpa only [hnorm (by norm_num : ((1 : ℕ) : ℝ) = 1),
      hnorm (by norm_num : ((1 : ℕ) : ℝ) + 1 = 2)] using hd (u i)
  have hprod (i : ι) :
      ‖L₁ (ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)))‖ ≤
        Q * ‖ccTensorToHs g 0 2 (u i)‖ := by
    have h := hp (Gu i) (parameterDerivativeCcTensor g (u i))
    simp_rw [hnorm (by norm_num : ((1 : ℕ) : ℝ) = 1)] at h
    change ‖L₁ _‖ ≤ P * ‖ccTensorToHs g 0 1 (Gu i)‖ *
      ‖ccTensorToHs g 0 1 (parameterDerivativeCcTensor g (u i))‖ at h
    calc
      _ ≤ P * ‖ccTensorToHs g 0 1 (Gu i)‖ *
          ‖ccTensorToHs g 0 1 (parameterDerivativeCcTensor g (u i))‖ := h
      _ ≤ P * A₀ * (D * ‖ccTensorToHs g 0 2 (u i)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hGu i) hP) (hDu i)
          (norm_nonneg _) (mul_nonneg hP hA₀)
      _ = Q * ‖ccTensorToHs g 0 2 (u i)‖ := by dsimp only [Q]; ring
  have hder : ‖L₁ (parameterDerivativeCcTensor g Pu)‖ ≤ Q * N := by
    have heq : parameterDerivativeCcTensor g Pu =
        ∑ i, ccOperatorFieldComp g 0 0 0 (Gu i) (parameterDerivativeCcTensor g (u i)) :=
      parameterDerivativeCcTensor_scalarCompOn g u F hF hU (fun x => hKU (hu x))
    rw [heq, map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hprod i)).trans_eq
      (Finset.mul_sum _ _ _).symm)
  have hval : ‖ccTensorToHs g 0 0 Pu‖ ≤ V :=
    (ccToHs_norm_mono g 0 (by norm_num : (0 : ℝ) ≤ 1) Pu).trans (hv u hu hnu)
  have hgraph : ‖ccTensorToHs g 0 2 Pu‖ ≤
      H * (‖ccTensorToHs g 0 0 Pu‖ + ‖L₁ (parameterDerivativeCcTensor g Pu)‖) := by
    simpa only [hnorm (by norm_num : ((0 : ℕ) : ℝ) + 2 = 2),
      hnorm (by norm_num : ((0 : ℕ) : ℝ) = 0),
      hnorm (by norm_num : ((0 : ℕ) : ℝ) + 1 = 1), L₁, ccToHsLin_apply] using hh Pu
  calc
    _ ≤ H * (‖ccTensorToHs g 0 0 Pu‖ + ‖L₁ (parameterDerivativeCcTensor g Pu)‖) := hgraph
    _ ≤ H * (V + Q * N) := mul_le_mul_of_nonneg_left (add_le_add hval hder) hH
    _ ≤ H * ((V + Q) * (1 + N)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      nlinarith [mul_nonneg hV hN]
    _ = (H * (V + Q)) * (1 + N) := by ring

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLocalComposition.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff BigOperators NNReal ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (c0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) (r : ℝ)
    (hRange : ∀ S : ι → SmoothCcTensor g 0 0,
      WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) ∈ Metric.ball c0 r →
      ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : ι → SmoothCcTensor g 0 0)
      (hS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) ∈ Metric.ball c0 r)
      (hT : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i)) ∈ Metric.ball c0 r),
      ‖ccTensorToHs g 0 ((k : ℝ) + 1)
        (SmoothCcTensor.scalarCompOn S F hF (fun x => hKU (hRange S hS x)) -
          SmoothCcTensor.scalarCompOn T F hF (fun x => hKU (hRange T hT x)))‖ ≤
        C * ‖WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) -
          WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i))‖ := by
  let n : ℝ := Fintype.card ι
  let R := max 0 (‖c0‖ + r)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
    g k F hF hU hK hKU (n * R)
  refine ⟨C * n, mul_nonneg hC hn, ?_⟩
  intro S T hS hT
  let eS := WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))
  let eT := WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (T i))
  have hsum (W : ι → SmoothCcTensor g 0 0)
      (hW : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (W i)) ∈ Metric.ball c0 r) :
      (∑ i, ‖ccTensorToHs g 0 ((k : ℝ) + 1) (W i)‖) ≤ n * R := by
    have hw : ‖WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (W i))‖ ≤ R :=
      (norm_lt_of_mem_ball hW).le.trans (le_max_right _ _)
    calc
      _ ≤ ∑ _i : ι, R := Finset.sum_le_sum
        (fun i _ => (PiLp.norm_apply_le _ i).trans hw)
      _ = _ := by simp [n]
  have hd : (∑ i, ‖ccTensorToHs g 0 ((k : ℝ) + 1) (S i - T i)‖) ≤ n * ‖eS - eT‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖eS - eT‖ := by
        apply Finset.sum_le_sum
        intro i _
        change ‖ccToHsLin g 0 ((k : ℝ) + 1) (S i - T i)‖ ≤ _
        rw [map_sub]
        exact PiLp.norm_apply_le (eS - eT) i
      _ = _ := by simp [n]
  exact (hbound S T (hRange S hS) (hRange T hT) (hsum S hS) (hsum T hT)).trans
    ((mul_le_mul_of_nonneg_left hd hC).trans_eq (mul_assoc _ _ _).symm)

private theorem exists_scalar_composition_on_ball_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) {σ : ℝ} (hσ : σ = (k : ℝ) + 1)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 σ))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)) u0)) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → TensorHs g 0 0 σ,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 σ (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => ccTensorToHs g 0 σ (S i)), hS⟩ =
            ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  subst σ
  intro J P
  let A := (scalarH1PiToContinuous g).comp P
  let B := (scalarH1ToContinuous g).comp J
  have ha (S : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      A (WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))) x =
        fun i => TensorRSField.scalar0 (S i).toSection x := by
    ext i
    change scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (ccTensorToHs g 0 ((k : ℝ) + 1) (S i))) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  have hb (S : SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      B (ccTensorToHs g 0 ((k : ℝ) + 1) S) x = TensorRSField.scalar0 S.toSection x := by
    change scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1) (ccTensorToHs g 0 ((k : ℝ) + 1) S)) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  obtain ⟨K, hK, hKU, hball⟩ := A.continuous.continuousAt.exists_isCompact_range_subset hU hu0
  obtain ⟨r, hr, hrange⟩ := Metric.eventually_nhds_iff.mp hball
  let e : (ι → SmoothCcTensor g 0 0) → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)) :=
    fun S => WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i))
  let D := Metric.ball u0 r
  have hRange (S : ι → SmoothCcTensor g 0 0) (hS : e S ∈ D) :
      ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ K := by
    intro x
    rw [← ha]
    exact hrange hS (mem_range_self x)
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_scalarCompOn_sub_le_on_ball
    g k F hF hU hK hKU u0 r hRange
  let f : (e ⁻¹' D) → TensorHs g 0 0 ((k : ℝ) + 1) := fun S =>
    ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S.1 F hF
      (fun x => hKU (hRange S.1 S.2 x)))
  have hf (S T : e ⁻¹' D) : ‖f S - f T‖ ≤ C * ‖e S.1 - e T.1‖ := by
    have hh := hbound S.1 T.1 S.2 T.2
    change ‖ccToHsLin g 0 ((k : ℝ) + 1) _‖ ≤ _ at hh
    rw [map_sub] at hh
    exact hh
  have he : DenseRange e := denseRange_ccTensorToHs_piLp g 0 (by positivity) 2
  have heD : DenseRange (D.restrictPreimage e) := he.restrictPreimage_of_isOpen Metric.isOpen_ball
  have hfe (S T : e ⁻¹' D) :
      edist (f S) (f T) ≤ ENNReal.ofReal C * edist (D.restrictPreimage e S) (D.restrictPreimage e T) := by
    have hh := ENNReal.ofReal_le_ofReal (hf S T)
    simpa [edist_dist, Subtype.dist_eq, dist_eq_norm, ENNReal.ofReal_mul hC] using hh
  obtain ⟨N, hN, hNe⟩ := heD.exists_lipschitz_extension f hfe
  refine ⟨r, hr, Real.toNNReal C, N, hN, fun u hu => (hrange hu).trans hKU, ?_, ?_⟩
  · intro u x
    have hleft : Continuous (fun v : D => B (N v) x) :=
      ((ContinuousMap.evalCLM ℝ x).comp B).continuous.comp hN.continuous
    have hright : Continuous (fun v : D => F (A v x)) := by
      apply hF.continuousOn.comp_continuous
      · exact ((ContinuousMap.evalCLM ℝ x).comp A).continuous.comp continuous_subtype_val
      · intro v
        exact hKU (hrange v.2 (mem_range_self x))
    change B (N u) x = F (A u x)
    refine heD.induction_on u (isClosed_eq hleft hright) ?_
    intro S
    rw [hNe]
    change B (ccTensorToHs g 0 ((k : ℝ) + 1) _) x = F (A (e S.1) x)
    rw [hb, SmoothCcTensor.scalar0_scalarCompOn, ha]
  · intro S hS hSU
    exact hNe ⟨S, hS⟩

theorem exists_scalarHs_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)) u0)) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → TensorHs g 0 0 ((k : ℝ) + 1),
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((k : ℝ) + 1) (S i)), hS⟩ =
            ccTensorToHs g 0 ((k : ℝ) + 1) (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  exact exists_scalar_composition_on_ball_of_order g k rfl F hF hU u0 hu0

theorem exists_scalarH2_composition_on_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 2))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ 2)) u0)) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0,
      ∃ N : Metric.ball u0 r → TensorHs g 0 0 2,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 2 (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => ccTensorToHs g 0 2 (S i)), hS⟩ =
            ccTensorToHs g 0 2 (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  exact exists_scalar_composition_on_ball_of_order g 1 (by norm_num : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1)
    F hF hU u0 hu0

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLocalComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleContinuousComposition.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_continuousOn_scalar_composition_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {σ : ℝ} (hσ : σ = (k : ℝ) + 1)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    {X : Type*} [TopologicalSpace X] {s : Set X}
    (u : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 σ))
    (hu : ContinuousOn u s) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ t ∈ s, range (scalarH1PiToContinuous g (P (u t))) ⊆ U) →
    ∃ v : X → TensorHs g 0 0 σ, ContinuousOn v s ∧
      ∀ t ∈ s, ∀ x, scalarH1ToContinuous g (J (v t)) x =
        F (scalarH1PiToContinuous g (P (u t)) x) := by
  classical
  subst σ
  intro J P hRange
  have hex (t : X) : ∃ v : TensorHs g 0 0 ((k : ℝ) + 1),
      t ∈ s → ∀ x, scalarH1ToContinuous g (J v) x =
        F (scalarH1PiToContinuous g (P (u t)) x) := by
    by_cases ht : t ∈ s
    · obtain ⟨r, hr, C, N, _, _, hEval, _⟩ :=
        exists_scalarHs_composition_on_ball g k F hF hU (u t) (hRange t ht)
      exact ⟨N ⟨u t, Metric.mem_ball_self hr⟩, fun _ => hEval _⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose v hv using hex
  refine ⟨v, ?_, hv⟩
  intro t ht
  obtain ⟨r, hr, C, N, hN, _, hEval, _⟩ :=
    exists_scalarHs_composition_on_ball g k F hF hU (u t) (hRange t ht)
  let f : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)) →
      TensorHs g 0 0 ((k : ℝ) + 1) := fun w =>
    if hw : w ∈ Metric.ball (u t) r then N ⟨w, hw⟩ else 0
  have hf : ContinuousOn f (Metric.ball (u t) r) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (Metric.ball (u t) r).domRestrict f = N := by
      funext w
      change (if hw : (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) ∈
        Metric.ball (u t) r then N ⟨w, hw⟩ else 0) = N w
      rw [dite_eq_left w.property]
    rw [heq]
    exact hN.continuous
  have hm : u ⁻¹' Metric.ball (u t) r ∈ 𝓝[s] t :=
    (hu t ht).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hr)
  have hc := (hf (u t) (Metric.mem_ball_self hr)).comp_of_preimage_mem_nhdsWithin
    (hu t ht) hm
  apply hc.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin, hm] with z hz hball
  change u z ∈ Metric.ball (u t) r at hball
  change v z = f (u z)
  change v z = if hw : u z ∈ Metric.ball (u t) r then N ⟨u z, hw⟩ else 0
  rw [dite_eq_left hball]
  apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
  apply scalarH1ToContinuous_injective g
  exact ContinuousMap.ext (fun x => (hv z hz x).trans (hEval ⟨u z, hball⟩ x).symm)


theorem exists_continuousOn_scalarHs_composition
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    {X : Type*} [TopologicalSpace X] {s : Set X}
    (u : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (hu : ContinuousOn u s) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ t ∈ s, range (scalarH1PiToContinuous g (P (u t))) ⊆ U) →
    ∃ v : X → TensorHs g 0 0 ((k : ℝ) + 1), ContinuousOn v s ∧
      ∀ t ∈ s, ∀ x, scalarH1ToContinuous g (J (v t)) x =
        F (scalarH1PiToContinuous g (P (u t)) x) := by
  exact exists_continuousOn_scalar_composition_of_order g k rfl F hF hU u hu

theorem exists_continuousOn_scalarH2_composition
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    {X : Type*} [TopologicalSpace X] {s : Set X}
    (u : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 2))
    (hu : ContinuousOn u s) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ t ∈ s, range (scalarH1PiToContinuous g (P (u t))) ⊆ U) →
    ∃ v : X → TensorHs g 0 0 2, ContinuousOn v s ∧
      ∀ t ∈ s, ∀ x, scalarH1ToContinuous g (J (v t)) x =
        F (scalarH1PiToContinuous g (P (u t)) x) := by
  exact exists_continuousOn_scalar_composition_of_order g 1 (by norm_num) F hF hU u hu

theorem tendsto_scalarHs_composition
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    {X : Type*} {l : Filter X}
    (u : X → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (v : X → TensorHs g 0 0 ((k : ℝ) + 1)) (v0 : TensorHs g 0 0 ((k : ℝ) + 1))
    (hu : Tendsto u l (𝓝 u0)) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    range (scalarH1PiToContinuous g (P u0)) ⊆ U →
    (∀ᶠ z in l, ∀ x, scalarH1ToContinuous g (J (v z)) x =
      F (scalarH1PiToContinuous g (P (u z)) x)) →
    (∀ x, scalarH1ToContinuous g (J v0) x =
      F (scalarH1PiToContinuous g (P u0) x)) →
    Tendsto v l (𝓝 v0) := by
  classical
  intro J P hRange hEval hEval0
  obtain ⟨r, hr, C, N, hN, _, hNeval, _⟩ :=
    exists_scalarHs_composition_on_ball g k F hF hU u0 hRange
  let f : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)) →
      TensorHs g 0 0 ((k : ℝ) + 1) := fun w =>
    if hw : w ∈ Metric.ball u0 r then N ⟨w, hw⟩ else 0
  have hf : ContinuousOn f (Metric.ball u0 r) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (Metric.ball u0 r).domRestrict f = N := by
      funext w
      change (if hw : (w : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))) ∈
        Metric.ball u0 r then N ⟨w, hw⟩ else 0) = N w
      rw [dite_eq_left w.property]
    rw [heq]
    exact hN.continuous
  have hfc : ContinuousAt f u0 :=
    (hf u0 (Metric.mem_ball_self hr)).continuousAt (Metric.ball_mem_nhds u0 hr)
  have hfu : Tendsto (fun z => f (u z)) l (𝓝 (f u0)) := hfc.tendsto.comp hu
  have heq0 : f u0 = v0 := by
    change (if hw : u0 ∈ Metric.ball u0 r then N ⟨u0, hw⟩ else 0) = v0
    rw [dite_eq_left (Metric.mem_ball_self hr)]
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    apply scalarH1ToContinuous_injective g
    exact ContinuousMap.ext (fun x =>
      (hNeval ⟨u0, Metric.mem_ball_self hr⟩ x).trans (hEval0 x).symm)
  rw [heq0] at hfu
  apply hfu.congr'
  filter_upwards [hu.eventually (Metric.ball_mem_nhds u0 hr), hEval] with z hz hez
  change u z ∈ Metric.ball u0 r at hz
  change (if hw : u z ∈ Metric.ball u0 r then N ⟨u z, hw⟩ else 0) = v z
  rw [dite_eq_left hz]
  apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
    (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
  apply scalarH1ToContinuous_injective g
  exact ContinuousMap.ext (fun x => (hNeval ⟨u z, hz⟩ x).trans (hez x).symm)

end AddCircle

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem tendstoUniformlyOn_scalarHs_composition_of_isCompact_image
    {ι X A : Type*} [Fintype ι] {l : Filter X} {s : Set A}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u : X → A → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (u₀ : A → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (v : X → A → TensorHs g 0 0 ((k : ℝ) + 1))
    (v₀ : A → TensorHs g 0 0 ((k : ℝ) + 1))
    (hK : IsCompact (u₀ '' s))
    (hu : TendstoUniformlyOn u u₀ l s) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ t ∈ s, range (scalarH1PiToContinuous g (P (u₀ t))) ⊆ U) →
    (∀ᶠ x in l, ∀ t ∈ s, ∀ z, scalarH1ToContinuous g (J (v x t)) z =
      F (scalarH1PiToContinuous g (P (u x t)) z)) →
    (∀ t ∈ s, ∀ z, scalarH1ToContinuous g (J (v₀ t)) z =
      F (scalarH1PiToContinuous g (P (u₀ t)) z)) →
    TendstoUniformlyOn v v₀ l s := by
  classical
  intro J P hRange hEval hEval₀
  let E := PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1))
  let H := TensorHs g 0 0 ((k : ℝ) + 1)
  let Rel : E → H → Prop := fun w y =>
    ∀ z, scalarH1ToContinuous g (J y) z = F (scalarH1PiToContinuous g (P w) z)
  let N : E → H := fun w => if hw : ∃ y, Rel w y then Classical.choose hw else 0
  have hN_eq (w : E) (y : H) (hy : Rel w y) : N w = y := by
    have hex : ∃ y, Rel w y := ⟨y, hy⟩
    change (if hw : ∃ y, Rel w y then Classical.choose hw else 0) = y
    rw [dite_eq_left hex]
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    apply scalarH1ToContinuous_injective g
    exact ContinuousMap.ext (fun z => (Classical.choose_spec hex z).trans (hy z).symm)
  have hN_eval (w : E) (hw : range (scalarH1PiToContinuous g (P w)) ⊆ U) :
      Rel w (N w) := by
    obtain ⟨r, hr, C, M, _, _, hM, _⟩ :=
      exists_scalarHs_composition_on_ball g k F hF hU w hw
    have hMw : Rel w (M ⟨w, Metric.mem_ball_self hr⟩) := hM _
    rw [hN_eq w _ hMw]
    exact hMw
  have hN_cont (w : E) (hw : range (scalarH1PiToContinuous g (P w)) ⊆ U) :
      ContinuousAt N w := by
    obtain ⟨r, hr, C, M, _, _, hM, _⟩ :=
      exists_scalarHs_composition_on_ball g k F hF hU w hw
    change Tendsto N (𝓝 w) (𝓝 (N w))
    apply tendsto_scalarHs_composition g k F hF hU id w N (N w) tendsto_id hw
      _ (hN_eval w hw)
    filter_upwards [Metric.ball_mem_nhds w hr] with w' hw'
    have hMw : Rel w' (M ⟨w', hw'⟩) := hM _
    rw [hN_eq w' _ hMw]
    exact hMw
  intro V hV
  have hUV := hK.uniformContinuousAt_of_continuousAt N
    (by
      rintro w ⟨t, ht, rfl⟩
      exact hN_cont (u₀ t) (hRange t ht)) hV
  filter_upwards [hu _ hUV, hEval] with x hx hEx t ht
  have hpair := hx t ht (mem_image_of_mem u₀ ht)
  rw [hN_eq (u₀ t) (v₀ t) (hEval₀ t ht), hN_eq (u x t) (v x t) (hEx t ht)] at hpair
  exact hpair

end AddCircle
end
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleContinuousComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Separable.lean ======
section


open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

instance instSeparableSpace (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TopologicalSpace.SeparableSpace (TensorHs g r s σ) := by
  let : Countable (TensorSpectral.TensorNonzeroResolventEigenvalue g r s) :=
    TensorSpectral.TensorNonzeroResolventEigenvalue.countable_ofCompact g r s
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)
  let : Countable (TensorEigenIdx g r s) := inferInstance
  let b : HilbertBasis (TensorEigenIdx g r s) ℝ (TensorHs g r s σ) :=
    HilbertBasis.ofRepr (rescaleEquivL2 (g := g) (r := r) (s := s) (σ := σ))
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set (TensorHs g r s σ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  exact hd.isSeparable_iff.mp (Set.countable_range b).isSeparable.span

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Separable.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTameComposition.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff BigOperators Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem exists_scalarHs_composition_on_ball_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ) {σ : ℝ} (hσ : σ = (k : ℝ) + 1)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 σ))
    (hu0 : range (scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)) u0)) ⊆ U) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ r : ℝ, 0 < r ∧ ∃ C : NNReal,
      ∃ N : Metric.ball u0 r → TensorHs g 0 0 σ,
        LipschitzWith C N ∧
        (∀ u ∈ Metric.ball u0 r, range (scalarH1PiToContinuous g (P u)) ⊆ U) ∧
        (∀ u x, scalarH1ToContinuous g (J (N u)) x =
          F (scalarH1PiToContinuous g (P u) x)) ∧
        ∀ (S : ι → SmoothCcTensor g 0 0)
          (hS : WithLp.toLp 2 (fun i => ccTensorToHs g 0 σ (S i)) ∈ Metric.ball u0 r)
          (hSU : ∀ x, (fun i => TensorRSField.scalar0 (S i).toSection x) ∈ U),
          N ⟨WithLp.toLp 2 (fun i => ccTensorToHs g 0 σ (S i)), hS⟩ =
            ccTensorToHs g 0 σ (SmoothCcTensor.scalarCompOn S F hF hSU) := by
  subst σ
  exact exists_scalarHs_composition_on_ball g k F hF hU u0 hu0

theorem exists_scalarHs_composition_bound_of_lower_order_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)),
      range (scalarH1PiToContinuous g (P u)) ⊆ K →
      (∑ i, ‖L (u i)‖) ≤ R →
      ∃ v : TensorHs g 0 0 ((n : ℝ) + 2),
        ‖v‖ ≤ C * (1 + ∑ i, ‖u i‖) ∧
        ∀ x, scalarH1ToContinuous g (J v) x =
          F (scalarH1PiToContinuous g (P u) x) := by
  classical
  intro J P L
  obtain ⟨K₁, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨C, hC, hc⟩ := exists_norm_ccTensorToHs_scalarCompOn_add_two_le_of_add_one_bound
    g n F hF hU hL hLU (R + 1)
  refine ⟨C, hC, ?_⟩
  intro u hu hnu
  let A := (scalarH1PiToContinuous g).comp P
  have huU : range (A u) ⊆ U := hu.trans hKU
  obtain ⟨r, hr, Cn, N, hN, _, hEval, hSmooth⟩ :=
    exists_scalarHs_composition_on_ball_of_order g (n + 1)
      (by push_cast; ring : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1) F hF hU u huU
  have hlow : Continuous (fun w : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)) =>
      ∑ i, ‖L (w i)‖) := by fun_prop
  have hnearNorm : ∀ᶠ w in 𝓝 u, (∑ i, ‖L (w i)‖) < R + 1 :=
    hlow.continuousAt.eventually (Iio_mem_nhds (by linarith))
  have hnearRange : ∀ᶠ w in 𝓝 u, range (A w) ⊆ interior K₁ :=
    A.continuous.continuousAt.eventually
      (ContinuousMap.eventually_range_subset isOpen_interior (hu.trans hKL))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hnearNorm.and hnearRange)
  let d := min r δ
  have hd : 0 < d := lt_min hr hδ
  let D := Metric.ball u d
  let incl : D → Metric.ball u r := fun w =>
    ⟨w.1, Metric.ball_subset_ball (min_le_left r δ) w.2⟩
  have hIncl : Continuous incl := by fun_prop
  let e : (ι → SmoothCcTensor g 0 0) → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)) :=
    fun S => WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((n : ℝ) + 2) (S i))
  have he : DenseRange e := denseRange_ccTensorToHs_piLp g 0 (by positivity) 2
  have heD : DenseRange (D.restrictPreimage e) :=
    he.restrictPreimage_of_isOpen Metric.isOpen_ball
  have heval (S : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      A (e S) x = fun i => TensorRSField.scalar0 (S i).toSection x := by
    ext i
    change scalarH1ToContinuous g (J (ccTensorToHs g 0 ((n : ℝ) + 2) (S i))) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  have hbound (w : D) : ‖N (incl w)‖ ≤ C * (1 + ∑ i, ‖w.1 i‖) := by
    refine heD.induction_on w (isClosed_le
      (hN.continuous.comp hIncl).norm (by fun_prop)) ?_
    intro S
    have hSδ : e S.1 ∈ Metric.ball u δ :=
      Metric.ball_subset_ball (min_le_right r δ) S.2
    have hSn := hnear hSδ
    have hSL : ∀ x, (fun i => TensorRSField.scalar0 (S.1 i).toSection x) ∈ K₁ := by
      intro x
      rw [← heval]
      exact interior_subset (hSn.2 (mem_range_self x))
    have hSU : ∀ x, (fun i => TensorRSField.scalar0 (S.1 i).toSection x) ∈ U :=
      fun x => hLU (hSL x)
    have hlowS : (∑ i, ‖ccTensorToHs g 0 ((n : ℝ) + 1) (S.1 i)‖) ≤ R + 1 := by
      simpa only [e, L, WithLp.ofLp_toLp, tensorHsInclusion_ccTensorToHs] using hSn.1.le
    have hNS : N (incl (D.restrictPreimage e S)) =
        ccTensorToHs g 0 ((n : ℝ) + 2) (SmoothCcTensor.scalarCompOn S.1 F hF hSU) :=
      hSmooth S.1 _ hSU
    rw [hNS]
    exact hc S.1 hSL hlowS
  let uD : D := ⟨u, Metric.mem_ball_self hd⟩
  exact ⟨N (incl uD), hbound uD, fun x => hEval (incl uD) x⟩


theorem exists_scalarH2_composition_bound_of_h1_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PiLp 2 (fun _ : ι => TensorHs g 0 0 2),
      range (scalarH1PiToContinuous g (P u)) ⊆ K →
      (∑ i, ‖J (u i)‖) ≤ R →
      ∃ v : TensorHs g 0 0 2,
        ‖v‖ ≤ C * (1 + ∑ i, ‖u i‖) ∧
        ∀ x, scalarH1ToContinuous g (J v) x =
          F (scalarH1PiToContinuous g (P u) x) := by
  classical
  intro J P
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨C, hC, hc⟩ := exists_norm_ccTensorToHs_scalarCompOn_h2_le_of_h1_bound
    g F hF hU hL hLU (R + 1)
  refine ⟨C, hC, ?_⟩
  intro u hu hnu
  let A := (scalarH1PiToContinuous g).comp P
  have huU : range (A u) ⊆ U := hu.trans hKU
  obtain ⟨r, hr, Cn, N, hN, _, hEval, hSmooth⟩ :=
    exists_scalarH2_composition_on_ball g F hF hU u huU
  have hlow : Continuous (fun w : PiLp 2 (fun _ : ι => TensorHs g 0 0 2) =>
      ∑ i, ‖J (w i)‖) := by fun_prop
  have hnearNorm : ∀ᶠ w in 𝓝 u, (∑ i, ‖J (w i)‖) < R + 1 :=
    hlow.continuousAt.eventually (Iio_mem_nhds (by linarith))
  have hnearRange : ∀ᶠ w in 𝓝 u, range (A w) ⊆ interior L :=
    A.continuous.continuousAt.eventually
      (ContinuousMap.eventually_range_subset isOpen_interior (hu.trans hKL))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hnearNorm.and hnearRange)
  let d := min r δ
  have hd : 0 < d := lt_min hr hδ
  let D := Metric.ball u d
  let incl : D → Metric.ball u r := fun w =>
    ⟨w.1, Metric.ball_subset_ball (min_le_left r δ) w.2⟩
  have hIncl : Continuous incl := by fun_prop
  let e : (ι → SmoothCcTensor g 0 0) → PiLp 2 (fun _ : ι => TensorHs g 0 0 2) :=
    fun S => WithLp.toLp 2 (fun i => ccTensorToHs g 0 2 (S i))
  have he : DenseRange e := denseRange_ccTensorToHs_piLp g 0 (by norm_num) 2
  have heD : DenseRange (D.restrictPreimage e) :=
    he.restrictPreimage_of_isOpen Metric.isOpen_ball
  have heval (S : ι → SmoothCcTensor g 0 0) (x : AddCircle (1 : ℝ)) :
      A (e S) x = fun i => TensorRSField.scalar0 (S i).toSection x := by
    ext i
    change scalarH1ToContinuous g (J (ccTensorToHs g 0 2 (S i))) x = _
    rw [tensorHsInclusion_ccTensorToHs, scalarH1ToContinuous_apply_ccTensorToHs]
  have hbound (w : D) : ‖N (incl w)‖ ≤ C * (1 + ∑ i, ‖w.1 i‖) := by
    refine heD.induction_on w (isClosed_le
      (hN.continuous.comp hIncl).norm (by fun_prop)) ?_
    intro S
    have hSδ : e S.1 ∈ Metric.ball u δ :=
      Metric.ball_subset_ball (min_le_right r δ) S.2
    have hSn := hnear hSδ
    have hSL : ∀ x, (fun i => TensorRSField.scalar0 (S.1 i).toSection x) ∈ L := by
      intro x
      rw [← heval]
      exact interior_subset (hSn.2 (mem_range_self x))
    have hSU : ∀ x, (fun i => TensorRSField.scalar0 (S.1 i).toSection x) ∈ U :=
      fun x => hLU (hSL x)
    have hlowS : (∑ i, ‖ccTensorToHs g 0 1 (S.1 i)‖) ≤ R + 1 := by
      simpa only [e, J, WithLp.ofLp_toLp, tensorHsInclusion_ccTensorToHs] using hSn.1.le
    have hNS : N (incl (D.restrictPreimage e S)) =
        ccTensorToHs g 0 2 (SmoothCcTensor.scalarCompOn S.1 F hF hSU) :=
      hSmooth S.1 _ hSU
    rw [hNS]
    exact hc S.1 hSL hlowS
  let uD : D := ⟨u, Metric.mem_ball_self hd⟩
  exact ⟨N (incl uD), hbound uD, fun x => hEval (incl uD) x⟩

theorem exists_lp_scalarH2_composition_of_h1_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {p : ℝ≥0∞} {u : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 2)}
    (hu : MemLp u p μ) {a : Ω → TensorHs g 0 0 1}
    (ha : AEStronglyMeasurable a μ) {R : ℝ} :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u t))) ⊆ K) →
    (∀ᵐ t ∂μ, (∑ i, ‖J (u t i)‖) ≤ R) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (a t) x =
      F (scalarH1PiToContinuous g (P (u t)) x)) →
    ∃ v : Lp (TensorHs g 0 0 2) p μ, (fun t => J (v t)) =ᵐ[μ] a := by
  classical
  intro J P hRange hBound hEval
  obtain ⟨C, hC, hc⟩ := exists_scalarH2_composition_bound_of_h1_bound
    g F hF hU hK hKU R
  let b : Ω → ℝ := fun t => C * (1 + (Fintype.card ι : ℝ) * ‖u t‖)
  have hb : MemLp b p μ := by
    have h := ((memLp_const (1 : ℝ)).add
      (hu.norm.const_mul (Fintype.card ι : ℝ))).const_mul C
    exact h
  have hLift : ∀ᵐ t ∂μ, ∃ v : TensorHs g 0 0 2, J v = a t ∧ ‖v‖ ≤ b t := by
    filter_upwards [hRange, hBound, hEval] with t hRt hBt hEt
    obtain ⟨v, hv, hve⟩ := hc (u t) hRt hBt
    refine ⟨v, ?_, ?_⟩
    · apply scalarH1ToContinuous_injective g
      exact ContinuousMap.ext (fun x => (hve x).trans (hEt x).symm)
    · have hsum : (∑ i, ‖u t i‖) ≤ (Fintype.card ι : ℝ) * ‖u t‖ := by
        calc
          _ ≤ ∑ _i : ι, ‖u t‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
          _ = _ := by simp
      exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC)
  obtain ⟨v, hv, _⟩ := exists_lp_lift_of_ae_exists_norm_le J.continuous
    (tensorHsInclusion_injective (by norm_num : (1 : ℝ) ≤ 2)) ha hb hLift
  exact ⟨v, hv⟩

theorem exists_lp_scalarH2_composition_bound_of_h1_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℝ≥0∞}
      {u : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 2)},
      MemLp u p μ → ∀ (a : Ω → TensorHs g 0 0 1), AEStronglyMeasurable a μ →
      (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u t))) ⊆ K) →
      (∀ᵐ t ∂μ, (∑ i, ‖J (u t i)‖) ≤ R) →
      (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (a t) x =
        F (scalarH1PiToContinuous g (P (u t)) x)) →
      ∃ v : Lp (TensorHs g 0 0 2) p μ, (fun t => J (v t)) =ᵐ[μ] a ∧
        ∀ᵐ t ∂μ, ‖v t‖ ≤ C * (1 + ∑ i, ‖u t i‖) := by
  classical
  intro J P
  obtain ⟨C, hC, hc⟩ := exists_scalarH2_composition_bound_of_h1_bound
    g F hF hU hK hKU R
  refine ⟨C, hC, ?_⟩
  intro μ _ p u hu a ha hRange hBound hEval
  obtain ⟨v, hv⟩ := exists_lp_scalarH2_composition_of_h1_bound
    μ g F hF hU hK hKU hu ha hRange hBound hEval
  refine ⟨v, hv, ?_⟩
  filter_upwards [hRange, hBound, hEval, hv] with t hRt hBt hEt hvt
  obtain ⟨z, hz, hze⟩ := hc (u t) hRt hBt
  have hzj : J z = a t := by
    apply scalarH1ToContinuous_injective g
    exact ContinuousMap.ext (fun x => (hze x).trans (hEt x).symm)
  have heq : v t = z :=
    tensorHsInclusion_injective (by norm_num : (1 : ℝ) ≤ 2) (hvt.trans hzj.symm)
  rw [heq]
  exact hz


theorem exists_lp_scalarHs_composition_of_lower_order_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {p : ℝ≥0∞} {u : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))}
    (hu : MemLp u p μ) {a : Ω → TensorHs g 0 0 ((k : ℝ) + 1)}
    (ha : AEStronglyMeasurable a μ) {R : ℝ} :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u t))) ⊆ K) →
    (∀ᵐ t ∂μ, (∑ i, ‖L (u t i)‖) ≤ R) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (K₁ (a t)) x =
      F (scalarH1PiToContinuous g (P (u t)) x)) →
    ∃ v : Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ,
      (fun t => L (v t)) =ᵐ[μ] a := by
  classical
  intro J P L K₁ hRange hBound hEval
  obtain ⟨C, hC, hc⟩ := exists_scalarHs_composition_bound_of_lower_order_bound
    g k F hF hU hK hKU R
  let b : Ω → ℝ := fun t => C * (1 + (Fintype.card ι : ℝ) * ‖u t‖)
  have hb : MemLp b p μ :=
    ((memLp_const (1 : ℝ)).add (hu.norm.const_mul (Fintype.card ι : ℝ))).const_mul C
  have hLift : ∀ᵐ t ∂μ, ∃ v : TensorHs g 0 0 ((k : ℝ) + 2),
      L v = a t ∧ ‖v‖ ≤ b t := by
    filter_upwards [hRange, hBound, hEval] with t hRt hBt hEt
    obtain ⟨v, hv, hve⟩ := hc (u t) hRt hBt
    refine ⟨v, ?_, ?_⟩
    · apply tensorHsInclusion_injective
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
      apply scalarH1ToContinuous_injective g
      apply ContinuousMap.ext
      intro x
      simpa only [L, K₁, ← tensorHsInclusion_trans_apply] using
        (hve x).trans (hEt x).symm
    · have hsum : (∑ i, ‖u t i‖) ≤ (Fintype.card ι : ℝ) * ‖u t‖ := by
        calc
          _ ≤ ∑ _i : ι, ‖u t‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
          _ = _ := by simp
      exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC)
  obtain ⟨v, hv, _⟩ := exists_lp_lift_of_ae_exists_norm_le L.continuous
    (tensorHsInclusion_injective (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)) ha hb hLift
  exact ⟨v, hv⟩

theorem exists_lp_scalarHs_composition_bound_of_lower_order_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    let K₁ := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℝ≥0∞}
      {u : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))},
      MemLp u p μ → ∀ (a : Ω → TensorHs g 0 0 ((k : ℝ) + 1)),
      AEStronglyMeasurable a μ →
      (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u t))) ⊆ K) →
      (∀ᵐ t ∂μ, (∑ i, ‖L (u t i)‖) ≤ R) →
      (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (K₁ (a t)) x =
        F (scalarH1PiToContinuous g (P (u t)) x)) →
      ∃ v : Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ,
        (fun t => L (v t)) =ᵐ[μ] a ∧
        ∀ᵐ t ∂μ, ‖v t‖ ≤ C * (1 + ∑ i, ‖u t i‖) := by
  classical
  intro J P L K₁
  obtain ⟨C, hC, hc⟩ := exists_scalarHs_composition_bound_of_lower_order_bound
    g k F hF hU hK hKU R
  refine ⟨C, hC, ?_⟩
  intro μ _ p u hu a ha hRange hBound hEval
  obtain ⟨v, hv⟩ := exists_lp_scalarHs_composition_of_lower_order_bound
    μ g k F hF hU hK hKU hu ha hRange hBound hEval
  refine ⟨v, hv, ?_⟩
  filter_upwards [hRange, hBound, hEval, hv] with t hRt hBt hEt hvt
  obtain ⟨z, hz, hze⟩ := hc (u t) hRt hBt
  have hzj : L z = a t := by
    apply tensorHsInclusion_injective
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
    apply scalarH1ToContinuous_injective g
    apply ContinuousMap.ext
    intro x
    simpa only [L, K₁, ← tensorHsInclusion_trans_apply] using
      (hze x).trans (hEt x).symm
  have heq : v t = z := tensorHsInclusion_injective
    (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2) (hvt.trans hzj.symm)
  rw [heq]
  exact hz

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleTameComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLpCompositionContinuity.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff BigOperators Topology ENNReal

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem tendstoInMeasure_scalar_composition_of_order
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    {σ : ℝ} (hσ : σ = (k : ℝ) + 1)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u : ℕ → Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 σ))
    (u0 : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 σ))
    (v : ℕ → Ω → TensorHs g 0 0 σ)
    (v0 : Ω → TensorHs g 0 0 σ)
    (hu : TendstoInMeasure μ u atTop u0)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by rw [hσ]; norm_num : (1 : ℝ) ≤ σ)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u0 t))) ⊆ U) →
    (∀ n, ∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v n t)) x =
      F (scalarH1PiToContinuous g (P (u n t)) x)) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v0 t)) x =
      F (scalarH1PiToContinuous g (P (u0 t)) x)) →
    TendstoInMeasure μ v atTop v0 := by
  subst σ
  intro J P hRange hEval hEval0
  apply (exists_seq_tendstoInMeasure_atTop_iff hv).mpr
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (hu.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hlim, hRange, hEval0, ae_all_iff.mpr hEval] with t ht hRt hEt hEnt
  exact tendsto_scalarHs_composition g k F hF hU
    (fun n => u (ns (ms n)) t) (u0 t)
    (fun n => v (ns (ms n)) t) (v0 t) ht hRt
    (Eventually.of_forall (fun n => hEnt (ns (ms n)))) hEt

theorem tendstoInMeasure_scalarHs_composition
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (u : ℕ → Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (u0 : Ω → PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 1)))
    (v : ℕ → Ω → TensorHs g 0 0 ((k : ℝ) + 1))
    (v0 : Ω → TensorHs g 0 0 ((k : ℝ) + 1))
    (hu : TendstoInMeasure μ u atTop u0)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ (k : ℝ) + 1)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u0 t))) ⊆ U) →
    (∀ n, ∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v n t)) x =
      F (scalarH1PiToContinuous g (P (u n t)) x)) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v0 t)) x =
      F (scalarH1PiToContinuous g (P (u0 t)) x)) →
    TendstoInMeasure μ v atTop v0 := by
  exact tendstoInMeasure_scalar_composition_of_order μ g k rfl F hF hU u u0 v v0 hu hv

private theorem tendsto_lp_scalarHs_composition_seq_of_lower_order_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    (u : ℕ → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))) p μ)
    (u0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))) p μ)
    (v : ℕ → Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ)
    (v0 : Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ)
    (hu : Tendsto u atTop (𝓝 u0)) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ n, ∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u n t))) ⊆ K) →
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u0 t))) ⊆ U) →
    (∀ n, ∀ᵐ t ∂μ, (∑ i, ‖L (u n t i)‖) ≤ R) →
    (∀ n, ∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v n t)) x =
      F (scalarH1PiToContinuous g (P (u n t)) x)) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v0 t)) x =
      F (scalarH1PiToContinuous g (P (u0 t)) x)) →
    Tendsto v atTop (𝓝 v0) := by
  intro J P L hRange hRange0 hBound hEval hEval0
  have hv : TendstoInMeasure μ (fun n => v n) atTop v0 := by
    exact tendstoInMeasure_scalar_composition_of_order μ g (k + 1)
      (by push_cast; ring : (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1)
      F hF hU (fun n => u n) u0 (fun n => v n) v0
      (tendstoInMeasure_of_tendsto_Lp hu) (fun n => Lp.aestronglyMeasurable (v n))
      hRange0 hEval hEval0
  obtain ⟨C, hC, hc⟩ := exists_scalarHs_composition_bound_of_lower_order_bound
    g k F hF hU hK hKU R
  let E := PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))
  let c : ℝ := Fintype.card ι
  let one : Lp ℝ p μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω => 1)
  let q : Lp E p μ → Lp ℝ p μ := lipschitzWith_one_norm.compLp (norm_zero : ‖(0 : E)‖ = 0)
  let B : Lp E p μ → Lp ℝ p μ := fun w => C • (one + c • q w)
  have hq : Continuous q := lipschitzWith_one_norm.continuous_compLp (norm_zero : ‖(0 : E)‖ = 0)
  have hB : Continuous B := (continuous_const.add (hq.const_smul c)).const_smul C
  have hBeval (w : Lp E p μ) : ∀ᵐ t ∂μ, B w t = C * (1 + c * ‖w t‖) := by
    filter_upwards [Lp.coeFn_smul C (one + c • q w), Lp.coeFn_add one (c • q w),
      (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) p μ).coeFn_toLp,
      Lp.coeFn_smul c (q w),
      lipschitzWith_one_norm.coeFn_compLp (norm_zero : ‖(0 : E)‖ = 0) w] with t h₁ h₂ h₃ h₄ h₅
    change (C • (one + c • q w)) t = _
    change one t = 1 at h₃
    change q w t = ‖w t‖ at h₅
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h₁ h₂ h₄
    rw [h₁, h₂, h₄, h₃, h₅]
  apply Lp.tendsto_of_tendstoInMeasure_of_ae_norm_le hp v v0
    (fun n => B (u n)) (B u0) (hB.tendsto u0 |>.comp hu) _ hv
  intro n
  filter_upwards [hRange n, hBound n, hEval n, hBeval (u n)] with t hRt hBt hEt hBwt
  obtain ⟨z, hz, hze⟩ := hc (u n t) hRt hBt
  have heq : v n t = z := by
    apply tensorHsInclusion_injective (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    apply scalarH1ToContinuous_injective g
    exact ContinuousMap.ext (fun x => (hEt x).trans (hze x).symm)
  have hsum : (∑ i, ‖u n t i‖) ≤ c * ‖u n t‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖u n t‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le (u n t) i)
      _ = _ := by simp [c]
  rw [heq, hBwt, Real.norm_eq_abs, abs_of_nonneg]
  · exact hz.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC)
  · exact mul_nonneg hC (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))

theorem tendsto_lp_scalarHs_composition_of_lower_order_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞))
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (k : ℕ)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (R : ℝ)
    {X : Type*} {l : Filter X}
    (u : X → Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))) p μ)
    (u0 : Lp (PiLp 2 (fun _ : ι => TensorHs g 0 0 ((k : ℝ) + 2))) p μ)
    (v : X → Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ)
    (v0 : Lp (TensorHs g 0 0 ((k : ℝ) + 2)) p μ)
    (hu : Tendsto u l (𝓝 u0)) :
    let J := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let L := tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    (∀ n, ∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u n t))) ⊆ K) →
    (∀ᵐ t ∂μ, range (scalarH1PiToContinuous g (P (u0 t))) ⊆ U) →
    (∀ n, ∀ᵐ t ∂μ, (∑ i, ‖L (u n t i)‖) ≤ R) →
    (∀ n, ∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v n t)) x =
      F (scalarH1PiToContinuous g (P (u n t)) x)) →
    (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (J (v0 t)) x =
      F (scalarH1PiToContinuous g (P (u0 t)) x)) →
    Tendsto v l (𝓝 v0) := by
  intro J P L hRange hRange0 hBound hEval hEval0
  have hv : Tendsto v (Filter.comap u (𝓝 u0)) (𝓝 v0) := by
    apply Filter.tendsto_of_seq_tendsto
    intro ns hns
    exact tendsto_lp_scalarHs_composition_seq_of_lower_order_bound μ hp g k F hF hU hK hKU R
      (fun n => u (ns n)) u0 (fun n => v (ns n)) v0
      (tendsto_comap_iff.mp hns) (fun n => hRange (ns n)) hRange0
      (fun n => hBound (ns n)) (fun n => hEval (ns n)) hEval0
  exact hv.mono_left hu.le_comap

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/AddCircleLpCompositionContinuity.lean ======
