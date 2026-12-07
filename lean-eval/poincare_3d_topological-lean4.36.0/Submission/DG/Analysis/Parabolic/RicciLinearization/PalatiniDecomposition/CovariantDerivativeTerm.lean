-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/FamilySmoothness.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermAlgebra.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermBounds.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CovariantDerivativeTerm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.Curvature.DecompositionMonomialBounds
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.PointwiseBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import Submission.DG.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/FamilySmoothness.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

def riemannPalatiniDecompositionC2Family (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) (s : ℝ) : SmoothCcTensor g₀ 4 2 :=
  s • ((1 / 2 : ℝ) •
    (curvatureActionKernelCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ccTensorUnitValueSection (I := I) (M := M) g₀ T)
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
        (qA 0) (qA 1) (qA 2) (qA 3)
      + curvatureActionKernelCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ccTensorUnitValueSection (I := I) (M := M) g₀ T)
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
        (qB 0) (qB 1) (qB 2) (qB 3)))


omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] lemma riemannPalatiniDecompositionC2Family_zero (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) :
    riemannPalatiniDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ qA qB 0 = 0 := by
  rw [riemannPalatiniDecompositionC2Family, zero_smul]

def IsFramePairPartner (qA qB : Fin 4 → Equiv.Perm (Fin 4)) : Prop :=
  ∀ k : Fin 4, qB k = Equiv.swap (0 : Fin 4) 1 * qA k

lemma not_isFramePairPartner_self (q : Fin 4 → Equiv.Perm (Fin 4)) :
    ¬ IsFramePairPartner q q := by
  intro h
  have h0 : Equiv.swap (0 : Fin 4) 1 = 1 := right_eq_mul.mp (h 0)
  have h1 : (Equiv.swap (0 : Fin 4) 1) 0 = (1 : Equiv.Perm (Fin 4)) 0 := by rw [h0]
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h1
  exact absurd h1 (by decide)

def deTurckLieCovariantDerivativeTermField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x))
      contMDiff_toFun := deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff (I := I) g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckLieCovariantDerivativeTermField_toSection
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x)) := rfl

def deTurckLieEndoTermField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x))
      contMDiff_toFun := deTurckLieCovariantDerivativeInsertionFib_contMDiff (I := I) g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckLieEndoTermField_toSection
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieEndoTermField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x)) := rfl


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCoeffField (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg
        + deTurckLieEndoTermField (I := I) (M := M) g₀ g₁ g_bg := by
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    deTurckLieCoeffField_toSection, deTurckLieCovariantDerivativeTermField_toSection,
    deTurckLieEndoTermField_toSection]
  rfl

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem exists_ricciOrderZeroRiemannCoeff_metricPerturbationPath_riemannianFiberNormSq_ballUniform_sq
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ Λ ^ 2 := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
      (I := I) (M := M) g₀ (max_lt hδ₀ one_pos)
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    exists_Csob_convexPerturbation_pointwise_C2_le (I := I) (M := M) (E := E) g₀ a ha_super
  obtain ⟨Kbg, hKbg_nn, hKbg_bd⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 2
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
  set F : ℝ := (1 + (Csob * R) ^ 2) ^ 2 with hF_def
  have hF_nn : (0 : ℝ) ≤ F := by positivity
  set cnt : ℝ := ∑ k ∈ Finset.range 3, ∑ n ∈ Finset.range (k + 1),
    ((Finset.Nat.antidiagonalTuple n k).card : ℝ) with hcnt_def
  have hcnt_nn : (0 : ℝ) ≤ cnt :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => Nat.cast_nonneg _
  have hsum_nn : (0 : ℝ) ≤ 2 * (CD 0 * (cnt * F)) + 2 * Kbg := by
    have h1 : (0 : ℝ) ≤ CD 0 * (cnt * F) :=
      mul_nonneg (hCD_nn 0) (mul_nonneg hcnt_nn hF_nn)
    linarith
  refine ⟨Real.sqrt (2 * (CD 0 * (cnt * F)) + 2 * Kbg), Real.sqrt_nonneg _, ?_⟩
  intro T δ hδ_le hδ hδZ hTball s hs x
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    abs_convex_smallConstant_lt_one hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  set m : ℝ := max δ₀ 0 with hm_def
  have hm0 : (0 : ℝ) ≤ m := le_max_right _ _
  have hδs_raw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s
  obtain ⟨hs0, hs1⟩ := hs
  have habs_eq : |1 - s| * δ + |s| * δ = (1 - s) * δ + s * δ := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - s), abs_of_nonneg hs0]
  have hsmall_le : (1 - s) * δ + s * δ ≤ m := by
    have hδ₀_le : δ₀ ≤ m := le_max_left _ _
    have heq : (1 - s) * δ + s * δ = δ := by ring
    linarith
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) m := by
    intro y v w
    refine le_trans (hδs_raw y v w) ?_
    have hprod : 0 ≤ Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hle' : |1 - s| * δ + |s| * δ ≤ m := by rw [habs_eq]; exact hsmall_le
    nlinarith [hle', hprod]
  have hCD0 := hCD (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
    (convexPerturbation (I := I) g₀ T 0 s) htie (le_of_eq hm_def) hm0 hδP 0 x
  have hiteratedCovGrad0 : ∀ j : ℕ,
      iteratedCovGrad (I := I) g₀ 0 2 j (0 : SmoothCcTensor g₀ 0 2) = 0 := by
    intro j
    have h := iteratedCovGrad_sub (I := I) g₀ 0 2 j T T
    simp only [sub_self] at h
    exact h
  have hZball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (0 : SmoothCcTensor g₀ 0 2)‖ ≤ R := by
    intro j _
    rw [hiteratedCovGrad0 j, norm_zero]
    exact hR
  have hCsob_sum := hCsob T 0 hR hTball hZball s ⟨hs0, hs1⟩ x
  have hterm_nn : ∀ j ∈ Finset.range 3, 0 ≤
      (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
      ‖(iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T 0 s)).toSection x‖) := by
    intro j _
    let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
    exact norm_nonneg _
  have hcell : ∀ j : ℕ, j < 3 →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
        1 + (Csob * R) ^ 2 := by
    intro j hj
    let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
    have hbridge := norm_toSection_eq_sqrt_riemannianFiberNormSq (I := I) (M := M)
      g₀ 0 (2 + j) x
      (iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T 0 s))
    have hnorm_le : ‖((iteratedCovGrad (I := I) g₀ 0 2 j
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x :
          TensorRSSpace 0 (2 + j) I x)‖ ≤ Csob * R :=
      le_trans (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hj)) hCsob_sum
    have hsq : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T 0 s)).toSection x) =
        ‖((iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T 0 s)).toSection x :
            TensorRSSpace 0 (2 + j) I x)‖ ^ 2 := by
      rw [hbridge, Real.sq_sqrt
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _)]
    rw [hsq]
    have h1 : ‖((iteratedCovGrad (I := I) g₀ 0 2 j
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x :
          TensorRSSpace 0 (2 + j) I x)‖ ^ 2 ≤ (Csob * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith
  have hprodcell : ∀ k ∈ Finset.range 3, ∀ n ∈ Finset.range (k + 1),
      ∀ e ∈ Finset.Nat.antidiagonalTuple n k,
      (∏ m' : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m') x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m')
          (convexPerturbation (I := I) g₀ T 0 s)).toSection x)) ≤ F := by
    intro k hk n hn e he
    have hk2 : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hn2 : n ≤ 2 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hk2
    have hsum_e : (∑ i : Fin n, e i) = k := Finset.Nat.mem_antidiagonalTuple.mp he
    have hem : ∀ m' : Fin n, e m' < 3 := by
      intro m'
      have hle : e m' ≤ k := by
        calc e m' ≤ ∑ i : Fin n, e i :=
              Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ m')
          _ = k := hsum_e
      omega
    have hstep : (∏ m' : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m') x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m')
          (convexPerturbation (I := I) g₀ T 0 s)).toSection x)) ≤
        ∏ _m' : Fin n, (1 + (Csob * R) ^ 2) :=
      Finset.prod_le_prod₀
        (fun m' _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m') x _)
        (fun m' _ => hcell (e m') (hem m'))
    refine le_trans hstep ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hF_def]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg (Csob * R))) hn2
  have hgrid_le : (∑ k ∈ Finset.range 3, ∑ n ∈ Finset.range (k + 1),
      ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
        ∏ m' : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m') x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m')
            (convexPerturbation (I := I) g₀ T 0 s)).toSection x)) ≤ cnt * F := by
    rw [hcnt_def, Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun n hn => ?_)
    calc (∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m' : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m') x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m')
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x))
        ≤ ∑ _e ∈ Finset.Nat.antidiagonalTuple n k, F :=
          Finset.sum_le_sum (fun e he => hprodcell k hk n hn e he)
      _ = (Finset.Nat.antidiagonalTuple n k).card • F := Finset.sum_const F
      _ = ((Finset.Nat.antidiagonalTuple n k).card : ℝ) * F := nsmul_eq_mul _ _
  have hdiff_le : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) ≤
      CD 0 * (cnt * F) :=
    le_trans hCD0 (mul_le_mul_of_nonneg_left hgrid_le (hCD_nn 0))
  have hbg_le : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) ≤ Kbg :=
    hKbg_bd x
  have hsplit : (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x =
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) +
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) := by
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
    abel
  have hfin : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤
      2 * (CD 0 * (cnt * F)) + 2 * Kbg := by
    rw [hsplit]
    have htri := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 2 x
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        - ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x)
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x)
    linarith
  rw [Real.sq_sqrt hsum_nn]
  exact hfin

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_add_local {r s : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := Tensor0SBundle.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.TensorRSModel r s ℝ E)
    (fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.TensorRSModel r s ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.TensorRSModel r s ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z)).mp (hB p₀ hp₀)
  refine (hA'.2.add hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_add (A p) (B p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_add
      (A p₀) (B p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_sub_local {r s : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := Tensor0SBundle.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.TensorRSModel r s ℝ E)
    (fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.TensorRSModel r s ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.TensorRSModel r s ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z)).mp (hB p₀ hp₀)
  refine (hA'.2.sub hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_sub (A p) (B p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_sub
      (A p₀) (B p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_smulFun_local {r s : ℕ} {S : Set ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) p.1 (f p.2 • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := Tensor0SBundle.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.TensorRSModel r s ℝ E)
    (fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.TensorRSModel r s ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z)).mp (hA p₀ hp₀)
  have hfm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => f p.2) :=
    hf.contMDiff.comp contMDiff_snd
  have hfj : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => f p.2) ((Set.univ : Set M) ×ˢ S) p₀ :=
    (hfm.contMDiffAt).contMDiffWithinAt
  refine (hfj.smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_smul (f p.2) (A p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      (f p₀.2) (A p₀)

private noncomputable def outerPairBilinChartα (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (chartInvGramMatrix (I := I) g α x k l * K X (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) •
          (ContinuousLinearMap.flip Dd (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x))
      map_add' := fun X X' => by
        ext Y'
        simp only [add_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      map_smul' := fun c X => by
        ext Y'
        simp only [smul_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma outerPairBilinChartα_apply (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (X X' : TangentSpace I x) :
    outerPairBilinChartα (I := I) g α K Dd X X' =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x k l *
          (K X (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) *
            Dd X' (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x)) := by
  rw [outerPairBilinChartα, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma double_frame_bilin_trace_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (K (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) *
            Dd (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x))) := by
  classical
  have hinner : ∀ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      outerPairBilinChartα (I := I) g α K Dd (B a) (B a) := by
    intro a
    rw [outerPairBilinChartα_apply]
    have h := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
      (innerPairBilin (I := I) x K Dd (B a)) B hB
    simp only [innerPairBilin_apply, smul_eq_mul] at h
    rw [h]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  have hout := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
    (outerPairBilinChartα (I := I) g α K Dd) B hB
  simp only [smul_eq_mul] at hout
  rw [hout]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [outerPairBilinChartα_apply]

private def toModelEvalCLM (s : ℕ) (x : M) (v : Fin s → E) :
    Tensor0SSpace s I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace s I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D => Tensor0SSpace.toModel (𝕜 := ℝ) D v
      map_add' := fun D₁ D₂ => by
        rw [Tensor0SSpace.toModel_add, add_apply]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModelEvalCLM_apply (s : ℕ) (x : M) (v : Fin s → E)
    (D : Tensor0SSpace s I x) :
    toModelEvalCLM (I := I) (M := M) s x v D = Tensor0SSpace.toModel (𝕜 := ℝ) D v := rfl

private def pairEvaluationScalarCLM (s : ℕ) (x : M) (G : Tensor0SSpace (s + 2) I x)
    (v : Fin s → E) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (toModelEvalCLM (I := I) (M := M) s x v).comp
        (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) s x
          ((tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) (s + 1) x G) p))
      map_add' := fun p p' => by
        rw [map_add, map_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c p => by
        rw [map_smul, map_smul, RingHom.id_apply]
        ext q
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          map_smul] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma pairEvaluationScalarCLM_apply (s : ℕ) (x : M) (G : Tensor0SSpace (s + 2) I x)
    (v : Fin s → E) (p q : TangentSpace I x) :
    pairEvaluationScalarCLM (I := I) (M := M) s x G v p q =
      Tensor0SSpace.toModel (𝕜 := ℝ) G
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v)) := by
  rw [pairEvaluationScalarCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, toModelEvalCLM_apply,
    Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      ((tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) s x
        ((tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) (s + 1) x G) p)) q)
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [
    TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) (s + 1) x G) p) (v0 := q)
      (vs := fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)),
    TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := G) (v0 := p)
      (vs := Fin.cons q (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)))]
  rw [← Tensor0SSpace.toModel_apply_tangent]
  congr 1

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma curvatureDecompositionMonomialBiContrFib_toModel_chartα
    (g : SmoothRiemannianMetric I M) (W : Π b : M, Tensor0SSpace 2 I b)
    (σp : Equiv.Perm (Fin 4)) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (G : Tensor0SSpace 4 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        (curvatureActionMonomialTrace (I := I) (M := M) g W σp x G) v =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (Tensor0SSpace.toModel (𝕜 := ℝ) (W x)
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)] *
            Tensor0SSpace.toModel (𝕜 := ℝ) G
              (fun i => (Fin.cons
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x))
                (Fin.cons
                  (tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x)) v) : Fin 4 → E)
                (σp i)))) := by
  classical
  have hBf_on : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  rw [show curvatureActionMonomialTrace (I := I) (M := M) g W σp x =
      curvatureActionMonomialFrameTrace (I := I) (M := M) W σp
        (smoothOrthoFrame (I := I) g x) x from rfl,
    curvatureDecompositionMonomialFibFixedFrame_toModel]
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.eval (W x)
          ![smoothOrthoFrame (I := I) g x a x, smoothOrthoFrame (I := I) g x b x] *
        Tensor0SSpace.toModel (𝕜 := ℝ) G
          (fun i => (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g x a x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g x b x)) v) :
              Fin 4 → E) (σp i)) =
      pairEvaluationScalarCLM (I := I) (M := M) 0 x (W x) ![]
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) *
        pairEvaluationScalarCLM (I := I) (M := M) 2 x
          (tensorRank4PermuteCLM (I := I) (M := M) x σp G) v
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) := by
    intro a b
    rw [pairEvaluationScalarCLM_apply, pairEvaluationScalarCLM_apply, slotPerm4Fib_toModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    congr 2
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsummand a b))]
  rw [double_frame_bilin_trace_chartα (I := I) g α hxbase
    (pairEvaluationScalarCLM (I := I) (M := M) 0 x (W x) ![])
    (pairEvaluationScalarCLM (I := I) (M := M) 2 x (tensorRank4PermuteCLM (I := I) (M := M) x σp G) v)
    (fun a => smoothOrthoFrame (I := I) g x a x) hBf_on]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x m n * t) ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x k l * t) ?_
  rw [pairEvaluationScalarCLM_apply, pairEvaluationScalarCLM_apply, slotPerm4Fib_toModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 2

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
private lemma curvatureDecompositionMonomialBiContrFibAppY_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σp : Equiv.Perm (Fin 4))
    (Y : Cₛ^∞⟮I; Tensor0SModel 4 ℝ E, fun x : M => Tensor0SSpace 4 I x⟯)
    (α : M) (σc : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.toModel
        (curvatureActionMonomialTrace (I := I) (M := M)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) W σp p.1 (Y p.1))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1
          ((![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) p.1,
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) p.1] : Fin 2 → TangentSpace I p.1) i)))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
  classical
  have htuple : ∀ (y : M) (n l : Fin (Module.finrank ℝ E)) (j : Fin 4),
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n y))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l y))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) y
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) y),
            tangentSpaceModelContinuousLinearEquiv (I := I) y
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) y)]) : Fin 4 → E) j =
      tangentSpaceModelContinuousLinearEquiv (I := I) y
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
          ((Fin.cons n (Fin.cons l ![σc 0, σc 1]) : Fin 4 → Fin (Module.finrank ℝ E)) j) y) := by
    intro y n l j
    fin_cases j <;> rfl
  have hYtuple : ∀ w : Fin 4 → Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.toModel (𝕜 := ℝ) (Y p.1)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (w i) p.1)))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro w p₀ hp₀
    have hYon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) p.1 (Y p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hv : ∀ i : Fin 4, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (w i) p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) p₀ := fun i =>
      (chartBasisVec_jointContMDiffOn (I := I) α (w i) p₀
        ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    exact TensorMultilinear.contMDiffWithinAt_section_apply_prod (I := I) 4
      (fun b : M => Y b) (hYon p₀ hp₀)
      (fun i => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (w i) b) hv
  have hWpair : ∀ m k : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.toModel (𝕜 := ℝ) (W p.1)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m p.1),
            tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1)])
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro m k p₀ hp₀
    have hWon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1 (W p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (hW.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hv : ∀ i : Fin 2, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
            ((![m, k] : Fin 2 → Fin (Module.finrank ℝ E)) i) p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) p₀ := fun i =>
      (chartBasisVec_jointContMDiffOn (I := I) α
        ((![m, k] : Fin 2 → Fin (Module.finrank ℝ E)) i) p₀
        ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have happly := TensorMultilinear.contMDiffWithinAt_section_apply_prod (I := I) 2
      (fun b : M => W b) (hWon p₀ hp₀)
      (fun i => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
        ((![m, k] : Fin 2 → Fin (Module.finrank ℝ E)) i) b) hv
    refine happly.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      congr 1
      funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ m, ∑ n, chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) α p.1 m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) α p.1 k l *
          (Tensor0SSpace.toModel (𝕜 := ℝ) (W p.1)
              ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m p.1),
                tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1)] *
            Tensor0SSpace.toModel (𝕜 := ℝ) (Y p.1)
              (fun i => (Fin.cons
                (tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n p.1))
                (Fin.cons
                  (tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1))
                  ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) p.1),
                    tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) p.1)]) : Fin 4 → E)
                (σp i)))))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    refine contMDiffOn_finsetSum (fun m _ => contMDiffOn_finsetSum (fun n _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T 0
      hδ hδZ α m n).mul ?_
    refine contMDiffOn_finsetSum (fun k _ => contMDiffOn_finsetSum (fun l _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T 0
      hδ hδZ α k l).mul ?_
    refine (hWpair m k).mul ?_
    refine (hYtuple (fun i => (Fin.cons n (Fin.cons l ![σc 0, σc 1]) :
      Fin 4 → Fin (Module.finrank ℝ E)) (σp i))).congr (fun p _ => ?_)
    congr 1
    funext i
    exact htuple p.1 n l (σp i)
  refine hcomb.congr (fun p hp => ?_)
  have hxbase : p.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hp.1
  rw [curvatureDecompositionMonomialBiContrFib_toModel_chartα (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) W σp α hxbase]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  refine congrArg (fun z => chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) α p.1 m n * z) ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine congrArg (fun z => chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) α p.1 k l * z) ?_
  congr 2

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma curvatureDecompositionMonomialBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σp : Equiv.Perm (Fin 4))
    (Y : Cₛ^∞⟮I; Tensor0SModel 4 ℝ E, fun x : M => Tensor0SSpace 4 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1
        (curvatureActionMonomialTrace (I := I) (M := M)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) W σp p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
  classical
  let := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  set gfam : ℝ → SmoothRiemannianMetric I M :=
    fun s => metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ) with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun z : M => Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σc : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, curvatureActionMonomialTrace (I := I) (M := M)
            (gfam p.2) W σp p.1 (Y p.1)⟩).2 σc)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σc
    have hscal := curvatureDecompositionMonomialBiContrFibAppY_chartCoord_jointContMDiffOn
      (I := I) (M := M) g₀ T hδ hδZ W hW σp Y α σc
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, curvatureActionMonomialTrace (I := I) (M := M)
            (gfam q.2) W σp q.1 (Y q.1)⟩).2 σc =
          Tensor0SSpace.toModel (curvatureActionMonomialTrace (I := I) (M := M)
              (gfam q.2) W σp q.1 (Y q.1))
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) q.1
              ((![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) q.1,
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) q.1] :
                  Fin 2 → TangentSpace I q.1) i)) := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1, curvatureActionMonomialTrace (I := I) (M := M)
          (gfam q.2) W σp q.1 (Y q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) (curvatureActionMonomialTrace (I := I) (M := M)
            (gfam q.2) W σp q.1 (Y q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1
        hqbase
        (Tensor0SSpace.toModel
          (curvatureActionMonomialTrace (I := I) (M := M) (gfam q.2) W σp q.1 (Y q.1)))
        (fun j => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σc j))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply] at happly
      rw [happly]
      change Tensor0SSpace.toModel (curvatureActionMonomialTrace (I := I) (M := M)
          (gfam q.2) W σp q.1 (Y q.1))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) q.1
            ((trivializationAt E (TangentSpace I) α).symmL ℝ q.1
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σc j)))) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σc : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, curvatureActionMonomialTrace (I := I) (M := M)
          (gfam p.2) W σp p.1 (Y p.1)⟩).2 σc)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σc => hcoordEach σc)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1, curvatureActionMonomialTrace (I := I) (M := M)
        (gfam p.2) W σp p.1 (Y p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, curvatureActionMonomialTrace (I := I) (M := M)
          (gfam p₀.2) W σp p₀.1 (Y p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureDecompositionMonomialCoeffField_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σp : Equiv.Perm (Fin 4)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1
        ((curvatureActionMonomialCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) W hW σp).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 4 ℝ E) (V₁ := fun x : M => Tensor0SSpace 4 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => curvatureActionMonomialTrace (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) W σp p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (fun Y => curvatureDecompositionMonomialBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
      (I := I) (M := M) g₀ T hδ hδZ W hW σp Y)
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1 t) ?_
  rw [curvatureDecompositionMonomialCoeffField_toSection]
  rfl


omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannPalatiniDecompositionC2Family_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4
      (riemannPalatiniDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ qA qB)
      (δ := δ) (δ' := δ) := by
  classical
  have hmono : ∀ σp : Equiv.Perm (Fin 4),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
          (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1
          ((curvatureActionMonomialCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2)
            (ccTensorUnitValueSection (I := I) (M := M) g₀ T)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T) σp).toSection p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
    fun σp => curvatureDecompositionMonomialCoeffField_metricPerturbationPath_jointContMDiffOn
      (I := I) (M := M) g₀ T hδ hδZ
      (ccTensorUnitValueSection (I := I) (M := M) g₀ T)
      (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T) σp
  have hker : ∀ q : Fin 4 → Equiv.Perm (Fin 4),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
          (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1
          ((curvatureActionKernelCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2)
            (ccTensorUnitValueSection (I := I) (M := M) g₀ T)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
            (q 0) (q 1) (q 2) (q 3)).toSection p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro q
    have hadd := jointTotalSpaceRS_add_local (I := I) (M := M) (r := 4) (s := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ (hmono (q 0)) (hmono (q 1))
    have hsub1 := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := 4) (s := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hadd (hmono (q 2))
    have hsub2 := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := 4) (s := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hsub1 (hmono (q 3))
    have hhalf := jointTotalSpaceRS_const_smul (I := I) (M := M) (r := 4) (s := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) (1 / 2 : ℝ) _ hsub2
    refine hhalf.congr (fun p _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
      (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1 t) ?_
    rw [curvatureActionKernelCoeffField, SmoothCcTensor.toSection_smul,
      SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub,
      SmoothCcTensor.toSection_add, ContMDiffSection.coe_smul, Pi.smul_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_add, Pi.add_apply]
  have hsum := jointTotalSpaceRS_add_local (I := I) (M := M) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ (hker qA) (hker qB)
  have hhalf := jointTotalSpaceRS_const_smul (I := I) (M := M) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) (1 / 2 : ℝ) _ hsum
  have hfam := jointTotalSpaceRS_smulFun_local (I := I) (M := M) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) (f := fun t => t) contDiff_id _ hhalf
  refine hfam.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) p.1 t) ?_
  rw [riemannPalatiniDecompositionC2Family, SmoothCcTensor.toSection_smul,
    SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    ContMDiffSection.coe_add, Pi.add_apply]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/FamilySmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermAlgebra.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem covariantDerivativeTermField_eq_deTurckLieConnectionDifferenceDerivativeCoeffField
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg := by
  apply SmoothCcTensor.ext
  refine ContMDiffSection.ext (fun x => ?_)
  rfl


omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem endomorphismTermField_eq_deTurckLieCovariantDerivativeInsertionCoeffField
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieEndoTermField (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg := by
  apply SmoothCcTensor.ext
  refine ContMDiffSection.ext (fun x => ?_)
  rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_add_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun s => A s + B s) (δ := δ) (δ' := δ') := by
  have hadd := jointTotalSpaceRS_add_local (I := I) (M := M) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (A p.2).toSection p.1)
    (fun p : M × ℝ => (B p.2).toSection p.1)
    hA hB
  refine hadd.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_sub_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun s => A s - B s) (δ := δ) (δ' := δ') := by
  have hsub := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (A p.2).toSection p.1)
    (fun p : M × ℝ => (B p.2).toSection p.1)
    hA hB
  refine hsub.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]


omit [SigmaCompactSpace M] in
theorem covariantDerivativeTermField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g_bg : SmoothRiemannianMetric I M) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg) (δ := δ) (δ' := δ) := by
  have h := deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_jointContMDiffOn (I := I) (M := M)
    g₀ T 0 hδ hδZ g_bg
  refine h.congr (fun p _ => ?_)
  rfl


omit [SigmaCompactSpace M] in
theorem endomorphismTermField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g_bg : SmoothRiemannianMetric I M) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => deTurckLieEndoTermField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg) (δ := δ) (δ' := δ) := by
  have hC := deTurckLieCoeffField_metricPerturbationPath_jointContMDiff (I := I)
    g₀ T 0 hδ hδZ g_bg
  have hA := covariantDerivativeTermField_metricPerturbationPath_covariantJetJointSmoothness (I := I) (M := M)
    g₀ T hδ hδZ g_bg
  have hsub := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := 2) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (fun p : M × ℝ => (deTurckLieCoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1)
    (fun p : M × ℝ => (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1)
    hC hA
  refine hsub.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) p.1 t) ?_
  change (deTurckLieEndoTermField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1 =
    (deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1
      - (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1
  have hsplit : deTurckLieEndoTermField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg =
      deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg
        - deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).symm
  rw [hsplit, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]


omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGrad_smul_real (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) =
      c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_iteratedCovGrad_riemannianFiberNormSq_bound (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (F : SmoothCcTensor g₀ r s) :
    ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ (j : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
        ((iteratedCovGrad (I := I) g₀ r s j F).toSection x) ≤ c j := by
  have hex : ∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
        ((iteratedCovGrad (I := I) g₀ r s j F).toSection x) ≤ c :=
    fun j => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ r (s + j)
      (iteratedCovGrad (I := I) g₀ r s j F)
  choose c hc_nn hc using hex
  exact ⟨c, hc_nn, fun j x => hc j x⟩

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (j : ℕ)
    (A B : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((iteratedCovGrad (I := I) g r s j (A + B)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j A).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j B).toSection x) := by
  have hsec : (iteratedCovGrad (I := I) g r s j (A + B)).toSection x =
      (iteratedCovGrad (I := I) g r s j A).toSection x +
        (iteratedCovGrad (I := I) g r s j B).toSection x := by
    rw [iteratedCovGrad_add, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  exact riemannianFiberNormSq_add_le (I := I) (M := M) g r (s + j) x _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniOperatorFieldComposition_sub_right (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ : SmoothCcTensor g b c) (W₁ W₂ : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g a b c Φ (W₁ - W₂) =
      ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₁ - ccOperatorFieldComp (I := I) (M := M) g a
        b c Φ W₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₁ -
        ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₂).toSection x) =
      (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₁).toSection x -
        (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₂).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  rw [sub_apply]
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ (W₁ - W₂)).toSection x) D =
      ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from (W₁ - W₂).toSection x) D))
      from by
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₁).toSection x) D =
      ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W₁.toSection x) D)) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g a b c Φ W₂).toSection x) D =
      ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W₂.toSection x) D)) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [show ((W₁ - W₂).toSection x) = W₁.toSection x - W₂.toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  rw [show ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from
      W₁.toSection x - W₂.toSection x) D) =
      (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W₁.toSection x) D -
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from W₂.toSection x) D from rfl]
  rw [map_sub]

private def palatiniVFSec (g₁ gA gB : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (PDE.DeTurck.deTurckVF (I := I) g₁ gA : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) -
    (PDE.DeTurck.deTurckVF (I := I) g₁ gB : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniVFSec_apply (g₁ gA gB : SmoothRiemannianMetric I M) (b : M) :
    palatiniVFSec (I := I) (M := M) g₁ gA gB b =
      (PDE.DeTurck.deTurckVF (I := I) g₁ gA :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b -
        (PDE.DeTurck.deTurckVF (I := I) g₁ gB :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b := by
  rw [palatiniVFSec, ContMDiffSection.coe_sub, Pi.sub_apply]

def palatiniXiFix (g₀ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg

private def palatiniOmegaAtConnectionMetric (g₀ g₁ gc : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (cometricDoubleTraceCastG0 (I := I) g₀ g₁)
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc)

def palatiniOmega (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (cometricDoubleTraceCastG0 (I := I) g₀ g₁)
    (palatiniXiFix (I := I) (M := M) g₀ g_bg)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmega_eq_sub (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    palatiniOmega (I := I) (M := M) g₀ g₁ g_bg =
      palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ g_bg - palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ g₀ := by
  rw [palatiniOmegaAtConnectionMetric, palatiniOmegaAtConnectionMetric, ← palatiniOperatorFieldComposition_sub_right, palatiniOmega]
  congr 1
  rw [palatiniXiFix]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniUnitModel_sub (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g₀ 0 s) (x : M) :
    unitModel (I := I) (M := M) g₀ s (A - B) x =
      unitModel (I := I) (M := M) g₀ s A x - unitModel (I := I) (M := M) g₀ s B x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SSpace.toModel_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniUnitModel_add (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g₀ 0 s) (x : M) :
    unitModel (I := I) (M := M) g₀ s (A + B) x =
      unitModel (I := I) (M := M) g₀ s A x + unitModel (I := I) (M := M) g₀ s B x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, Tensor0SSpace.toModel_add]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniConnectionDifferenceLoweredCc_unitModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceCovector (I := I) g₀ g₁ x) := by
  rw [unitModel]
  rw [show (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceField (I := I) g₀ g₁ x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma palatiniConnectionDifferenceLoweredCc_unitModel_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x m =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [palatiniConnectionDifferenceLoweredCc_unitModel]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma unitModel_metricLoweredConnectionDifferenceCoefficient_sub_apply (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc) x m =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ gc x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [palatiniUnitModel_sub, sub_apply,
    palatiniConnectionDifferenceLoweredCc_unitModel_apply, palatiniConnectionDifferenceLoweredCc_unitModel_apply]
  rw [show g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) -
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) gc g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) -
          PDE.DeTurck.connectionDifference (I := I) gc g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) from by
    rw [map_sub, sub_apply]]
  rw [connectionDifference_endpoint_cocycle (I := I) g₀ g₁ gc x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmegaAtConnectionMetric_toSection_unit (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ gc).toSection x)
      (unitTensor (I := I) (M := M) x) =
      cometricDoubleTraceFib (I := I) g₁ 1 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc).toSection x)
          (unitTensor (I := I) (M := M) x)) := by
  rw [palatiniOmegaAtConnectionMetric, operatorFieldComposition_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmegaAtConnectionMetric_unitModel_apply (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 1 (palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ gc) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x ((PDE.DeTurck.deTurckVF (I := I) g₁ gc :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) z := by
  classical
  rw [unitModel, palatiniOmegaAtConnectionMetric_toSection_unit]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc).toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  have hdiag := cometricDoubleTraceFib_eq_orthoFrame_diag (I := I) g₁ 1 x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) D
  rw [hdiag]
  rw [show Tensor0SSpace.toModel
        (∑ i : Fin (Module.finrank ℝ E),
          tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x)) from
    map_sum (tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1 x) _ _]
  rw [sum_apply]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ gc x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z := by
    intro i
    rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
        (smoothOrthoFrame (I := I) g₁ x i x))
      (v0 := smoothOrthoFrame (I := I) g₁ x i x)
      (vs := fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z)]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := D) (v0 := smoothOrthoFrame (I := I) g₁ x i x)
      (vs := Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x i x))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z))]
    have hm : Tensor0SSpace.toModel D
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x))
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z))) =
        unitModel (I := I) (M := M) g₀ 3
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x z] := by
      rw [unitModel, ← hD]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hm, unitModel_metricLoweredConnectionDifferenceCoefficient_sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ gc x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z) =
      g₀.inner x (∑ i : Fin (Module.finrank ℝ E),
        PDE.DeTurck.connectionDifference (I := I) g₁ gc x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z from by
    rw [map_sum, sum_apply]]
  rw [← PDE.DeTurck.deTurckVF_eq_orthoFrame_trace (I := I) g₁ gc x]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniOmega_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) z := by
  rw [palatiniOmega_eq_sub, palatiniUnitModel_sub, sub_apply,
    palatiniOmegaAtConnectionMetric_unitModel_apply, palatiniOmegaAtConnectionMetric_unitModel_apply, palatiniVFSec_apply]
  rw [map_sub, sub_apply]

def palatiniAlphaA (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
    (covGrad (I := I) (M := M) g₀ 0 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg))

def palatiniCA (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 :=
  cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
    (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))

def palatiniAlphaB (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2 (palatiniCA (I := I) (M := M) g₀ g₁)
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)

def palatiniAlpha (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg + palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma palatiniTensor0SCovDeriv01_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 1 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 1 V x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀) V x v)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          (fun i => Fin.elim0 i)) =
      directionalDeriv (I := I)
          (fun b : M =>
            Tensor0SSpace.toModel (V b)
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
                (fun i => Fin.elim0 i))) x v
        - Tensor0SSpace.toModel (V x)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x v))
              (fun i => Fin.elim0 i)) := by
  classical
  have hpeel := tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 V hV Y v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.toModel
      (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g₀)
        (fun y : M => Tensor0SNabla.curriedSection I M V y (Y y)) x v)
      (fun i => Fin.elim0 i) =
      directionalDeriv (I := I)
        (fun b : M =>
          Tensor0SSpace.toModel (V b)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
              (fun i => Fin.elim0 i))) x v := by
    rw [tensor0SCovariantDerivative_zero_toModel_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SNabla.curriedSection I M V b (Y b)) x v]
    have hfun : Tensor0SNabla.scalarFn I M
        (fun b : M => Tensor0SNabla.curriedSection I M V b (Y b)) =
        (fun b : M =>
          Tensor0SSpace.toModel (V b)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
              (fun i => Fin.elim0 i))) := by
      funext b
      rw [scalarFn_eq_toModel_elim0 (I := I) (M := M)]
      rw [Tensor0SNabla.curriedSection_apply (s := 0) (T := V)]
      rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
        (T := V b) (v0 := Y b) (vs := (fun i => Fin.elim0 i))]
    rw [hfun]
  rw [hpeel, hbase]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
  (g0FlatCLM cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniOmega_toSection_unit_eq_flat (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (unitTensor (I := I) (M := M) x) =
      g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hm : m = fun _ : Fin 1 => m 0 := by
    funext k; fin_cases k; rfl
  rw [hm]
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => m 0) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    change unitModel (I := I) (M := M) g₀ 1
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x (fun _ : Fin 1 => m 0) = _
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      palatiniOmega_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
  rw [hL]
  have hR : Tensor0SSpace.toModel
      (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
      (fun _ : Fin 1 => m 0) =
      cotangentToDual (I := I)
        (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    rw [Tensor0SSpace.toModel_apply_model_vector, cotangentToDual_apply]
  rw [hR, cotangentToDual_g0FlatCLM]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
  (g0FlatCLM cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniUnitEvalSection_bdOmega_toModel (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (b : M) (z : TangentSpace I b) :
    Tensor0SSpace.toModel (unitEvalSection (I := I) (M := M) g₀ 1
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) b)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      g₀.inner b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) z := by
  rw [unitEvalSection_apply]
  rw [show (unitZeroSec (I := I) (M := M) b) = unitTensor (I := I) (M := M) b from rfl]
  rw [palatiniOmega_toSection_unit_eq_flat]
  have h : Tensor0SSpace.toModel
      (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      cotangentToDual (I := I)
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b)) z := by
    rw [cotangentToDual_apply]
    change Tensor0SSpace.toModel
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
          (fun i => Fin.elim0 i)) =
      Tensor0SSpace.toModel
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) b z)
    congr 1
    funext k
    refine Fin.cases rfl (fun j => j.elim0) k
  rw [h, cotangentToDual_g0FlatCLM]

omit [SigmaCompactSpace M] in
private lemma palatiniAlphaA_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2 (palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] =
      g₀.inner x
        ((LeviCivita (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) u := by
  classical
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x u
  rw [palatiniAlphaA, domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w] : Fin 2 → E)
      ((Equiv.swap (0 : Fin 2) 1) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext i; fin_cases i <;> simp]
  rw [unitModel]
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x (unitTensor (I := I) (M := M) x)
    ![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u]]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 2 → E) 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x w from rfl]
  rw [show Matrix.vecTail
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 2 → E) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext k
    refine Fin.cases rfl (fun j => j.elim0) k]
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 0 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x w)]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show unitTensor (I := I) (M := M) x = unitZeroSec (I := I) (M := M) x from rfl]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g₀ 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x w]
  have hV : TensorSectionMDiffAt (I := I) 1
      (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) x :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 1
      (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) x).mdifferentiableAt (by simp)
  have hgen : (fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 1 I y from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection y)
        (unitZeroSec (I := I) (M := M) y)) =
      unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) := rfl
  rw [hgen]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 1 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        (fun i => Fin.elim0 i) from by
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hYx]; rfl]
  rw [palatiniTensor0SCovDeriv01_consEval_leibnizDefect (I := I) (M := M) g₀
    (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) hV Y w]
  have hscal : (fun b : M =>
      Tensor0SSpace.toModel
        (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) b)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
          (fun i => Fin.elim0 i))) =
      (fun b : M => g₀.inner b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) (Y b)) := by
    funext b
    exact palatiniUnitEvalSection_bdOmega_toModel (I := I) (M := M) g₀ g₁ g_bg b (Y b)
  rw [hscal, directionalDeriv_eq]
  have hlei := leibniz_inner (I := I) (M := M) g₀
    (V := fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) (W := fun b => Y b)
    (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀).contMDiff Y.contMDiff (x := x) w
  rw [hlei]
  rw [show Tensor0SSpace.toModel
      (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x w))
        (fun i => Fin.elim0 i)) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)
        ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x w) from
    palatiniUnitEvalSection_bdOmega_toModel (I := I) (M := M) g₀ g₁ g_bg x _]
  rw [hYx]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniInterior_product_toModel_eval (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → TangentSpace I x) :
    Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D)
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (w k)) =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (w k))) := by
  have h1 : Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) =
      Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
  (g0FlatCLM cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniAlphaB_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2 (palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) u := by
  classical
  rw [unitModel, palatiniAlphaB, operatorFieldComposition_toSection]
  rw [ContinuousLinearMap.comp_apply]
  rw [palatiniOmega_toSection_unit_eq_flat (I := I) (M := M) g₀ g₁ g_bg x]
  rw [palatiniCA, cometricRaiseSlot0Field_toSection]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D
    (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))]
  rw [inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)]
  have hinterior := palatiniInterior_product_toModel_eval (I := I) (M := M) (1 + 1) x
    (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) D ![u, w]
  change Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
        (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) D)
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w] = _ at hinterior
  rw [hinterior]
  have hDm : Tensor0SSpace.toModel D
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
        (fun k : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![u, w] : Fin 2 → TangentSpace I x) k))) =
      unitModel (I := I) (M := M) g₀ 3
        (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
    rw [unitModel, ← hD]
    rfl
  rw [hDm, domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x
        (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w] : Fin 3 → E)
        ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniLeviCivita_toFun_sub (g₀ : SmoothRiemannianMetric I M)
    (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (w : TangentSpace I x) :
    (LeviCivita (I := I) g₀).toFun (fun b => A b - B b) x w =
      (LeviCivita (I := I) g₀).toFun (fun b => A b) x w -
        (LeviCivita (I := I) g₀).toFun (fun b => B b) x w := by
  have hsub : (fun b : M => A b - B b) =
      (fun b : M => A b) + (fun b : M => ((-1 : ℝ) • B) b) := by
    funext b
    rw [Pi.add_apply, ContMDiffSection.coe_smul, Pi.smul_apply, neg_one_smul,
      sub_eq_add_neg]
  have hadd := (LeviCivita (I := I) g₀).isCovariantDerivativeOnUniv.add
    (σ := fun b : M => A b) (σ' := fun b : M => ((-1 : ℝ) • B) b) (x := x)
    (A.mdifferentiableAt (x := x)) (((-1 : ℝ) • B).mdifferentiableAt (x := x))
  have hsmul := (LeviCivita (I := I) g₀).isCovariantDerivativeOnUniv.smul_const
    (σ := fun b : M => B b) (a := (-1 : ℝ)) (x := x) (B.mdifferentiableAt (x := x))
  have hcoe : (fun b : M => ((-1 : ℝ) • B) b) = (-1 : ℝ) • (fun b : M => B b) := by
    funext b
    rw [ContMDiffSection.coe_smul]
  rw [hsub, hadd]
  rw [hcoe, hsmul]
  rw [add_apply, smul_apply, neg_one_smul,
    sub_eq_add_neg]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniWEndo_eq_covDeriv_add_connectionDifference (g₀ g₁ gc : SmoothRiemannianMetric I M)
    (x : M) (w : TangentSpace I x) :
    deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ gc x w =
      (LeviCivita (I := I) g₀).toFun
          (fun b => (PDE.DeTurck.deTurckVF (I := I) g₁ gc :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w +
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ gc :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w := by
  have hcd := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₀
    (σ := fun b => (PDE.DeTurck.deTurckVF (I := I) g₁ gc :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) (x := x)
    (PDE.DeTurck.deTurckVF (I := I) g₁ gc :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt w
  have hEndo : deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ gc x w =
      (LeviCivita (I := I) g₁).toFun
        (fun b => (PDE.DeTurck.deTurckVF (I := I) g₁ gc :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w := rfl
  rw [hEndo, hcd]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniWEndo_sub_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) :
    deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w =
      (LeviCivita (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w +
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w := by
  rw [palatiniWEndo_eq_covDeriv_add_connectionDifference (I := I) (M := M) g₀ g₁ g_bg x w,
    palatiniWEndo_eq_covDeriv_add_connectionDifference (I := I) (M := M) g₀ g₁ g₀ x w]
  have hLC : (LeviCivita (I := I) g₀).toFun
      (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w =
      (LeviCivita (I := I) g₀).toFun
          (fun b => (PDE.DeTurck.deTurckVF (I := I) g₁ g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w -
        (LeviCivita (I := I) g₀).toFun
          (fun b => (PDE.DeTurck.deTurckVF (I := I) g₁ g₀ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w := by
    have h := palatiniLeviCivita_toFun_sub (I := I) (M := M) g₀
      (PDE.DeTurck.deTurckVF (I := I) g₁ g_bg :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (PDE.DeTurck.deTurckVF (I := I) g₁ g₀ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x w
    rw [← h]
    rfl
  have hcd : PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
      (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w -
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w := by
    rw [palatiniVFSec_apply, map_sub, sub_apply]
  rw [hLC, hcd]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
lemma palatiniCotangentToDual_slotInsertEndoFib (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (om : Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    cotangentToDual (I := I)
        (slotInsertEndoFib (I := I) (M := M) 1 0 x Λ om) w =
      cotangentToDual (I := I) om (Λ w) := by
  rw [cotangentToDual_apply, cotangentToDual_apply]
  rw [show (slotInsertEndoFib (I := I) (M := M) 1 0 x Λ om) (fun _ : Fin 1 => w)
      = Tensor0SSpace.toModel (slotInsertEndoFib (I := I) (M := M) 1 0 x Λ om)
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from by
    rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Function.update
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) 0
        (tangentLinearMapToModel Λ
          (tangentSpaceModelContinuousLinearEquiv (I := I) x w)) =
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ w)) from by
    funext k
    fin_cases k
    change tangentLinearMapToModel Λ
        (tangentSpaceModelContinuousLinearEquiv (I := I) x w) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ w)
    rw [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]]
  rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma palatiniCotangentToDual_cometricRaise_bdAlpha
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg)).toSection x) om) w =
      unitModel (I := I) (M := M) g₀ 2 (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om),
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  rw [cotangentToDual_apply]
  rw [cometricRaiseSlot0Field_toSection]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
            (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
      Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
            (unitTensor (I := I) (M := M) x)))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from by
    rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
  rw [palatiniInterior_product_toModel_eval (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
        (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w)]
  rw [unitModel]
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun j' => j'.elim0) j
    rfl

omit [SigmaCompactSpace M] in
theorem palatiniWEndoInsert_sub_eq_cometricRaise
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg -
        deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀ =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  apply tensorRSSpace_ext 1 1 x
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [palatiniCotangentToDual_cometricRaise_bdAlpha (I := I) (M := M) g₀ g₁ g_bg x om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        ((deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg).toSection x -
          (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀).toSection x)) om =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg).toSection x) om -
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀).toSection x) om from rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg).toSection x) om =
      slotInsertEndoFib (I := I) (M := M) 1 0 x
        (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om from rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀).toSection x) om =
      slotInsertEndoFib (I := I) (M := M) 1 0 x
        (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om from rfl]
  rw [show cotangentToDual (I := I)
        (slotInsertEndoFib (I := I) (M := M) 1 0 x
            (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om -
          slotInsertEndoFib (I := I) (M := M) 1 0 x
            (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om) w =
      cotangentToDual (I := I)
          (slotInsertEndoFib (I := I) (M := M) 1 0 x
            (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om) w -
        cotangentToDual (I := I)
          (slotInsertEndoFib (I := I) (M := M) 1 0 x
            (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om) w from by
    rw [show cotangentToDual (I := I)
          (slotInsertEndoFib (I := I) (M := M) 1 0 x
              (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om -
            slotInsertEndoFib (I := I) (M := M) 1 0 x
              (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om) =
        cotangentToDualLinear (I := I) (x := x)
          (slotInsertEndoFib (I := I) (M := M) 1 0 x
              (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om -
            slotInsertEndoFib (I := I) (M := M) 1 0 x
              (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om) from rfl]
    rw [map_sub]
    rfl]
  rw [palatiniCotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om w]
  rw [palatiniCotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om w]
  rw [show cotangentToDual (I := I) om (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w) -
        cotangentToDual (I := I) om (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w) =
      cotangentToDual (I := I) om
        (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w) from by
    rw [show cotangentToDual (I := I) om
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w) =
        cotangentToDualLinear (I := I) (x := x) om
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w)
        from rfl]
    rw [map_sub]
    rfl]
  rw [palatiniWEndo_sub_eq (I := I) (M := M) g₀ g₁ g_bg x w]
  rw [palatiniAlpha, palatiniUnitModel_add, add_apply,
    palatiniAlphaA_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w,
    palatiniAlphaB_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w]
  rw [show cotangentToDual (I := I) om
        ((LeviCivita (I := I) g₀).toFun
            (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w +
          PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) =
      cotangentToDual (I := I) om
          ((LeviCivita (I := I) g₀).toFun
            (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) +
        cotangentToDual (I := I) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) from by
    rw [show ∀ v : TangentSpace I x, cotangentToDual (I := I) om v =
        cotangentToDualLinear (I := I) (x := x) om v from fun v => rfl]
    exact map_add _ _ _]
  rw [show cotangentToDual (I := I) om
        ((LeviCivita (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) =
      g₀.inner x (inverseMetricSharpFib (I := I) g₀ x om)
        ((LeviCivita (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) from by
    rw [show cotangentToDual (I := I) om
          ((LeviCivita (I := I) g₀).toFun
            (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) =
        cotangentToDualLinear (I := I) (x := x) om
          ((LeviCivita (I := I) g₀).toFun
            (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) from rfl]
    exact (inverseMetricSharpFib_inner (I := I) g₀ x om _).symm]
  rw [show cotangentToDual (I := I) om
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) =
      g₀.inner x (inverseMetricSharpFib (I := I) g₀ x om)
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) from by
    rw [show cotangentToDual (I := I) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) =
        cotangentToDualLinear (I := I) (x := x) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) from rfl]
    exact (inverseMetricSharpFib_inner (I := I) g₀ x om _).symm]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    ((LeviCivita (I := I) g₀).toFun
      (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w),
    g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w)]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermAlgebra.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_zero)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
lemma iteratedCovGrad_succ_cometricDoubleTraceField_eq_zero (g₀ : SmoothRiemannianMetric I M) (s m : ℕ) :
    iteratedCovGrad (I := I) g₀ (s + 2) s (m + 1)
      (cometricDoubleTraceField (I := I) g₀ s) = 0 := by
  induction m with
  | zero =>
      rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
      exact cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ s
  | succ m' ih =>
      rw [iteratedCovGrad_succ, ih, covGrad_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniRiemannianFiberNormSq_zero_toSection (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x
      ((0 : SmoothCcTensor g₀ r s).toSection x) = 0 := by
  rw [show ((0 : SmoothCcTensor g₀ r s).toSection x) = (0 : TensorRSSpace r s I x) from by
    rw [SmoothCcTensor.toSection_zero]; rfl]
  exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ r s x

private theorem palatiniCometricCastG0_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + j) x
            ((iteratedCovGrad (I := I) g₀ 3 1 j
              (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x) ≤
          C j * Combinatorics.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (j + 1) := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cfix, hcfix_nn, hcfix⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 3 1
    (cometricDoubleTraceField (I := I) g₀ 1)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun j => 2 * cfix 0 +
      2 * (diagonalGridGrowthFactor (E := E) j *
        (cfix 0 * ∑ l ∈ Finset.range (j + 1), fr ^ 2 * CD l)),
    fun j => by
      have h1 := hcfix_nn 0
      have h2 : 0 ≤ diagonalGridGrowthFactor (E := E) j *
          (cfix 0 * ∑ l ∈ Finset.range (j + 1), fr ^ 2 * CD l) :=
        mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j) (mul_nonneg (hcfix_nn 0)
          (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hCD_nn l)))
      linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hW1 : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (j + 1) :=
    Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by linarith
  rw [cometricCastG0_eq_doubleTrace_add_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 3 1 j
    (cometricDoubleTraceField (I := I) g₀ 1)
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 (cometricDoubleTraceField (I := I) g₀ 1)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))
    x) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + j) x
      ((iteratedCovGrad (I := I) g₀ 3 1 j
        (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) ≤ cfix 0 := by
    match j with
    | 0 => exact hcfix 0 x
    | (m + 1) =>
        rw [iteratedCovGrad_succ_cometricDoubleTraceField_eq_zero (I := I) (M := M) g₀ 1 m]
        rw [palatiniRiemannianFiberNormSq_zero_toSection]
        exact hcfix_nn 0
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + j) x
      ((iteratedCovGrad (I := I) g₀ 3 1 j
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 (cometricDoubleTraceField (I := I) g₀ 1)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) j * (cfix 0 * ∑ l ∈ Finset.range (j + 1), fr ^ 2 * CD l)) *
        Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ j 3 3 1
      (cometricDoubleTraceField (I := I) g₀ 1)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) x) ?_
    have hzero : ∀ i' ∈ Finset.range (j + 1), i' ≠ 0 →
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
            ((iteratedCovGrad (I := I) g₀ 3 1 i'
              (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
              ((iteratedCovGrad (I := I) g₀ 3 3 l
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) = 0 := by
      intro i' _ hi'0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'0
      rw [iteratedCovGrad_succ_cometricDoubleTraceField_eq_zero (I := I) (M := M) g₀ 1 m]
      rw [palatiniRiemannianFiberNormSq_zero_toSection, zero_mul]
    have hsum_eq : (∑ i' ∈ Finset.range (j + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
            ((iteratedCovGrad (I := I) g₀ 3 1 i'
              (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
              ((iteratedCovGrad (I := I) g₀ 3 3 l
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + 0) x
            ((iteratedCovGrad (I := I) g₀ 3 1 0
              (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - 0),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
              ((iteratedCovGrad (I := I) g₀ 3 3 l
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := by
      refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) ?_
      intro i' hi' hi'0
      exact hzero i' hi' hi'0
    rw [hsum_eq]
    have hslot : (∑ l ∈ Finset.range (j + 1 - 0),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
          ((iteratedCovGrad (I := I) g₀ 3 3 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) ≤
        (∑ l ∈ Finset.range (j + 1), fr ^ 2 * CD l) *
          Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
        rw [show j + 1 - 0 = j + 1 from rfl, Finset.sum_mul]
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_range] at hl
        refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 2
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) l x) ?_
        have h2 := hCD g₁ P htie hδ_le hδ0 hbound l x
        calc (Module.finrank ℝ E : ℝ) ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 1 1 l
                  (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
            ≤ fr ^ 2 * (CD l * ∑ n ∈ Finset.range (l + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n l,
                  ∏ m : Fin n, b (e m)) := by
              rw [← hfr_def]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (fr ^ 2 * CD l) * Combinatorics.antidiagonalTupleGrid b l := by
              rw [Combinatorics.antidiagonalTupleGrid]
              ring
          _ ≤ (fr ^ 2 * CD l) * Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by positivity) (hCD_nn l))
              exact Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
    have hfix0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + 0) x
        ((iteratedCovGrad (I := I) g₀ 3 1 0
          (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) ≤ cfix 0 := hcfix 0 x
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (j + 1 - 0),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
          ((iteratedCovGrad (I := I) g₀ 3 3 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (3 + l) x _
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hfix0 hslot hsum_nn (hcfix_nn 0)) (operatorFieldApplicationGdiag_nonneg (E := E) j)) ?_
    rw [← mul_assoc, ← mul_assoc]
    rw [mul_assoc (diagonalGridGrowthFactor (E := E) j) (cfix 0)]
  have hA' : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + j) x
      ((iteratedCovGrad (I := I) g₀ 3 1 j
        (cometricDoubleTraceField (I := I) g₀ 1)).toSection x) ≤
      cfix 0 * Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
    refine le_trans hA ?_
    nlinarith [hcfix_nn 0]
  have hB_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) j *
      (cfix 0 * ∑ l ∈ Finset.range (j + 1), fr ^ 2 * CD l) :=
    mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j) (mul_nonneg (hcfix_nn 0)
      (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hCD_nn l)))
  nlinarith [hA', hB, hW_nn, hcfix_nn 0]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniConnectionDifferenceSection_eq_cometricRaise (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceSection (I := I) g₁ g₀ =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (domDomCongrSection (I := I) g₀ (finRotate 3) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) := by
  apply Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [connectionDifferenceSection_toSection, cometricRaiseSlot0Field_toSection]
  apply tensorRSSpace_ext 1 2 x
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (domDomCongrSection (I := I) g₀ (finRotate 3)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      (unitTensor (I := I) (M := M) x) with hDdef
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) om) YZ =
      g₀.inner x u (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) := by
    rw [Tensor0SSpace.eval_eq, connectionDifferenceFib_apply_eval]
    rw [show om (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) =
        cotangentToDual (I := I) (x := x) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) from
      (cotangentToDual_apply (I := I) om _).symm]
    rw [show cotangentToDual (I := I) (x := x) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) =
        cotangentToDualLinear (I := I) (x := x) om
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) from rfl]
    rw [← inverseMetricSharpFib_inner (I := I) g₀ x om
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)), ← hu]
  have hRHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) := by
    rw [Tensor0SSpace.eval_eq, cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D om]
    rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D YZ : ℝ) =
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k)) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    rw [palatiniInterior_product_toModel_eval (I := I) (M := M) (1 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om) D YZ, ← hu]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ
  rw [hLHS, hRHS]
  have hum : unitModel (I := I) (M := M) g₀ 3
      (domDomCongrSection (I := I) g₀ (finRotate 3) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) x =
      Tensor0SSpace.toModel D := rfl
  rw [show Tensor0SSpace.toModel D
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) =
        unitModel (I := I) (M := M) g₀ 3
          (domDomCongrSection (I := I) g₀ (finRotate 3) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
            tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] from by
    rw [hum]; congr 1; funext k; fin_cases k <;> rfl]
  rw [domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] : Fin 3 → E)
      ((finRotate 3) i)) =
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1),
          tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext i; fin_cases i <;> rfl]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
  rw [g₀.symm x u (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1))]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma connection_difference_lowering_preserves_covariant_jet_norm_sq
    (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 1 2 n (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((iteratedCovGrad (I := I) g₀ 0 3 n
            (domDomCongrSection (I := I) g₀ (finRotate 3)
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x) :=
        (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
          (finRotate 3) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 1 2 n
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
              (domDomCongrSection (I := I) g₀ (finRotate 3)
                (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))).toSection x) :=
        (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ (finRotate 3)
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 1 2 n (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
        rw [palatiniConnectionDifferenceSection_eq_cometricRaise]

omit [SigmaCompactSpace M] in
private theorem palatiniCA_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 1 2 j
              (palatiniCA (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C j * Combinatorics.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (j + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  refine ⟨CA, hCA_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 1 2 j
        (palatiniCA (I := I) (M := M) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 3 j
          (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x) := by
    rw [palatiniCA]
    exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) j x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + j) x
      ((iteratedCovGrad (I := I) g₀ 0 3 j
        (domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 3 j
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (1 : Fin 3) 2) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) j x
  rw [h1, h2, connection_difference_lowering_preserves_covariant_jet_norm_sq (I := I) (M := M) g₀ g₁ j x]
  refine le_trans (hCA g₁ P htie hδ_le hδ0 hbound j x) ?_
  rw [show Combinatorics.antidiagonalTupleGridWindow b (j + 2) =
      ∑ k ∈ Finset.range (j + 2), Combinatorics.antidiagonalTupleGrid b k from rfl]

private theorem palatiniOmega_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 1 l
              (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 1) := by
  classical
  obtain ⟨Cg, hCg_nn, hCg⟩ := palatiniCometricCastG0_gridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨cxi, hcxi_nn, hcxi⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 3
    (palatiniXiFix (I := I) (M := M) g₀ g_bg)
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), Cg i' * ∑ l' ∈ Finset.range (l + 1 - i'), cxi l',
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCg_nn i')
        (Finset.sum_nonneg fun l' _ => hcxi_nn l')), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (l + 1) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (l + 1)
  rw [palatiniOmega]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ l 0 3 1
    (cometricDoubleTraceCastG0 (I := I) g₀ g₁)
    (palatiniXiFix (I := I) (M := M) g₀ g_bg) x) ?_
  have hcell : ∀ i' ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
          ((iteratedCovGrad (I := I) g₀ 3 1 i'
            (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x) *
        ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 3 l'
              (palatiniXiFix (I := I) (M := M) g₀ g_bg)).toSection x) ≤
      (Cg i' * ∑ l' ∈ Finset.range (l + 1 - i'), cxi l') *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
        ((iteratedCovGrad (I := I) g₀ 3 1 i'
          (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x) ≤
        Cg i' * Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by
      refine le_trans (hCg g₁ P htie hδ_le hδ0 hbound i' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCg_nn i')
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (palatiniXiFix (I := I) (M := M) g₀ g_bg)).toSection x)) ≤
        ∑ l' ∈ Finset.range (l + 1 - i'), cxi l' :=
      Finset.sum_le_sum fun l' _ => hcxi l' x
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (palatiniXiFix (I := I) (M := M) g₀ g_bg)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l') x _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
            ((iteratedCovGrad (I := I) g₀ 3 1 i'
              (cometricDoubleTraceCastG0 (I := I) g₀ g₁)).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 3 l'
                (palatiniXiFix (I := I) (M := M) g₀ g_bg)).toSection x)
        ≤ (Cg i' * Combinatorics.antidiagonalTupleGridWindow b (l + 1)) *
            ∑ l' ∈ Finset.range (l + 1 - i'), cxi l' :=
          mul_le_mul hA1 hA2 hsum_nn (mul_nonneg (hCg_nn i') hW_nn)
      _ = (Cg i' * ∑ l' ∈ Finset.range (l + 1 - i'), cxi l') *
            Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private theorem palatiniAlphaA_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 2 i
              (palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨Cω, hCω_nn, hCω⟩ := palatiniOmega_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun i => Cω (i + 1), fun i => hCω_nn (i + 1), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  rw [palatiniAlphaA]
  rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1)
    (covGrad (I := I) (M := M) g₀ 0 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) i x]
  rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 1 i
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x]
  exact hCω g₁ P htie hδ_le hδ0 hbound (i + 1) x

private theorem palatiniAlphaB_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 0 2 i
              (palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := palatiniCA_gridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨Cω, hCω_nn, hCω⟩ := palatiniOmega_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), CA i' * ∑ l' ∈ Finset.range (i + 1 - i'),
        Cω l' * Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l',
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCA_nn i')
        (Finset.sum_nonneg fun l' _ => mul_nonneg (hCω_nn l')
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (i + 2) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  rw [palatiniAlphaB]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 0 1 2
    (palatiniCA (I := I) (M := M) g₀ g₁)
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 1 2 i'
            (palatiniCA (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l' ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 1 l'
              (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
      (CA i' * ∑ l' ∈ Finset.range (i + 1 - i'),
        Cω l' * Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l') *
        Combinatorics.antidiagonalTupleGridWindow b (i + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 1 2 i'
          (palatiniCA (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CA i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 2) :=
      hCA g₁ P htie hδ_le hδ0 hbound i' x
    have hA2 : (∑ l' ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 1 l'
            (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
        ∑ l' ∈ Finset.range (i + 1 - i'),
          Cω l' * Combinatorics.antidiagonalTupleGridWindow b (l' + 1) :=
      Finset.sum_le_sum fun l' _ => hCω g₁ P htie hδ_le hδ0 hbound l' x
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 1 l'
            (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (1 + l') x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CA i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 2) :=
      mul_nonneg (hCA_nn i') (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 2))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (CA i' * ∑ l' ∈ Finset.range (i + 1 - i'),
        Cω l' * Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l') *
        Combinatorics.antidiagonalTupleGridWindow b (i + 2) =
        ∑ l' ∈ Finset.range (i + 1 - i'),
          (CA i' * (Cω l' * Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l')) *
            Combinatorics.antidiagonalTupleGridWindow b (i + 2) from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l' hl' => ?_
    rw [Finset.mem_range] at hl'
    have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 2) *
        Combinatorics.antidiagonalTupleGridWindow b (l' + 1) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l' *
          Combinatorics.antidiagonalTupleGridWindow b (i' + 1 + l' + 1) := by
      have h := Combinatorics.antidiagonalTupleGridWindow_mul_le b hb (i' + 1) l'
      rw [show i' + 1 + 1 = i' + 2 from rfl] at h
      exact h
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + 1 + l' + 1) ≤
        Combinatorics.antidiagonalTupleGridWindow b (i + 2) :=
      Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    calc CA i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 2) *
          (Cω l' * Combinatorics.antidiagonalTupleGridWindow b (l' + 1))
        = (CA i' * Cω l') * (Combinatorics.antidiagonalTupleGridWindow b (i' + 2) *
            Combinatorics.antidiagonalTupleGridWindow b (l' + 1)) := by ring
      _ ≤ (CA i' * Cω l') * (Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l' *
            Combinatorics.antidiagonalTupleGridWindow b (i' + 1 + l' + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hCA_nn i') (hCω_nn l')
      _ ≤ (CA i' * Cω l') * (Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l' *
            Combinatorics.antidiagonalTupleGridWindow b (i + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hCA_nn i') (hCω_nn l'))
          refine mul_le_mul_of_nonneg_left hmono ?_
          exact Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _
      _ = (CA i' * (Cω l' * Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 1) l')) *
            Combinatorics.antidiagonalTupleGridWindow b (i + 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private theorem palatiniWEndoInsertDiff_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i
              (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg -
                deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨CAa, hCAa_nn, hCAa⟩ := palatiniAlphaA_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨CAb, hCAb_nn, hCAb⟩ := palatiniAlphaB_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun i => 2 * CAa i + 2 * CAb i,
    fun i => by have h1 := hCAa_nn i; have h2 := hCAb_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  rw [palatiniWEndoInsert_sub_eq_cometricRaise (I := I) (M := M) g₀ g₁ g_bg]
  rw [riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
    (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg) i x]
  rw [palatiniAlpha]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 2 i
    (palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg)
    (palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg) x) ?_
  have h1 := hCAa g₁ P htie hδ_le hδ0 hbound i x
  have h2 := hCAb g₁ P htie hδ_le hδ0 hbound i x
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (i + 2) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  nlinarith [h1, h2, hW_nn,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 2 i
        (palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg)).toSection x),
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 2 i
        (palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg)).toSection x)]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem palatiniDLb_eq_slotInsert_sum
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
            (Equiv.swap (0 : Fin 2) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
            (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                  (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
              (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
            (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                  (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
              (Equiv.swap (0 : Fin 2) 1)).toSection x) D)
      = (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
            (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x) D
        + (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                  (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
              (Equiv.swap (0 : Fin 2) 1)).toSection x) D from rfl]
  rw [Tensor0SSpace.toModel_add, add_apply]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D
      = deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x D from rfl]
  rw [deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) g₁ g_bg x D m]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x) D
      = slotInsertEndoFib (I := I) (M := M) 2 0 x
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) D from rfl]
  rw [slotInsertEndoFib_apply_eval (I := I) (M := M) 2 0 x
    (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) D m]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D
      = reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg))).toSection x) D from rfl]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg))).toSection x) D]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
            (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg))).toSection x)
      = (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
            ((endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
              (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x)) from by
    rw [rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
    ((endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
      (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x)
    (Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel D)))]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)).toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel D)))
      = slotInsertEndoFib (I := I) (M := M) 2 0 x
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x)
          (Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
              (Tensor0SSpace.toModel D))) from rfl]
  rw [slotInsertEndoFib_apply_eval (I := I) (M := M) 2 0 x
    (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x)
    (Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel D)))
    (fun i => m ((Equiv.swap (0 : Fin 2) 1) i))]
  rw [Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  have harg : (fun k => Function.update (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
        (tangentLinearMapToModel
          (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x)
          ((fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0))
        ((Equiv.swap (0 : Fin 2) 1) k))
      = Function.update m 1
          (tangentLinearMapToModel
            (deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) (m 1)) := by
    funext k
    fin_cases k <;> rfl
  rw [harg]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSlotInsertEndoCc_sub (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    endoSlotZeroCcTensor (I := I) (M := M) g₀ s A - endoSlotZeroCcTensor (I := I) (M := M) g₀ s B =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ s (A - B) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro D
  simp only [slotInsertEndoCc_toSection]
  rw [show ((A - B) x) = A x - B x from by rw [ContMDiffSection.coe_sub]; rfl]
  rw [slotInsertEndoFib_sub_left]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniReindexSwap_sub (g₀ : SmoothRiemannianMetric I M)
    (X Y : SmoothCcTensor g₀ 2 2) :
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
        (Equiv.swap (0 : Fin 2) 1) -
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
        (Equiv.swap (0 : Fin 2) 1) =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) (X - Y))
        (Equiv.swap (0 : Fin 2) 1) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  rw [show ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
        (Equiv.swap (0 : Fin 2) 1) -
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
        (Equiv.swap (0 : Fin 2) 1)).toSection x) =
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
        (Equiv.swap (0 : Fin 2) 1)).toSection x -
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
        (Equiv.swap (0 : Fin 2) 1)).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  have hpt : ∀ (Z : SmoothCcTensor g₀ 2 2),
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Z)
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from Z.toSection x)
          (Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
              (Tensor0SSpace.toModel D))))
        (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) := by
    intro Z
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Z)
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              Z).toSection x) D from rfl]
    rw [reindexCoefficientInputSlotsFiber_apply]
    rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          Z).toSection x) =
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
            (Z.toSection x)) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show Tensor0SSpace.toModel
      (((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
          (Equiv.swap (0 : Fin 2) 1)).toSection x -
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m -
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D) m from by
    rw [show (((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
          (Equiv.swap (0 : Fin 2) 1)).toSection x -
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) X)
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D) -
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1) Y)
            (Equiv.swap (0 : Fin 2) 1)).toSection x) D) from rfl]
    rw [Tensor0SSpace.toModel_sub, sub_apply]]
  rw [hpt X, hpt Y, hpt (X - Y)]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from (X - Y).toSection x)
      (Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
          (Tensor0SSpace.toModel D)))) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from X.toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel D)))) -
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from Y.toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
            (Tensor0SSpace.toModel D)))) from by
    rw [show ((X - Y).toSection x) = X.toSection x - Y.toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rfl]
  rw [Tensor0SSpace.toModel_sub, sub_apply]

private def palatiniWEndoSecDiff (g₁ g_bg g₀' : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg -
    deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀'

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem palatiniDLbDiff_eq_slotInsert_sum
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀ =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀)))
            (Equiv.swap (0 : Fin 2) 1) := by
  rw [palatiniDLb_eq_slotInsert_sum (I := I) (M := M) g₀ g₁ g_bg,
    palatiniDLb_eq_slotInsert_sum (I := I) (M := M) g₀ g₁ g₀]
  rw [show (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
            (Equiv.swap (0 : Fin 2) 1))
      - (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)))
            (Equiv.swap (0 : Fin 2) 1)) =
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
        - endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀))
      + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)))
            (Equiv.swap (0 : Fin 2) 1)
        - reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)))
            (Equiv.swap (0 : Fin 2) 1)) from by abel]
  rw [palatiniSlotInsertEndoCc_sub (I := I) (M := M) g₀ 1
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)]
  rw [palatiniReindexSwap_sub (I := I) (M := M) g₀
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
      (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg))
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
      (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀))]
  rw [palatiniSlotInsertEndoCc_sub (I := I) (M := M) g₀ 1
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniSlotInsertZero_bdWEndoSecDiff (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀) =
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg -
        deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀ := by
  rw [deTurckVectorFieldCovariantDerivativeEndomorphismInsert, deTurckVectorFieldCovariantDerivativeEndomorphismInsert]
  rw [palatiniSlotInsertEndoCc_sub (I := I) (M := M) g₀ 0
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g_bg)
    (deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) g₁ g₀)]
  rfl

theorem palatiniEndoTermDiff_pointwise_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨CW, hCW_nn, hCW⟩ := palatiniWEndoInsertDiff_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 2 * (fr * CW i) + 2 * (fr * CW i),
    fun i => by have h := mul_nonneg hfr_nn (hCW_nn i); linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (i + 2) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  have hbase : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 1 i
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀))).toSection x) ≤
      CW i * Combinatorics.antidiagonalTupleGridWindow b (i + 2) := by
    rw [palatiniSlotInsertZero_bdWEndoSecDiff (I := I) (M := M) g₀ g₁ g_bg]
    exact hCW g₁ P htie hδ_le hδ0 hbound i x
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀))).toSection x) ≤
      fr * CW i * Combinatorics.antidiagonalTupleGridWindow b (i + 2) := by
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 1
      (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀) i x
    rw [pow_one] at h
    refine le_trans h ?_
    rw [← hfr_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbase hfr_nn
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
              (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀)))
          (Equiv.swap (0 : Fin 2) 1))).toSection x) ≤
      fr * CW i * Combinatorics.antidiagonalTupleGridWindow b (i + 2) := by
    have heq := riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 2
      (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
        (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀)) i x
    rw [heq]
    exact hA
  rw [palatiniDLbDiff_eq_slotInsert_sum (I := I) (M := M) g₀ g₁ g_bg]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 2 2 i _ _ x) ?_
  nlinarith [hA, hB,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
          (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀))).toSection x),
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
              (palatiniWEndoSecDiff (I := I) (M := M) g₁ g_bg g₀)))
          (Equiv.swap (0 : Fin 2) 1))).toSection x)]

theorem palatiniL2_tameEnvelope_of_gridWindow (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Kg : ℕ → ℝ, (∀ k, 0 ≤ Kg k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ) (C : ℝ), 0 ≤ C → ∀ (V : SmoothCcTensor g₀ 2 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i V).toSection x) ≤
          C * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2)) →
        ‖iteratedCovGrad (I := I) g₀ 2 2 i V‖ ^ 2 ≤
          (C * ∑ k ∈ Finset.range (i + 2), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨Kg, hKg_nn, ?_⟩
  intro P hPball i C hC V hpt
  have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpt' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 2 2 i V).toSection x) ≤
        C * ∑ k ∈ Finset.range (i + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
    intro x
    refine le_trans (hpt x) (le_of_eq ?_)
    congr 1
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ k ∈ Finset.range (i + 2),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum _
      (fun k hk => (hKg P hPball k).1)).const_mul C
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
    (iteratedCovGrad (I := I) g₀ 2 2 i V)
    (fun x => C * ∑ k ∈ Finset.range (i + 2),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
    hF_int hpt'
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k).1)]
  have hsum_le : ∑ k ∈ Finset.range (i + 2),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      (∑ k ∈ Finset.range (i + 2), Kg k) *
        (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    refine le_trans (hKg P hPball k).2 ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKg_nn k)
    have hsub : ∑ j ∈ Finset.range (k + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hk
      omega
    linarith
  calc C * ∑ k ∈ Finset.range (i + 2),
          (∫ x, ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
      ≤ C * ((∑ k ∈ Finset.range (i + 2), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hC
    _ = (C * ∑ k ∈ Finset.range (i + 2), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/EndomorphismTermBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CovariantDerivativeTerm.lean ======
section


open DifferentialGeometry.TensorMetric (coframeS coframeS_apply
  exists_tangent_orthonormalBasis_with_norm_sum fiberNormSqComponent riemannianFiberNormSq
  riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
lemma metricCauchySchwarzBound_nonneg (g₀ : SmoothRiemannianMetric I M) (x₀ : M)
    (P : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ) :
    0 ≤ δ := by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
    have : Nontrivial (TangentSpace I x₀) := by
      have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
        have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
        rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
      exact Module.nontrivial_of_finrank_pos hfr
    exact exists_ne 0
  have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
  have hbound := hδ x₀ v v
  have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
  have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
  by_contra hδc
  have hδc' : δ < 0 := lt_of_not_ge hδc
  have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
    have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
    exact mul_neg_of_neg_of_pos h1 hsqrt_pos
  linarith [le_trans habs_nn hbound]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma smoothCcTensor_norm_eq_zero_of_isEmpty [IsEmpty M] (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : SmoothCcTensor g₀ r s) : ‖V‖ = 0 := by
  rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
    MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]

def termPairTraceSlotPerm6 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![1, 3, 4, 5, 0, 2] : Fin 6 → Fin 6) i,
   fun i => (![4, 0, 5, 1, 2, 3] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

abbrev deTurckLieCovariantDerivativePairTracePermutation : Equiv.Perm (Fin 6) :=
  termPairTraceSlotPerm6

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma tensor0S_zero_rank_eq_smul_unitTensor (x : M) (t : Tensor0SSpace 0 I x) :
    t = (Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0)) • unitTensor (I := I) (M := M) x := by
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [show m = (fun i : Fin 0 => i.elim0 : Fin 0 → E) from by
    funext k
    exact k.elim0]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x)
      (fun i : Fin 0 => i.elim0) = 1 from by
    rw [unitTensor, Tensor0SSpace.toModel_ofModel]
    rfl]
  rw [smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniToModel_eq_eval {s : ℕ} {x : M} (T : Tensor0SSpace s I x)
    (m : Fin s → E) :
    Tensor0SSpace.toModel T m =
      Tensor0SSpace.eval T
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniTermSlotFib_apply_toModel {s : ℕ} {x : M}
    (Term : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (m : Fin (s + 1 + 1) → E) :
    Tensor0SSpace.toModel
        (bilinearSlotInsertCLM (I := I) (M := M) s x Term D) m =
      Tensor0SSpace.toModel
        (slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
          (Term ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) D)
        (Matrix.vecTail m) := by
  rw [palatiniToModel_eq_eval, termSlotFib_apply_eval]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma palatiniSlotExtendIter_two_toModel (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x)
    (u : Fin 6 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D) u =
      Tensor0SSpace.toModel D ![u 0, u 1] *
        unitModel (I := I) (M := M) g₀ 4 X x (fun k : Fin 4 => u (Fin.natAdd 2 k)) := by
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 5 x).symm
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 4 1 X).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D)) from rfl]
  have hkey1 := TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 5)
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 5 x).symm
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
        (slotExtendIter (I := I) (M := M) g₀ 0 4 1 X).toSection x).comp
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D)))
    (v0 := u 0) (vs := Matrix.vecTail u)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hkey1
  rw [show (Fin.cons (u 0) (Matrix.vecTail u) : Fin 6 → E) = u from by
    funext k
    refine Fin.cases rfl (fun i => rfl) k] at hkey1
  rw [← hkey1]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
        (slotExtendIter (I := I) (M := M) g₀ 0 4 1 X).toSection x).comp
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 4 x).symm
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))))) from rfl]
  rw [show (Matrix.vecTail u : Fin 5 → E) =
      Fin.cons (u 1) (fun k : Fin 4 => u (Fin.natAdd 2 k)) from by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rfl
    · change u (Fin.succ (Fin.succ i)) = u (Fin.natAdd 2 i)
      congr 1
      exact Fin.ext (by simp [Fin.succ, Fin.natAdd]; omega)]
  have hkey2 := TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 4)
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 4 x).symm
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x).comp
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))))))
    (v0 := u 1) (vs := fun k : Fin 4 => u (Fin.natAdd 2 k))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hkey2
  rw [← hkey2]
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x).comp
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))) from rfl]
  set t : Tensor0SSpace 0 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1)) with ht_def
  have htval : Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0) =
      Tensor0SSpace.toModel D ![u 0, u 1] := by
    rw [ht_def]
    have h1 := TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 0)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))) (v0 := u 1)
      (vs := fun i : Fin 0 => i.elim0)
    rw [h1]
    have h2 := TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1)
      (T := D) (v0 := u 0) (vs := Fin.cons (u 1) (fun i : Fin 0 => i.elim0))
    rw [h2]
    refine congrArg _ ?_
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    refine Fin.cases rfl (fun i2 => i2.elim0) i
  have hdecomp := tensor0S_zero_rank_eq_smul_unitTensor (I := I) (M := M) x t
  rw [htval] at hdecomp
  rw [hdecomp, map_smul]
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rfl

def cometricDoubleTraceCc (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    SmoothCcTensor g₀ (s + 2) s where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace (s + 2) s I x from cometricDoubleTraceFib (I := I) g₁ s x)
      contMDiff_toFun := cometricDoubleTraceFib_contMDiff (I := I) g₁ s }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma palatiniToModel_cons_sum_smul {n : ℕ}
    (Zm : Tensor0SModel (n + 1) ℝ E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons (∑ c, t c • u c) rest) =
      ∑ c, t c * Zm (Fin.cons (u c) rest) := by
  classical
  have h1 : ∀ v : E, (Fin.cons v rest : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) rest) 0 v := by
    intro v
    rw [Fin.update_cons_zero]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update (Fin.cons (0 : E) rest) 0 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update (Fin.cons (0 : E) rest) 0 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma palatiniToModel_cons_cons_sum_smul (_x : M) {n : ℕ}
    (Zm : Tensor0SModel (n + 2) ℝ E) (aa : E) (d : ℕ) (t : Fin d → ℝ)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons aa (Fin.cons (∑ c, t c • u c) rest)) =
      ∑ c, t c * Zm (Fin.cons aa (Fin.cons (u c) rest)) := by
  classical
  have h1 : ∀ v : E, (Fin.cons aa (Fin.cons v rest) : Fin (n + 2) → E) =
      Function.update (Fin.cons aa (Fin.cons (0 : E) rest)) 1 v := by
    intro v
    rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl]
    rw [← Fin.cons_update]
    rw [Fin.update_cons_zero]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update (Fin.cons aa (Fin.cons (0 : E) rest)) 1 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update (Fin.cons aa (Fin.cons (0 : E) rest)) 1 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
lemma palatiniOrthoFrame_center_repr (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    v = ∑ i : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x i x) v • smoothOrthoFrame (I := I) g x i x := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Nonempty (Fin (Module.finrank ℝ E)) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  set B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g x i x with hB_def
  have horth : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hlin : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hpair : g.inner x (∑ i, c i • B i) (B j) = 0 := by
      rw [hc]
      simp
    rw [map_sum, sum_apply] at hpair
    have hsimp : ∀ i, g.inner x (c i • B i) (B j) = c i * (if i = j then (1 : ℝ) else 0) := by
      intro i
      rw [map_smul, smul_apply, smul_eq_mul, horth i j]
    rw [Finset.sum_congr rfl (fun i _ => hsimp i)] at hpair
    have hcol : (∑ i, c i * (if i = j then (1 : ℝ) else 0)) = c j := by simp
    rw [hcol] at hpair
    exact hpair
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  set bB : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hlin hcard with hbB_def
  have hbB_coe : ∀ i, bB i = B i := by
    intro i
    rw [hbB_def]
    change (basisOfLinearIndependentOfCardEqFinrank hlin hcard :
        Fin (Module.finrank ℝ E) → TangentSpace I x) i = B i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrepr : ∀ (w : TangentSpace I x) (j : Fin (Module.finrank ℝ E)),
      bB.repr w j = g.inner x (B j) w := by
    intro w j
    conv_rhs => rw [← bB.sum_repr w]
    rw [map_sum]
    have hsimp : ∀ i, g.inner x (B j) (bB.repr w i • bB i) =
        bB.repr w i * (if j = i then (1 : ℝ) else 0) := by
      intro i
      rw [map_smul, smul_eq_mul, hbB_coe i, horth j i]
    rw [Finset.sum_congr rfl (fun i _ => hsimp i)]
    simp
  conv_lhs => rw [← bB.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrepr v i, hbB_coe i]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  metricComparisonEndomorphism_eq_diff_add_id inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM
  g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniG1_inner_metricComparisonEndomorphism_left (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x v) w = g₀.inner x v w := by
  rw [metricComparisonEndomorphism_apply]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x (g0FlatCLM (I := I) g₀ x v) w]
  rw [show cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₀ x v) w =
      cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x v) w from rfl]
  rw [cotangentToDual_g0FlatCLM]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  inverseMetricSharpFib_g0FlatCLM g0FlatCLM) in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniPureDT_eq_trace_fullRaised (g₀ g₁ : SmoothRiemannianMetric I M)
    (s : ℕ) :
    cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ s =
      ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (cometricDoubleTraceField (I := I) g₀ s)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro Z
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ s).toSection x) Z) mm =
      ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x)) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ s).toSection x) Z) =
        cometricDoubleTraceFib (I := I) g₁ s x Z from rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g₁ s x Z]
    rw [modelDoubleTrace_apply (E := E) s (cometricLmodel (I := I) g₁ x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) (Tensor0SSpace.toModel Z) mm]
  rw [hLHS]
  have hRHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) Z) mm =
      ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonEndomorphism (I := I) g₀ g₁ x
                (smoothOrthoFrame (I := I) g₀ x a x)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x a x)) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) Z) =
        cometricDoubleTraceFib (I := I) g₀ s x
          (slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) Z) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g₀ s x]
    rw [modelDoubleTrace_apply (E := E) s (cometricLmodel (I := I) g₀ x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        (slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) Z)) mm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slotInsertEndoFib_apply_eval]
    rw [Fin.update_cons_zero]
    rfl
  rw [hRHS]
  have hGrep : ∀ a : Fin (Module.finrank ℝ E),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (metricComparisonEndomorphism (I := I) g₀ g₁ x
            (smoothOrthoFrame (I := I) g₀ x a x)) =
        ∑ c : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x) (smoothOrthoFrame (I := I) g₁ x c x)) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x c x) := by
    intro a
    have h1 := palatiniOrthoFrame_center_repr (I := I) (M := M) g₁ x
      (metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x))
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    congr 1
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x c x)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x))]
    rw [palatiniG1_inner_metricComparisonEndomorphism_left (I := I) (M := M) g₀ g₁ x
      (smoothOrthoFrame (I := I) g₀ x a x) (smoothOrthoFrame (I := I) g₁ x c x)]
  symm
  calc (∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (metricComparisonEndomorphism (I := I) g₀ g₁ x
                (smoothOrthoFrame (I := I) g₀ x a x)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x a x)) mm)))
      = ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x)) *
          Tensor0SSpace.toModel Z
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x a x)) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hGrep a]
        exact palatiniToModel_cons_sum_smul (E := E) (Tensor0SSpace.toModel Z)
          (Module.finrank ℝ E)
          (fun c => g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x))
          (fun c => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x c x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x a x)) mm)
    _ = ∑ c : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x)) *
          Tensor0SSpace.toModel Z
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x a x)) mm)) :=
        Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank ℝ E),
          Tensor0SSpace.toModel Z
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x)) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsum := palatiniToModel_cons_cons_sum_smul (E := E) x (Tensor0SSpace.toModel Z)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x c x))
          (Module.finrank ℝ E)
          (fun a => g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x))
          (fun a => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x a x)) mm
        rw [← hsum]
        congr 2
        have hrep0 := palatiniOrthoFrame_center_repr (I := I) (M := M) g₀ x
          (smoothOrthoFrame (I := I) g₁ x c x)
        congr 1
        calc
          (∑ a : Fin (Module.finrank ℝ E),
              g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
                  (smoothOrthoFrame (I := I) g₁ x c x) •
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₀ x a x)) =
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (∑ a : Fin (Module.finrank ℝ E),
                  g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
                      (smoothOrthoFrame (I := I) g₁ x c x) •
                    smoothOrthoFrame (I := I) g₀ x a x) := by
                rw [map_sum]
                simp only [map_smul]
          _ = tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x c x) :=
              congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x) hrep0.symm

def cometricDoublePairTraceCoefficient
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 6 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 6 4 2
    (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 2)
    (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniPairTraceOp_apply_toModel (g₀ gm : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ gm)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) v =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x b x)] *
          unitModel (I := I) (M := M) g₀ 4 X x
            ![v 0, v 1, tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x b x)] := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 1, w 3] *
          unitModel (I := I) (M := M) g₀ 4 X x ![w 4, w 5, w 0, w 2] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr termPairTraceSlotPerm6
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) termPairTraceSlotPerm6
      ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [palatiniSlotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
      (fun i => w (termPairTraceSlotPerm6 i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ gm)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) =
      cometricDoubleTraceFib (I := I) gm 2 x
        (cometricDoubleTraceFib (I := I) gm 4 x Y) from by
    rw [hY_def]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) gm 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) gm x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) gm x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) gm 4 x Y))
    (fun j => (v j : E))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cometricDoubleTraceFib_toModel (I := I) gm 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) gm x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) gm x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) gm x b x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) gm x b x))
        (fun j => (v j : E))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hYval]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSlotInsertEndoCc_add (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    endoSlotZeroCcTensor (I := I) (M := M) g₀ s (A + B) =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x) =
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ s A).toSection x +
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [add_apply]
  simp only [slotInsertEndoCc_toSection]
  rw [show ((A + B) x) = A x + B x from by rw [ContMDiffSection.coe_add]; rfl]
  rw [slotInsertEndoFib_add_left, add_apply]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  metricComparisonEndomorphism_eq_diff_add_id inverseMetricSharpFib_g0FlatCLM g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniRaised_diff_split (g₀ g₁ : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ =
      metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
  apply ContMDiffSection.ext
  intro x
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x) =
      metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ x +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x from by
    rw [ContMDiffSection.coe_add]; rfl]
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply, add_apply]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ x) =
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
    from rfl]
  rw [metricComparisonEndomorphismField_apply]
  rw [metricComparisonEndomorphism_eq_diff_add_id (I := I) g₀ g₁ x v]
  rw [show metricComparisonEndomorphism (I := I) g₀ g₀ x v = v from by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  inverseMetricSharpFib_g0FlatCLM g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniEndoCovDeriv_fullRaised_id_zero (g₀ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x v) (Y x) = 0 := by
  have hLeib := endoCovariantDerivative_apply (I := I) (M := M) g₀
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) Y x v
  have hΛapp : (fun y : M => (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ y) (Y y)) =
      (fun y : M => Y y) := by
    funext y
    rw [metricComparisonEndomorphismField_apply]
    rw [show metricComparisonEndomorphism (I := I) g₀ g₀ y (Y y) = Y y from by
      rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]
  rw [hLeib, hΛapp]
  rw [metricComparisonEndomorphismField_apply]
  rw [show metricComparisonEndomorphism (I := I) g₀ g₀ x
      ((LeviCivita (I := I) g₀).toFun (fun y : M => Y y) x v) =
      (LeviCivita (I := I) g₀).toFun (fun y : M => Y y) x v from by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]
  rw [sub_self]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma palatiniCovGrad_slotInsert_fullRaised_id_zero (g₀ : SmoothRiemannianMetric I M) :
    covGrad (I := I) (M := M) g₀ 1 1
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 2 x
  intro m
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g₀ 1 1
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) x D m]
  rw [tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ 0
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show ((endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
          (m 0)) =
      (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact palatiniEndoCovDeriv_fullRaised_id_zero (I := I) (M := M) g₀ Y x
      (m 0)]
  rw [show slotInsertEndoFib (I := I) (M := M) (0 + 1) 0 x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (0 : ℝ) • (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from (zero_smul ℝ _).symm,
      slotInsertEndoFib_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniICG_slotInsert_fullRaised_id_succ_zero
    (g₀ : SmoothRiemannianMetric I M) (m : ℕ) :
    iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  induction m with
  | zero =>
      rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
      exact palatiniCovGrad_slotInsert_fullRaised_id_zero (I := I) (M := M) g₀
  | succ m' ih =>
      rw [iteratedCovGrad_succ, ih, covGrad_zero]

private theorem metricComparisonEndomorphismField_iteratedCovGrad_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ S : ℕ → ℝ, (∀ l, 0 ≤ S l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          Combinatorics.antidiagonalTupleGrid
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l * S l := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cid, hcid_nn, hcid⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  refine ⟨fun l => 2 * CD l + 2 * cid,
    fun l => by have := hCD_nn l; linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hgrid_nn : 0 ≤ Combinatorics.antidiagonalTupleGrid b l :=
    Combinatorics.antidiagonalTupleGrid_nonneg b hb l
  have hsplit : endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
    rw [palatiniRaised_diff_split (I := I) (M := M) g₀ g₁,
      palatiniSlotInsertEndoCc_add (I := I) (M := M) g₀ 0]
  rw [hsplit]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 1 l _ _ x) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      CD l * Combinatorics.antidiagonalTupleGrid b l := by
    refine le_trans (hCD g₁ T htie hδ_le hδ0 hbound l x) (le_of_eq ?_)
    rw [Combinatorics.antidiagonalTupleGrid]
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤
      cid * Combinatorics.antidiagonalTupleGrid b l := by
    match l with
    | 0 =>
        rw [iteratedCovGrad_zero]
        rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one]
        exact hcid x
    | (m + 1) =>
        rw [palatiniICG_slotInsert_fullRaised_id_succ_zero (I := I) (M := M) g₀ m]
        rw [palatiniRiemannianFiberNormSq_zero_toSection]
        exact mul_nonneg hcid_nn
          (Combinatorics.antidiagonalTupleGrid_nonneg b hb (m + 1))
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x)
      ≤ 2 * (CD l * Combinatorics.antidiagonalTupleGrid b l) +
          2 * (cid * Combinatorics.antidiagonalTupleGrid b l) := by
        have h1 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        linarith
    _ = Combinatorics.antidiagonalTupleGrid b l * (2 * CD l + 2 * cid) := by ring

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniSlotInsertZero_fullRaisedRev_eq_omRecover
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      omRecoverEndoCc (I := I) g₀ g₁ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)).toSection x) om =
      slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) om from rfl]
  rw [palatiniCotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (omRecoverEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) from by
    rw [omRecoverEndoCc_toSection]; rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [show (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) w =
      inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w) from by
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply]]
  rw [show cotangentToDual (I := I) om
        (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)) =
      cotangentToDualLinear (I := I) (x := x) om
        (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)) from rfl]
  rw [← inverseMetricSharpFib_inner (I := I) g₀ x om
    (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w))]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w))]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)
    (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [show cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x w)
        (inverseMetricSharpFib (I := I) g₀ x om) =
      cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x w)
        (inverseMetricSharpFib (I := I) g₀ x om) from rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [g₁.symm x w (inverseMetricSharpFib (I := I) g₀ x om)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem fullRev0_eq (g₀ g₁ : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      omRecoverEndoCc (I := I) g₀ g₁ :=
  palatiniSlotInsertZero_fullRaisedRev_eq_omRecover (I := I) (M := M) g₀ g₁

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmRecover_eq_idEndo_add_raise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    omRecoverEndoCc (I := I) g₀ g₁ =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  rw [show (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x =
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x +
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        ((endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x +
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)) om =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om +
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om from rfl]
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [show cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om +
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om) w +
        cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w from by
    rw [← cotangentToDualLinear_apply, ← cotangentToDualLinear_apply,
      ← cotangentToDualLinear_apply, map_add, LinearMap.add_apply]]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (omRecoverEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) from by
    rw [omRecoverEndoCc_toSection]; rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om =
      slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) om from rfl]
  rw [palatiniCotangentToDual_slotInsertEndoFib (I := I) (M := M) x
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) om w]
  rw [show (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) w = w from by
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]
  rw [show cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w from by
    rw [cotangentToDual_apply]
    rw [cometricRaiseSlot0Field_toSection]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
    rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om)
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
                (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
              (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om)
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
                (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
              (unitTensor (I := I) (M := M) x)))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from rfl]
    rw [palatiniInterior_product_toModel_eval (I := I) (M := M) (0 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
          (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
        (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w)]
    rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (unitTensor (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om))
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)) =
        unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om),
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] from by
      rw [unitModel]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cons_zero, Matrix.cons_val_zero]
      · simp only [Fin.cons_succ]
        fin_cases j
        rfl]
    have hunit := unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀
      (ccTensor02Symm (I := I) (M := M) g₀ T) x
      (inverseMetricSharpFib (I := I) g₀ x om) w
    change unitModel (I := I) (M := M) g₀ 2
        (ccTensor02Symm (I := I) (M := M) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om),
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] = _ at hunit
    rw [hunit, smoothCcTensorBilinForm_ccTensor02Symm]]
  rw [show cotangentToDual (I := I) om w =
      cotangentToDualLinear (I := I) (x := x) om w from rfl]
  rw [← inverseMetricSharpFib_inner (I := I) g₀ x om w]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om) w] at *
  rw [g₁.symm x (inverseMetricSharpFib (I := I) g₀ x om) w]
  rw [htie x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [g₀.symm x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [show ccTensorBilinSymm (I := I) g₀ T x w (inverseMetricSharpFib (I := I) g₀ x om) =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w from by
    rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
    ring]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem omRecover_add
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    omRecoverEndoCc (I := I) g₀ g₁ =
      slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  exact palatiniOmRecover_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma palatiniRiemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) := by
  have hsec : (iteratedCovGrad (I := I) g₀ 0 2 j (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection
    x =
      (1 / 2 : ℝ) • (iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x +
        (1 / 2 : ℝ) • (iteratedCovGrad (I := I) g₀ 0 2 j
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)).toSection x := by
    rw [iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g₀ T j, SmoothCcTensor.toSection_add]
    rw [show (((1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 j T).toSection +
        ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 j
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)).toSection) x =
        ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x +
          ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 j
            (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)).toSection x from rfl]
    rw [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_smul]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + j) x _ _) ?_
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + j) x,
    DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + j) x]
  have hperm := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1) T j x
  rw [hperm]
  ring_nf
  nlinarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_ccTensor02Symm_le_of_gFibreOpBound (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 0 2 x
    ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) e bse hnE hbse horth]
  have hcof : coframeS (I := I) (M := M) g₀ x 0 e = fun _ : Fin 0 → Fin n =>
      unitTensor (I := I) (M := M) x := by
    funext K
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro v
    rw [show Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 0 e K) v =
        coframeS (I := I) (M := M) g₀ x 0 e K v from rfl]
    rw [coframeS_apply (I := I) (M := M) g₀ x 0 e K v]
    rw [show Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x) v =
        unitTensor (I := I) (M := M) x v from rfl]
    rw [Fin.prod_univ_zero]
    rw [unitTensor, Tensor0SSpace.ofModel]
    rfl
  have hcomp : ∀ (K : Fin 0 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J) ^ 2 ≤ δ ^ 2 := by
    intro K J
    have hval : fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J =
        ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)) := by
      rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
          ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J =
          Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
              (coframeS (I := I) (M := M) g₀ x 0 e K))
            (fun i : Fin 2 => (e (J i) : E)) from rfl]
      rw [hcof]
      rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (unitTensor (I := I) (M := M) x))
          (fun i : Fin 2 => (e (J i) : E)) =
          unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) (M := M) g₀ T) x
            ![e (J 0), e (J 1)] from by
        rw [unitModel]
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
      rw [unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀
        (ccTensor02Symm (I := I) (M := M) g₀ T) x (e (J 0)) (e (J 1))]
      rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ T x (e (J 0)) (e (J 1))]
    rw [hval]
    have habs := hbound x (e (J 0)) (e (J 1))
    have h00 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by
      rw [horth (J 0) (J 0), ite_eq_left rfl]
    have h11 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by
      rw [horth (J 1) (J 1), ite_eq_left rfl]
    rw [h00, h11, Real.sqrt_one, mul_one, mul_one] at habs
    have := abs_nonneg (ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)))
    nlinarith [habs, sq_abs (ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)))]
  calc (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
          ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J) ^ 2)
      ≤ ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n, δ ^ 2 :=
        Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun J _ => hcomp K J
    _ = (Fintype.card (Fin 0 → Fin n) : ℝ) * ((Fintype.card (Fin 2 → Fin n) : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
        have hc0 : (Fintype.card (Fin 0 → Fin n) : ℝ) = 1 := by
          simp
        have hc2 : (Fintype.card (Fin 2 → Fin n) : ℝ) = (n : ℝ) ^ 2 := by
          simp only [Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
        rw [hc0, hc2, one_mul, hnE]

omit [NeZero (Module.finrank ℝ E)] in
theorem palatiniOmRecover_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l
              (omRecoverEndoCc (I := I) g₀ g₁)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) (l + 1) := by
  classical
  obtain ⟨cid, hcid_nn, hcid⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  refine ⟨fun l => 2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) + 2,
    fun l => by positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hW1 : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (l + 1) :=
    Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by linarith
  rw [palatiniOmRecover_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 1 l _ _ x) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤ cid := by
    match l with
    | 0 =>
        rw [iteratedCovGrad_zero]
        exact hcid x
    | (m + 1) =>
        rw [palatiniICG_slotInsert_fullRaised_id_succ_zero (I := I) (M := M) g₀ m]
        rw [palatiniRiemannianFiberNormSq_zero_toSection]
        exact hcid_nn
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 +
        Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by
    rw [riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
      (ccTensor02Symm (I := I) (M := M) g₀ T) l x]
    match l with
    | 0 =>
        have h1 := riemannianFiberNormSq_ccTensor02Symm_le_of_gFibreOpBound (I := I) (M := M) g₀ T hδ0 hbound
          x
        have hδle : δ ^ 2 ≤ (max δ₀ 0) ^ 2 := by
          have h2 : δ ≤ max δ₀ 0 := le_trans hδ_le (le_max_left _ _)
          nlinarith [hδ0]
        have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by
          rw [iteratedCovGrad_zero]
          refine le_trans h1 ?_
          have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
          nlinarith [hδle, hfr]
        linarith [h3, hW_nn]
    | (m + 1) =>
        have h1 := palatiniRiemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T (m + 1) x
        have h2 : b (m + 1) ≤ Combinatorics.antidiagonalTupleGridWindow b (m + 1 + 1) := by
          have h3 : b (m + 1) * Combinatorics.antidiagonalTupleGrid b 0 ≤
              Combinatorics.antidiagonalTupleGrid b (0 + (m + 1)) :=
            Combinatorics.single_factor_mul_antidiagonalTupleGrid_le b hb 0 (m + 1)
              (by omega)
          rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h3
          refine le_trans h3 ?_
          rw [show 0 + (m + 1) = m + 1 from by omega]
          exact Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
        have hnn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by positivity
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ b (m + 1) := h1
          _ ≤ Combinatorics.antidiagonalTupleGridWindow b (m + 1 + 1) := h2
          _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 +
              Combinatorics.antidiagonalTupleGridWindow b (m + 1 + 1) := by linarith
  have hfrδ_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by positivity
  have hstep : 2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) +
      2 * Combinatorics.antidiagonalTupleGridWindow b (l + 1) ≤
      (2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) + 2) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1) := by
    nlinarith [hW1, hcid_nn, hfrδ_nn]
  linarith [hA, hB, hstep]

private theorem palatiniLambdaSlotInsert3_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 4 4 l
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) (l + 1) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := palatiniOmRecover_gridWindow (I := I) (M := M) g₀
  refine ⟨fun l => (Module.finrank ℝ E : ℝ) ^ 3 * C l,
    fun l => mul_nonneg (by positivity) (hC_nn l), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 3
    (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) l x) ?_
  rw [palatiniSlotInsertZero_fullRaisedRev_eq_omRecover (I := I) (M := M) g₀ g₁]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC g₁ T htie hδ_le hδ0 hbound l x) (by positivity)

def connectionDifferenceEndomorphism (g₀ gc : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
  ⟨fun x : M => PDE.DeTurck.connectionDifference (I := I) gc g₀ x,
    bilinEndoField_contMDiff (I := I) (M := M)
      (fun x : M => PDE.DeTurck.connectionDifference (I := I) gc g₀ x)
      (fun V0 W => PDE.DeTurck.connectionDifference_contMDiff (I := I) gc g₀ V0.contMDiff W.contMDiff)⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifferenceEndomorphism_apply (g₀ gc : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceEndomorphism (I := I) (M := M) g₀ gc x = PDE.DeTurck.connectionDifference (I := I) gc g₀ x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceSection (I := I) g₁ g₀ =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0
          (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)).toSection x) om) =
      bilinearSlotInsertCLM (I := I) (M := M) 0 x (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁ x) om
      from rfl]
  rw [palatiniTermSlotFib_apply_toModel (I := I) (M := M)
    (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁ x) om v]
  rw [slotInsertEndoFib_apply_eval]
  rw [show (Function.update (Matrix.vecTail v) 0
        (tangentLinearMapToModel
          (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          (Matrix.vecTail v 0))) =
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))) from by
    funext k
    rw [show k = (0 : Fin 1) from Subsingleton.elim k 0]
    rw [Function.update_self]
    rw [tangentLinearMapToModel_apply]
    rfl]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) =
      connectionDifferencePairing (I := I) g₁ g₀ x om from rfl]
  rw [palatiniToModel_eq_eval]
  rw [Tensor0SSpace.eval_eq]
  rw [connectionDifferencePairing_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniTermSlotEndoCc_one_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
          (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
        (Equiv.swap (0 : Fin 2) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 3 x
  intro w
  have hτ0 : (finRotate 3).symm (0 : Fin 3) = (2 : Fin 3) := by decide
  have hτ1 : (finRotate 3).symm (1 : Fin 3) = (0 : Fin 3) := by decide
  have hτ2 : (finRotate 3).symm (2 : Fin 3) = (1 : Fin 3) := by decide
  set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) =
        bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x) D w]
    rw [slotInsertEndoFib_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          rsDomDomCongr (finRotate 3).symm
            ((slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          rsDomDomCongr (finRotate 3).symm
            ((slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') := by
      rw [reindexCoefficientInputSlots_toSection]
      rw [reindexCoefficientInputSlotsFiber_apply (I := I) 2 3 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term))).toSection x) D]
      rw [← hD'_def]
      rw [rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 3 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        rsDomDomCongr (finRotate 3).symm
          ((slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
        (fun i => w ((finRotate 3).symm i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M) (finRotate 3).symm
      ((slotExtend (I := I) (M := M) g₀ 1 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D' w]
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (slotExtend (I := I) (M := M) g₀ 1 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
      (fun i => w ((finRotate 3).symm i)) =
      Tensor0SSpace.eval
        (bilinearSlotInsertCLM (I := I) (M := M) 0 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
        (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')) from rfl]
    rw [show (fun i => w ((finRotate 3).symm i)) =
        Fin.cons (w ((finRotate 3).symm 0))
          (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')))
      (v0 := w ((finRotate 3).symm 0))
      (vs := Matrix.vecTail (fun i => w ((finRotate 3).symm i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (bilinearSlotInsertCLM (I := I) (M := M) 0 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 0 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i)))]
    rw [slotInsertEndoFib_apply_natural]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [Function.update_self]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w ((finRotate 3).symm 0))
          (fun _ : Fin 1 =>
            Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) :=
    TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 1)
      (T := D') (v0 := w ((finRotate 3).symm 0))
      (vs := fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w ((finRotate 3).symm 0))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    rw [hτ0, hτ1, hτ2]
    congr 1
    funext k
    refine Fin.cases ?_ ?_ k
    · rw [show (Function.update (Matrix.vecTail w) 0
            (Term x (w 0) (Matrix.vecTail w 0)) (0 : Fin 2)) =
          Term x (w 0) (Matrix.vecTail w 0) from Function.update_self _ _ _]
      rfl
    · intro j
      refine Fin.cases ?_ (fun j2 => j2.elim0) j
      rw [show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl]
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

private def bilinearSlotInsertionCoefficientReindexPermFour : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 0, 1, 3] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 0, 3] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniTermSlotEndoCc_two_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
          (slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
        (Equiv.swap (0 : Fin 3) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 4 x
  intro w
  have hτ0 : bilinearSlotInsertionCoefficientReindexPermFour (0 : Fin 4) = (2 : Fin 4) := by decide
  have hτ1 : bilinearSlotInsertionCoefficientReindexPermFour (1 : Fin 4) = (0 : Fin 4) := by decide
  have hτ2 : bilinearSlotInsertionCoefficientReindexPermFour (2 : Fin 4) = (1 : Fin 4) := by decide
  have hτ3 : bilinearSlotInsertionCoefficientReindexPermFour (3 : Fin 4) = (3 : Fin 4) := by decide
  set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 3) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) =
        bilinearSlotInsertCLM (I := I) (M := M) 2 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 2 x (Term x) D w]
    rw [slotInsertEndoFib_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') := by
      rw [reindexCoefficientInputSlots_toSection]
      rw [reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 (Equiv.swap (0 : Fin 3) 1) x
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term))).toSection x) D]
      rw [← hD'_def]
      rw [rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 4 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
          ((slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
        (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M)
      bilinearSlotInsertionCoefficientReindexPermFour
      ((slotExtend (I := I) (M := M) g₀ 2 3
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D' w]
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (slotExtend (I := I) (M := M) g₀ 2 3
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
      (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
      Tensor0SSpace.eval
        (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')) from rfl]
    rw [show (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
        Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 3)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')))
      (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))]
    rw [slotInsertEndoFib_apply_natural]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Function.update (Matrix.vecTail (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))))
        0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Function.update (Matrix.vecTail
            (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
            (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) :=
    TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := D') (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Function.update (Matrix.vecTail
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext k
    fin_cases k
    · change ((Term x) (w (bilinearSlotInsertionCoefficientReindexPermFour 1))) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (0 : Fin 3)
      rw [Function.update_self, hτ1, hτ2]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 0) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (1 : Fin 3)
      rw [hτ0, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 3) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (2 : Fin 3)
      rw [hτ3, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

omit [SigmaCompactSpace M] in
lemma palatiniTermSlot2_riemannianFiberNormSq_le (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((iteratedCovGrad (I := I) g₀ 3 4 j
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  rw [palatiniTermSlotEndoCc_two_eq_reindex_slotExtend (I := I) (M := M) g₀
    (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 3 4
    (Equiv.swap (0 : Fin 3) 1) bilinearSlotInsertionCoefficientReindexPermFour
    (slotExtend (I := I) (M := M) g₀ 2 3
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)) j x) ?_
  rw [pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [palatiniTermSlotEndoCc_one_eq_reindex_slotExtend (I := I) (M := M) g₀
    (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)) j x) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [← connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (I := I) (M := M) g₀ g₁]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private def palatiniBilinearSectionSub
    (A B : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
  ⟨fun x => A x - B x, A.contMDiff.sub_section B.contMDiff⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniTermSlot_sub (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s (palatiniBilinearSectionSub A B) =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s A -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change termSlotFib (I := I) (M := M) s x (A x - B x) D =
    termSlotFib (I := I) (M := M) s x (A x) D -
      termSlotFib (I := I) (M := M) s x (B x) D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (A x - B x) D) v =
    Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (A x) D) v -
      Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (B x) D) v
  rw [palatiniTermSlotFib_apply_toModel, palatiniTermSlotFib_apply_toModel,
    palatiniTermSlotFib_apply_toModel]
  rw [sub_apply, slotInsertEndoFib_sub_left, sub_apply,
    Tensor0SSpace.toModel_sub, sub_apply]

omit [SigmaCompactSpace M] in
private lemma palatiniTermSlot2_sub_le
    (g₀ : SmoothRiemannianMetric I M)
    (A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)))
    (S : SmoothCcTensor g₀ 1 2)
    (hAS : bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A = S)
    (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((iteratedCovGrad (I := I) g₀ 3 4 j
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 A)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 1 2 j S).toSection x) := by
  rw [palatiniTermSlotEndoCc_two_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 3 4
    (Equiv.swap (0 : Fin 3) 1) bilinearSlotInsertionCoefficientReindexPermFour
    (slotExtend (I := I) (M := M) g₀ 2 3
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 2 3
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A) j x) ?_
  rw [pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [palatiniTermSlotEndoCc_one_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A) j x) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [hAS]

def deTurckLieCovariantDerivativeSecondOrderCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 3 4 :=
  bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
    (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)

omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((iteratedCovGrad (I := I) g₀ 3 4 j
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 1 2 j
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  simpa only [deTurckLieCovariantDerivativeSecondOrderCoefficient] using
    palatiniTermSlot2_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ j x

omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_sub_l2
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((iteratedCovGrad (I := I) g₀ 3 4 j
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁ -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₂)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 1 2 j
            (connectionDifferenceSection (I := I) g₁ g₀ -
              connectionDifferenceSection (I := I) g₂ g₀)).toSection x) := by
  let A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
    palatiniBilinearSectionSub (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁)
      (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₂)
  have hA :
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A =
        connectionDifferenceSection (I := I) g₁ g₀ - connectionDifferenceSection (I := I) g₂ g₀ := by
    dsimp only [A]
    rw [palatiniTermSlot_sub]
    rw [← connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (I := I) (M := M) g₀ g₁,
      ← connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (I := I) (M := M) g₀ g₂]
  rw [show deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁ -
      deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₂ =
        bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 A by
    dsimp only [A, deTurckLieCovariantDerivativeSecondOrderCoefficient]
    rw [palatiniTermSlot_sub]]
  exact palatiniTermSlot2_sub_le (I := I) (M := M) g₀ A _ hA j x

private noncomputable def palatiniKernelCLM (gA gB : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun v0 => connectionDifferenceCovDerivOp (I := I) gA gB x v0
      map_add' := fun v0 v0' => by
        apply ContinuousLinearMap.ext
        intro p
        apply ContinuousLinearMap.ext
        intro q
        simp only [add_apply]
        exact deTurckLieConnectionDifferenceDerivativeCovKernel_add_left (I := I) gA gB x v0 v0' p q
      map_smul' := fun c v0 => by
        apply ContinuousLinearMap.ext
        intro p
        apply ContinuousLinearMap.ext
        intro q
        simp only [RingHom.id_apply, smul_apply]
        exact deTurckLieConnectionDifferenceDerivativeCovKernel_smul_left (I := I) gA gB x c v0 p q }

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniKernelCLM_apply (gA gB : SmoothRiemannianMetric I M) (x : M)
    (v0 p q : TangentSpace I x) :
    palatiniKernelCLM (I := I) (M := M) gA gB x v0 p q =
      connectionDifferenceCovDerivOp (I := I) gA gB x v0 p q := by
  rw [palatiniKernelCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

private noncomputable def palatiniFixLoweredCovec (g₀ gA gB : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 4 I x :=
  letI : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := TangentSpace I x) (F := TangentSpace I x) (σ₁₂ := RingHom.id ℝ)
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := TangentSpace I x) (F := TangentSpace I x →L[ℝ] TangentSpace I x)
      (σ₁₂ := RingHom.id ℝ)
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ from
    { toFun := fun m =>
        g₀.inner x (palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) (m 0)
      map_update_add' := by
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i a a'
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, ContinuousLinearMap.map_add, add_apply]
      map_update_smul' := by
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i c a
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, ContinuousLinearMap.map_smul, smul_apply, RingHom.id_apply]
      cont := by
        have hK : Continuous (fun m : Fin 4 → TangentSpace I x =>
            palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) :=
          (((palatiniKernelCLM (I := I) (M := M) gA gB x).continuous.comp
            (continuous_apply 1)).clm_apply (continuous_apply 2)).clm_apply (continuous_apply 3)
        exact ((g₀.inner x).continuous.comp hK).clm_apply (continuous_apply 0) }
    : Tensor0SSpace 4 I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCovec_apply (g₀ gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → TangentSpace I x) :
    palatiniFixLoweredCovec (I := I) g₀ gA gB x m =
      g₀.inner x (connectionDifferenceCovDerivOp (I := I) gA gB x (m 1) (m 2) (m 3)) (m 0) := by
  change g₀.inner x (palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) (m 0) = _
  rw [palatiniKernelCLM_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredScalar_global (g₀ gA gB : SmoothRiemannianMetric I M)
    {V0 W p q : Π b : M, TangentSpace I b}
    (hV0 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V0))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (hp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% p))
    (hq : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% q)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) gA gB x (V0 x) (p x) (q x)) (W x)) := by
  classical
  have hAsec := deTurckLieCovariantDerivativeA_section_contMDiff (I := I) gA gB V0 p q hV0 hp hq
  have hcongr : (fun x : M => g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) gA gB x (V0 x) (p x) (q x)) (W x)) =
      (fun x : M => g₀.inner x (deTurckConnectionDifferenceCovDeriv (I := I) gA gB V0 p q x) (W x)) := by
    funext x
    rw [deTurckLieConnectionDifferenceDerivativeCovKernel_apply_field3 (I := I) gA gB x V0 p q
      (hp.contMDiffAt.mdifferentiableAt (by simp))
      (hq.contMDiffAt.mdifferentiableAt (by simp))]
  rw [hcongr]
  exact contMDiff_g_inner_of_smooth_sections (I := I) g₀
    ⟨fun b => deTurckConnectionDifferenceCovDeriv (I := I) gA gB V0 p q b, hAsec⟩ ⟨fun b => W b, hW⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredScalar_contMDiffAt (g₀ gA gB : SmoothRiemannianMetric I M)
    (V0 V1 V2 V3 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        g₀.inner x (connectionDifferenceCovDerivOp (I := I) gA gB x (V1 x) (V2 x) (V3 x)) (V0 x)) x₀ := by
  have hglob := palatiniFixLoweredScalar_global (I := I) (M := M) g₀ gA gB
    (V0 := fun b => V1 b) (W := fun b => V0 b) (p := fun b => V2 b) (q := fun b => V3 b)
    V1.contMDiff V0.contMDiff V2.contMDiff V3.contMDiff
  exact hglob.contMDiffAt

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem palatiniFixLoweredCovec_section_contMDiff (g₀ gA gB : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        (palatiniFixLoweredCovec (I := I) g₀ gA gB x)) := by
  classical
  let := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (palatiniFixLoweredCovec (I := I) g₀ gA gB x :
        Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) gA gB x (Y (σ 1) x) (Y (σ 2) x) (Y (σ 3) x))
        (Y (σ 0) x)) x₀ :=
    palatiniFixLoweredScalar_contMDiffAt (I := I) (M := M) g₀ gA gB
      (Y (σ 0)) (Y (σ 1)) (Y (σ 2)) (Y (σ 3)) x₀
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframeEq : ∀ k : Fin 4, e₁.symmL ℝ x (b (σ k)) = (Y (σ k)) x := by
    intro k
    rw [hYx (σ k), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact Trivialization.symmL_apply e₁ hx₁ (b (σ k))
  change palatiniFixLoweredCovec (I := I) g₀ gA gB x (fun k => e₁.symmL ℝ x (b (σ k))) = _
  rw [palatiniFixLoweredCovec_apply]
  rw [hframeEq 0, hframeEq 1, hframeEq 2, hframeEq 3]

private def palatiniFixLoweredField (g₀ gA gB : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  letI := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  ⟨fun x => palatiniFixLoweredCovec (I := I) g₀ gA gB x,
    palatiniFixLoweredCovec_section_contMDiff (I := I) (M := M) g₀ gA gB⟩

private def palatiniFixLoweredCc (g₀ gA gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 4 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (palatiniFixLoweredField (I := I) (M := M) g₀ gA gB)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCc_unitModel (g₀ gA gB : SmoothRiemannianMetric I M) (x : M) :
    unitModel (I := I) (M := M) g₀ 4 (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB) x =
      Tensor0SSpace.toModel (palatiniFixLoweredCovec (I := I) g₀ gA gB x) := by
  rw [unitModel]
  rw [show (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB).toSection x
        (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (palatiniFixLoweredField (I := I) (M := M) g₀ gA gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCc_unitModel_apply (g₀ gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB) x m =
      g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) gA gB x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [palatiniFixLoweredCc_unitModel]
  rw [palatiniToModel_eq_eval]
  exact palatiniFixLoweredCovec_apply (I := I) (M := M) g₀ gA gB x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))

private def connectionDifferenceQuadraticLoweredCc (g₀ gTerm gOut : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm))
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniQuadLowCc_unitModel_apply (g₀ gTerm gOut : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ gTerm gOut) x m
      =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) gOut g₀ x
          (PDE.DeTurck.connectionDifference (I := I) gTerm g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) := by
  rw [unitModel]
  rw [show (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ gTerm gOut).toSection x
        (unitTensor (I := I) (M := M) x) =
      bilinearSlotInsertCLM (I := I) (M := M) 2 x (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
          (unitTensor (I := I) (M := M) x)) from by
    rw [connectionDifferenceQuadraticLoweredCc, operatorFieldComposition_toSection]
    rfl]
  rw [palatiniTermSlotFib_apply_toModel (I := I) (M := M)
    (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
      (unitTensor (I := I) (M := M) x)) m]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
          (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut) x from rfl]
  rw [show (Function.update (Matrix.vecTail m) 0
        (tangentLinearMapToModel
          (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
          (Matrix.vecTail m 0))) =
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (PDE.DeTurck.connectionDifference (I := I) gTerm g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))),
        m 2, m 3] : Fin 3 → E) from by
    funext k
    fin_cases k
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (0 : Fin 3) = _
      rw [Function.update_self]
      rw [tangentLinearMapToModel_apply]
      rfl
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (1 : Fin 3) =
        m 2
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rfl
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (2 : Fin 3) =
        m 3
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rfl]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply (I := I) (M := M) g₀ gOut x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma palatiniConnectionDifference_self_apply (g₀ : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v = 0 := by
  have h := DifferentialGeometry.Analysis.Sobolev.connectionDifference_cocycle (I := I) (M := M) g₀ g₀ g₀ x u v
  have h2 : PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v +
      PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v =
      PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v := h
  have h3 := add_right_cancel (a := PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v)
    (b := PDE.DeTurck.connectionDifference (I := I) g₀ g₀ x u v) (c := 0)
  apply h3
  rw [zero_add]
  exact h2

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceCovDerivOp_sub_eq
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v0 p q : TangentSpace I x) :
    connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 p q - connectionDifferenceCovDerivOp (I := I) g₁ g₀ x v0 p q =
      -connectionDifferenceCovDerivOp (I := I) g_bg g₀ x v0 p q
        + PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
            (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0
        - PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
            (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p v0) q
        - PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p
            (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x q v0)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0
        + PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v0) q
        + PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) := by
  classical
  have hcc : ∀ u v : TangentSpace I x,
      PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x u v =
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x u v -
          PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x u v := by
    intro u v
    have h := DifferentialGeometry.Analysis.Sobolev.connectionDifference_cocycle (I := I)
      (M := M) g₁ g_bg g₀ x u v
    exact eq_sub_of_add_eq h
  have hS1 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g₁ g_bg x v0 p q
  have hS2 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g₁ g₀ x v0 p q
  have hS3 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g_bg g₀ x v0 p q
  rw [hS1, hS2, hS3]
  have hT1 : PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x p q) v0 =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p q) v0 -
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 := by
    rw [hcc p q, map_sub, sub_apply]
  have hT2 : PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v0) q =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v0) q -
        PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v0) q :=
    hcc (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v0) q
  have hT3 : PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x p
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) -
        PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) :=
    hcc p (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
  have hT4 : PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x
      (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 -
        PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 :=
    hcc (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0
  have hT1' : PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x p q =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p q -
        PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q := hcc p q
  rw [hT1', hT2, hT3]
  rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p q -
          PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p q) v0 -
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x p q) v0 from by
    rw [map_sub, sub_apply]]
  abel

private def palatiniSigma2 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 3, 1, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 2, 0, 1] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def palatiniSigma3 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 1, 3, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 1, 0, 2] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def palatiniSigma4 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 1, 2, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 1, 2, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    0 4 :=
  (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀
    + domDomCongrSection (I := I) g₀ palatiniSigma2
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - domDomCongrSection (I := I) g₀ palatiniSigma3
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - domDomCongrSection (I := I) g₀ palatiniSigma4
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - domDomCongrSection (I := I) g₀ palatiniSigma2
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁)
    + domDomCongrSection (I := I) g₀ palatiniSigma3
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)
    + domDomCongrSection (I := I) g₀ palatiniSigma4
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniUnitModel_smul (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ)
    (A : SmoothCcTensor g₀ 0 s) (x : M) :
    unitModel (I := I) (M := M) g₀ s (c • A) x =
      c • unitModel (I := I) (M := M) g₀ s A x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, Tensor0SSpace.toModel_smul]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniLow0_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
          connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  classical
  rw [deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc]
  rw [palatiniUnitModel_add, palatiniUnitModel_add, palatiniUnitModel_sub, palatiniUnitModel_sub, palatiniUnitModel_sub,
    palatiniUnitModel_add, palatiniUnitModel_smul]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  simp only [ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniFixLoweredCc_unitModel_apply (I := I) (M := M) g₀ g_bg g₀ x m]
  rw [palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma2 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma3 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma4 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g₁ x
      (fun i => m (palatiniSigma2 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (fun i => m (palatiniSigma3 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (fun i => m (palatiniSigma4 i))]
  have hs2_0 : palatiniSigma2 (0 : Fin 4) = 2 := by decide
  have hs2_1 : palatiniSigma2 (1 : Fin 4) = 3 := by decide
  have hs2_2 : palatiniSigma2 (2 : Fin 4) = 1 := by decide
  have hs2_3 : palatiniSigma2 (3 : Fin 4) = 0 := by decide
  have hs3_0 : palatiniSigma3 (0 : Fin 4) = 2 := by decide
  have hs3_1 : palatiniSigma3 (1 : Fin 4) = 1 := by decide
  have hs3_2 : palatiniSigma3 (2 : Fin 4) = 3 := by decide
  have hs3_3 : palatiniSigma3 (3 : Fin 4) = 0 := by decide
  have hs4_0 : palatiniSigma4 (0 : Fin 4) = 3 := by decide
  have hs4_1 : palatiniSigma4 (1 : Fin 4) = 1 := by decide
  have hs4_2 : palatiniSigma4 (2 : Fin 4) = 2 := by decide
  have hs4_3 : palatiniSigma4 (3 : Fin 4) = 0 := by decide
  rw [hs2_0, hs2_1, hs2_2, hs2_3, hs3_0, hs3_1, hs3_2, hs3_3, hs4_0, hs4_1, hs4_2, hs4_3]
  rw [connectionDifferenceCovDerivOp_sub_eq
    (I := I) (M := M) g₀ g₁ g_bg x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))]
  have hsymm4 : PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) =
      PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
        (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) :=
    PDE.DeTurck.connectionDifference_symm (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
  have hsymm7 : PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) =
      PDE.DeTurck.connectionDifference (I := I) g_bg g₀ x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) :=
    PDE.DeTurck.connectionDifference_symm (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
  simp only [map_add, map_sub, map_neg, add_apply,
    sub_apply, neg_apply]
  rw [← hsymm4, ← hsymm7]
  ring

private def deTurckTermCoeffDiffHalfCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)

private def deTurckTermCoeffDiffCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0
    4 :=
  domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)
    + deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply
  inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniG0_inner_lambda (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    g₀.inner x u (metricComparisonEndomorphism (I := I) g₁ g₀ x v) = g₁.inner x u v := by
  rw [metricComparisonEndomorphism_apply]
  rw [g₀.symm x u (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x v))]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x v) u]
  rw [show cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x v) u =
      cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x v) u from rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [g₁.symm x v u]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniXdHalf_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
          connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [unitModel]
  rw [show (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg).toSection x
        (unitTensor (I := I) (M := M) x) =
      slotInsertEndoFib (I := I) (M := M) 4 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          (unitTensor (I := I) (M := M) x)) from by
    rw [deTurckTermCoeffDiffHalfCc, operatorFieldComposition_toSection]
    rfl]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ 4 (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x
        from rfl]
  rw [palatiniLow0_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
    (Function.update m 0
      (tangentLinearMapToModel
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) (m 0)))]
  simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), Function.update_self,
    tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [metricComparisonEndomorphismField_apply]
  exact palatiniG0_inner_lambda (I := I) (M := M) g₀ g₁ x
    (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
      connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniXd_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
          (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
            connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) +
        g₁.inner x
          (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
            connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [deTurckTermCoeffDiffCc, palatiniUnitModel_add, add_apply]
  rw [domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniXdHalf_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
    (fun i => m ((Equiv.swap (0 : Fin 4) 1) i))]
  rw [palatiniXdHalf_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m]
  rw [show (Equiv.swap (0 : Fin 4) 1) 0 = 1 from Equiv.swap_apply_left 0 1,
    show (Equiv.swap (0 : Fin 4) 1) 1 = 0 from Equiv.swap_apply_right 0 1,
    show (Equiv.swap (0 : Fin 4) 1) 2 = 2 from by decide,
    show (Equiv.swap (0 : Fin 4) 1) 3 = 3 from by decide]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem palatiniCovDerivTermDiff_eq_pairTrace
    (g₀ g_bg g₁ : SmoothRiemannianMetric I M) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀ =
      (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) D) =
      (-1 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) D) := by
    rw [show ((((-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) =
        (-1 : ℝ) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rfl
  rw [hsmul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x)) D) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D -
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) D from by
    rw [show ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) =
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rfl]
  rw [Tensor0SSpace.toModel_sub, sub_apply]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
      connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x D from rfl]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) D =
      connectionDifferenceCovDerivBiContrFib (I := I) g₁ g₀ x D from rfl]
  rw [show (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace
    2 I x) =
      connectionDifferenceCovDerivBiContrFibFixedFrame (I := I) g₁ g_bg (smoothOrthoFrame (I := I) g₁ x) x from
        rfl]
  rw [show (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g₀ x : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2
    I x) =
      connectionDifferenceCovDerivBiContrFibFixedFrame (I := I) g₁ g₀ (smoothOrthoFrame (I := I) g₁ x) x from
        rfl]
  rw [deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I) g₁ g_bg (smoothOrthoFrame (I := I) g₁ x) x D v]
  rw [deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I) g₁ g₀ (smoothOrthoFrame (I := I) g₁ x) x D v]
  have hXval : ∀ a b : Fin (Module.finrank ℝ E),
      unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
        ![v 0, v 1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] =
      (g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
        g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) -
      (g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
        g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) := by
    intro a b
    rw [palatiniXd_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)] : Fin 4 → E)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [map_sub, sub_apply, map_sub, sub_apply]
    ring
  rw [show (∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
        unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
          ![v 0, v 1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
          unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
            ![v 0, v 1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] from Finset.sum_comm]
  rw [neg_one_mul, neg_one_mul, neg_one_mul]
  have hS : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
        unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
          ![v 0, v 1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
          g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) -
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
          g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hXval a b]
    ring
  linear_combination hS
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma palatiniRiemannianFiberNormSq_neg (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (-v) =
      riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [show (-v) = (-1 : ℝ) • v from by rw [neg_one_smul]]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
  norm_num

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma palatiniRiemannianFiberNormSq_iteratedCovGrad_sub_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (j : ℕ)
    (A B : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((iteratedCovGrad (I := I) g r s j (A - B)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j A).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j B).toSection x) := by
  have hsec : (iteratedCovGrad (I := I) g r s j (A - B)).toSection x =
      (iteratedCovGrad (I := I) g r s j A).toSection x +
        (-(iteratedCovGrad (I := I) g r s j B).toSection x) := by
    rw [sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_neg, SmoothCcTensor.toSection_add]
    rw [show ((iteratedCovGrad (I := I) g r s j A).toSection +
        (-iteratedCovGrad (I := I) g r s j B).toSection) x =
        (iteratedCovGrad (I := I) g r s j A).toSection x +
          (-iteratedCovGrad (I := I) g r s j B).toSection x from rfl]
    rw [SmoothCcTensor.toSection_neg]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g r (s + j) x _ _) ?_
  rw [palatiniRiemannianFiberNormSq_neg (I := I) (M := M) g r (s + j) x]

theorem palatiniPureDT_tgrid (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + j) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) s j
              (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ s)).toSection x) ≤
          C j * Combinatorics.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨S, hS_nn, hS⟩ := metricComparisonEndomorphismField_iteratedCovGrad_gridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨c0, hc0_nn, hc0⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun j => diagonalGridGrowthFactor (E := E) j *
      (c0 0 * ∑ l ∈ Finset.range (j + 1), fr ^ (s + 1) * S l),
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (mul_nonneg (hc0_nn 0) (Finset.sum_nonneg fun l _ =>
        mul_nonneg (by positivity) (hS_nn l))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hsFlat : ∀ l : ℕ, l < j + 1 →
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (fr ^ (s + 1) * S l) * Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
    intro l hl
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) l x) ?_
    rw [← hfr_def]
    have hins : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 1 l
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        Combinatorics.antidiagonalTupleGrid b l * S l :=
      hS g₁ T htie hδ_le hδ0 hbound l x
    calc fr ^ (s + 1) * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)
        ≤ fr ^ (s + 1) * (Combinatorics.antidiagonalTupleGrid b l * S l) :=
          mul_le_mul_of_nonneg_left hins (by positivity)
      _ ≤ fr ^ (s + 1) * (Combinatorics.antidiagonalTupleGridWindow b (j + 1) * S l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (Combinatorics.antidiagonalTupleGrid_le_window b hb hl) (hS_nn l)
      _ = (fr ^ (s + 1) * S l) * Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
          ring
  rw [palatiniPureDT_eq_trace_fullRaised (I := I) (M := M) g₀ g₁ s]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ j (s + 2) (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) x) ?_
  have hzero : ∀ i' ∈ Finset.range (j + 1), i' ≠ 0 →
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
          ((iteratedCovGrad (I := I) g₀ (s + 2) s i'
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) = 0 := by
    intro i' _ hi'0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'0
    rw [iteratedCovGrad_succ_cometricDoubleTraceField_eq_zero (I := I) (M := M) g₀ s m]
    rw [palatiniRiemannianFiberNormSq_zero_toSection, zero_mul]
  have hsum_eq : (∑ i' ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
          ((iteratedCovGrad (I := I) g₀ (s + 2) s i'
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) =
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) s 0
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - 0),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) := by
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) ?_
    intro i' hi' hi'0
    exact hzero i' hi' hi'0
  rw [hsum_eq]
  have hc0' : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
      ((iteratedCovGrad (I := I) g₀ (s + 2) s 0
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x) ≤ c0 0 := hc0 0 x
  have hsumS : (∑ l ∈ Finset.range (j + 1 - 0),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) ≤
      (∑ l ∈ Finset.range (j + 1), fr ^ (s + 1) * S l) *
        Combinatorics.antidiagonalTupleGridWindow b (j + 1) := by
    rw [show j + 1 - 0 = j + 1 from rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact hsFlat l (by omega)
  have hriemannianFiberNormSq_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
      ((iteratedCovGrad (I := I) g₀ (s + 2) s 0
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) (s + 0) x _
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - 0),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) :=
    Finset.sum_nonneg fun l _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hc0' hsumS hsum_nn (hc0_nn 0)) (operatorFieldApplicationGdiag_nonneg (E := E) j)) ?_
  rw [← mul_assoc, ← mul_assoc]
  rw [mul_assoc (diagonalGridGrowthFactor (E := E) j) (c0 0)]

theorem palatiniPairTraceOp_tgrid (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 6 2 j
              (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C j * Combinatorics.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ := palatiniPureDT_tgrid (I := I) (M := M) g₀ 2 hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ := palatiniPureDT_tgrid (I := I) (M := M) g₀ 4 hδ₀
  refine ⟨fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
      C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l,
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hC2_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hC4_nn l)
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (j + 1) with hW_def
  have hW_nn : 0 ≤ W := Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (j + 1)
  rw [cometricDoublePairTraceCoefficient]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ j 6 4 2
    (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 2)
    (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4) x) ?_
  have hcell : ∀ i' ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 4 2 i'
            (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 2)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 6 4 l
              (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
      (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 4 2 i'
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 2)).toSection x) ≤
        C2 i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      hC2 g₁ T htie hδ_le hδ0 hbound i' x
    have hA2 : (∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 6 4 l
            (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x)) ≤
        ∑ l ∈ Finset.range (j + 1 - i'),
          C4 l * Combinatorics.antidiagonalTupleGridWindow b (l + 1) :=
      Finset.sum_le_sum fun l _ => hC4 g₁ T htie hδ_le hδ0 hbound l x
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 6 4 l
            (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (4 + l) x _
    have hA1_rhs_nn : 0 ≤ C2 i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hC2_nn i') (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l) * W =
        ∑ l ∈ Finset.range (j + 1 - i'),
          (C2 i' * (C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l)) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst i' l *
          Combinatorics.antidiagonalTupleGridWindow b (i' + l + 1) :=
      Combinatorics.antidiagonalTupleGridWindow_mul_le b hb i' l
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + l + 1) ≤ W := by
      rw [hW_def]
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    calc C2 i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
          (C4 l * Combinatorics.antidiagonalTupleGridWindow b (l + 1))
        = (C2 i' * C4 l) * (Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 1)) := by ring
      _ ≤ (C2 i' * C4 l) * (Combinatorics.antidiagonalTupleGridWindowMulConst i' l *
            Combinatorics.antidiagonalTupleGridWindow b (i' + l + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hC2_nn i') (hC4_nn l)
      _ ≤ (C2 i' * C4 l) * (Combinatorics.antidiagonalTupleGridWindowMulConst i' l * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC2_nn i') (hC4_nn l))
          exact mul_le_mul_of_nonneg_left hmono
            (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (C2 i' * (C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l)) * W := by
          ring
  calc diagonalGridGrowthFactor (E := E) j *
        ∑ i' ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 4 2 i'
                (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 2)).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 6 4 l
                  (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) j *
          ∑ i' ∈ Finset.range (j + 1),
            (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
              C4 l * Combinatorics.antidiagonalTupleGridWindowMulConst i' l) * W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) j)
    _ = _ := by
        rw [← Finset.sum_mul, ← mul_assoc]

private theorem palatiniQuadLow_movingOuter_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨cAS, hcAS_nn, hcAS⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g_bg))
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l',
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hcAS_nn i')
        (Finset.sum_nonneg fun l' _ => hCA_nn l')), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  rw [connectionDifferenceQuadraticLoweredCc]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ l 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g_bg))
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x) ?_
  have hcell : ∀ i' ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
          ((iteratedCovGrad (I := I) g₀ 3 4 i'
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
              (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g_bg))).toSection x) *
        ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 3 l'
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) ≤
      (cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
        Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
        ((iteratedCovGrad (I := I) g₀ 3 4 i'
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g_bg))).toSection x) ≤ cAS i' := hcAS i' x
    have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)) ≤
        (∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
          Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l' hl' => ?_
      rw [Finset.mem_range] at hl'
      rw [connection_difference_lowering_preserves_covariant_jet_norm_sq (I := I) (M := M) g₀ g₁ l' x]
      refine le_trans (hCA g₁ P htie hδ_le hδ0 hbound l' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l')
      rw [show (∑ k ∈ Finset.range (l' + 2), Combinatorics.antidiagonalTupleGrid b k) =
          Combinatorics.antidiagonalTupleGridWindow b (l' + 2) from rfl]
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l') x _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
            ((iteratedCovGrad (I := I) g₀ 3 4 i'
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
                (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g_bg))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 3 l'
                (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
        ≤ cAS i' * ((∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2)) :=
          mul_le_mul hA1 hA2 hsum_nn (hcAS_nn i')
      _ = (cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private theorem palatiniQuadLow_movingTerm_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨cL, hcL_nn, hcL⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 3
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), (fr ^ 2 * CA i') *
        ∑ l' ∈ Finset.range (l + 1 - i'), cL l',
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (by positivity) (hCA_nn i'))
        (Finset.sum_nonneg fun l' _ => hcL_nn l')), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  rw [connectionDifferenceQuadraticLoweredCc]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ l 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg) x) ?_
  have hcell : ∀ i' ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
          ((iteratedCovGrad (I := I) g₀ 3 4 i'
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
              (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))).toSection x) *
        ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 3 l'
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) ≤
      ((fr ^ 2 * CA i') * ∑ l' ∈ Finset.range (l + 1 - i'), cL l') *
        Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
        ((iteratedCovGrad (I := I) g₀ 3 4 i'
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (fr ^ 2 * CA i') * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      refine le_trans (palatiniTermSlot2_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i' x) ?_
      rw [← hfr_def]
      have h2 := hCA g₁ P htie hδ_le hδ0 hbound i' x
      calc fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
            ((iteratedCovGrad (I := I) g₀ 1 2 i'
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          ≤ fr ^ 2 * (CA i' * ∑ k ∈ Finset.range (i' + 2),
              Combinatorics.antidiagonalTupleGrid b k) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (fr ^ 2 * CA i') * Combinatorics.antidiagonalTupleGridWindow b (i' + 2) := by
            rw [show (∑ k ∈ Finset.range (i' + 2),
                Combinatorics.antidiagonalTupleGrid b k) =
                Combinatorics.antidiagonalTupleGridWindow b (i' + 2) from rfl]
            ring
        _ ≤ (fr ^ 2 * CA i') * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by positivity) (hCA_nn i'))
            exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x)) ≤
        ∑ l' ∈ Finset.range (l + 1 - i'), cL l' :=
      Finset.sum_le_sum fun l' _ => hcL l' x
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((iteratedCovGrad (I := I) g₀ 0 3 l'
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l') x _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
            ((iteratedCovGrad (I := I) g₀ 3 4 i'
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
                (connectionDifferenceEndomorphism (I := I) (M := M) g₀ g₁))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 3 l'
                (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x)
        ≤ ((fr ^ 2 * CA i') * Combinatorics.antidiagonalTupleGridWindow b (l + 2)) *
            ∑ l' ∈ Finset.range (l + 1 - i'), cL l' :=
          mul_le_mul hA1 hA2 hsum_nn
            (mul_nonneg (mul_nonneg (by positivity) (hCA_nn i')) hW_nn)
      _ = ((fr ^ 2 * CA i') * ∑ l' ∈ Finset.range (l + 1 - i'), cL l') *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private lemma palatini_seven_term_binary_bound
    {z s1 s2 s3 s4 s5 a b c d e f g A B C D E F G W : ℝ}
    (h1 : z ≤ 2 * s1 + 2 * g) (h2 : s1 ≤ 2 * s2 + 2 * f)
    (h3 : s2 ≤ 2 * s3 + 2 * e) (h4 : s3 ≤ 2 * s4 + 2 * d)
    (h5 : s4 ≤ 2 * s5 + 2 * c) (h6 : s5 ≤ 2 * a + 2 * b)
    (ha : a ≤ A * W) (hb : b ≤ B * W) (hc : c ≤ C * W)
    (hd : d ≤ D * W) (he : e ≤ E * W) (hf : f ≤ F * W) (hg : g ≤ G * W) :
    z ≤ (64 * A + 64 * B + 32 * C + 16 * D + 8 * E + 4 * F + 2 * G) * W := by
  linarith

private theorem palatiniLow0_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨cF, hcF_nn, hcF⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 4
    (palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀)
  obtain ⟨cQ, hcQ_nn, hcQ⟩ := exists_iteratedCovGrad_riemannianFiberNormSq_bound (I := I) (M := M) g₀ 0 4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
  obtain ⟨CE, hCE_nn, hCE⟩ := palatiniQuadLow_movingOuter_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨CF, hCF_nn, hCF⟩ := palatiniQuadLow_movingTerm_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun l => 64 * cF l + 64 * cQ l + 32 * cQ l + 16 * cQ l + 8 * CE l +
      4 * CF l + 2 * CF l,
    fun l => by
      have h1 := hcF_nn l; have h2 := hcQ_nn l; have h3 := hCE_nn l; have h4 := hCF_nn l
      linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (l + 2) with hW_def
  have hW1 : (1 : ℝ) ≤ W :=
    Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hW_nn : (0 : ℝ) ≤ W := by linarith
  set A := (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀ with hA_def
  set B := domDomCongrSection (I := I) g₀ palatiniSigma2
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hB_def
  set Cc := domDomCongrSection (I := I) g₀ palatiniSigma3
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hC_def
  set Dd := domDomCongrSection (I := I) g₀ palatiniSigma4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hD_def
  set Ee := domDomCongrSection (I := I) g₀ palatiniSigma2
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁) with hE_def
  set Ff := domDomCongrSection (I := I) g₀ palatiniSigma3
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg) with hF_def
  set Gg := domDomCongrSection (I := I) g₀ palatiniSigma4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg) with hG_def
  have hlow : deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg = ((((A + B) - Cc) - Dd) - Ee)
    + Ff + Gg := by
    rw [deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc, hA_def, hB_def, hC_def, hD_def, hE_def, hF_def, hG_def]
  have hA' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l A).toSection x) ≤ cF l * W := by
    rw [hA_def, iteratedCovGrad_smul_real]
    rw [show (((-1 : ℝ) • iteratedCovGrad (I := I) g₀ 0 4 l
        (palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀)).toSection x) =
        (-1 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀)).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    norm_num
    exact (hcF l x).trans (by
      simpa using mul_le_mul_of_nonneg_left hW1 (hcF_nn l))
  have hddc : ∀ (σ : Equiv.Perm (Fin 4)) (Q : SmoothCcTensor g₀ 0 4),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (domDomCongrSection (I := I) g₀ σ Q)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l Q).toSection x) :=
    fun σ Q => riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g₀ σ Q l x
  have hQfix : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l
        (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)).toSection x) ≤ cQ l * W := by
    exact (hcQ l x).trans (by
      simpa using mul_le_mul_of_nonneg_left hW1 (hcQ_nn l))
  have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l B).toSection x) ≤ cQ l * W := by
    rw [hB_def, hddc]; exact hQfix
  have hC' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l Cc).toSection x) ≤ cQ l * W := by
    rw [hC_def, hddc]; exact hQfix
  have hD' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l Dd).toSection x) ≤ cQ l * W := by
    rw [hD_def, hddc]; exact hQfix
  have hE' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l Ee).toSection x) ≤ CE l * W := by
    rw [hE_def, hddc]
    exact hCE g₁ P htie hδ_le hδ0 hbound l x
  have hF' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l Ff).toSection x) ≤ CF l * W := by
    rw [hF_def, hddc]
    exact hCF g₁ P htie hδ_le hδ0 hbound l x
  have hG' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l Gg).toSection x) ≤ CF l * W := by
    rw [hG_def, hddc]
    exact hCF g₁ P htie hδ_le hδ0 hbound l x
  rw [hlow]
  have h1 := palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l
    (((((A + B) - Cc) - Dd) - Ee) + Ff) Gg x
  have h2 := palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l ((((A + B) - Cc) - Dd) - Ee) Ff x
  have h3 := palatiniRiemannianFiberNormSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 0 4 l (((A + B) - Cc) - Dd) Ee x
  have h4 := palatiniRiemannianFiberNormSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 0 4 l ((A + B) - Cc) Dd x
  have h5 := palatiniRiemannianFiberNormSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 0 4 l (A + B) Cc x
  have h6 := palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l A B x
  exact palatini_seven_term_binary_bound h1 h2 h3 h4 h5 h6 hA' hB' hC' hD' hE' hF' hG'

private theorem palatiniXd_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CΛ, hCΛ_nn, hCΛ⟩ := palatiniLambdaSlotInsert3_gridWindow (I := I) (M := M) g₀
  obtain ⟨CL, hCL_nn, hCL⟩ := palatiniLow0_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun l => 4 * (diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
        CL l' * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1)),
    fun l => by
      have h : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) l *
          ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
            CL l' * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1) :=
        mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
          (Finset.sum_nonneg fun i' _ => mul_nonneg (hCΛ_nn i')
            (Finset.sum_nonneg fun l' _ => mul_nonneg (hCL_nn l')
              (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)))
      linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (l + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  have hhalf : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l
        (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) l *
        ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W := by
    rw [deTurckTermCoeffDiffHalfCc]
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ l 0 4 4
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
    have hcell : ∀ i' ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
            ((iteratedCovGrad (I := I) g₀ 4 4 i'
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 4 l'
                (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        (CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
          ((iteratedCovGrad (I := I) g₀ 4 4 i'
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
          CΛ i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
        hCΛ g₁ P htie hδ_le hδ0 hbound i' x
      have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 4 l'
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
          ∑ l' ∈ Finset.range (l + 1 - i'),
            CL l' * Combinatorics.antidiagonalTupleGridWindow b (l' + 2) :=
        Finset.sum_le_sum fun l' _ => hCL g₁ P htie hδ_le hδ0 hbound l' x
      have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
            ((iteratedCovGrad (I := I) g₀ 0 4 l'
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
        Finset.sum_nonneg fun l' _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l') x _
      have hA1_rhs_nn : (0 : ℝ) ≤ CΛ i' *
          Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
        mul_nonneg (hCΛ_nn i')
          (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
      refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
      rw [Finset.mul_sum]
      rw [show (CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W =
          ∑ l' ∈ Finset.range (l + 1 - i'),
            (CΛ i' * (CL l' *
              Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1))) * W from by
        rw [Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun l' hl' => ?_
      rw [Finset.mem_range] at hl'
      have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
          Combinatorics.antidiagonalTupleGridWindow b (l' + 1 + 1) ≤
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1) *
            Combinatorics.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1) :=
        Combinatorics.antidiagonalTupleGridWindow_mul_le b hb i' (l' + 1)
      have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1) ≤ W := by
        rw [hW_def]
        exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
      calc CΛ i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
            (CL l' * Combinatorics.antidiagonalTupleGridWindow b (l' + 2))
          = (CΛ i' * CL l') * (Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l' + 1 + 1)) := by
            rw [show l' + 2 = l' + 1 + 1 from rfl]
            ring
        _ ≤ (CΛ i' * CL l') *
              (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1) *
                Combinatorics.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1)) := by
            refine mul_le_mul_of_nonneg_left hpair ?_
            exact mul_nonneg (hCΛ_nn i') (hCL_nn l')
        _ ≤ (CΛ i' * CL l') *
              (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1) * W) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCΛ_nn i') (hCL_nn l'))
            exact mul_le_mul_of_nonneg_left hmono
              (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)
        _ = (CΛ i' * (CL l' *
              Combinatorics.antidiagonalTupleGridWindowMulConst i' (l' + 1))) * W := by
            ring
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
    rw [← Finset.sum_mul, ← mul_assoc]
  rw [deTurckTermCoeffDiffCc]
  refine le_trans (palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg))
    (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
  have hswap : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 4 l
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 1) (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) l x
  rw [hswap]
  linarith [hhalf]

theorem palatiniCovDerivTermDiff_pointwise_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
                deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨CX, hCX_nn, hCX⟩ := palatiniXd_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  have hWtower : ∀ l, l ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) ≤
      (fr * (fr * CX l)) * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro l hl
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 2 6
        termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 5 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 1
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
        (slotExtendIter (I := I) (M := M) g₀ 0 4 1
          (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)) l x
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 5 l
          (slotExtendIter (I := I) (M := M) g₀ 0 4 1
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) l x
    have h3 := hCX g₁ P htie hδ_le hδ0 hbound l x
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
        ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 5 l
              (slotExtendIter (I := I) (M := M) g₀ 0 4 1
                (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) := h1
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) :=
          mul_le_mul_of_nonneg_left h2 hfr_nn
      _ ≤ fr * (fr * (CX l * Combinatorics.antidiagonalTupleGridWindow b (l + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hfr_nn) hfr_nn
      _ = (fr * (fr * CX l)) * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
          ring
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))))).toSection x) := by
    rw [palatiniCovDerivTermDiff_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁]
    rw [iteratedCovGrad_smul_real]
    rw [show (((-1 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))))).toSection x) =
        (-1 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    norm_num
  rw [hlift]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 2 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      hCP g₁ P htie hδ_le hδ0 hbound i' x
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * CX l)) * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      exact hWtower l (by omega)
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CP i' *
        Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hCP_nn i')
        (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (CP i' * ((fr * (fr * CX l)) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
          Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) :=
      Combinatorics.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤ W := by
      rw [hW_def]
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    calc CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
          ((fr * (fr * CX l)) * Combinatorics.antidiagonalTupleGridWindow b (l + 2))
        = (CP i' * (fr * (fr * CX l))) *
            (Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1)) := by
          rw [show l + 2 = l + 1 + 1 from rfl]
          ring
      _ ≤ (CP i' * (fr * (fr * CX l))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hCP_nn i')
            (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
      _ ≤ (CP i' * (fr * (fr * CX l))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) * W) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hCP_nn i')
              (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l))))
          exact mul_le_mul_of_nonneg_left hmono
            (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (CP i' * ((fr * (fr * CX l)) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W := by
          ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

theorem exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_perOrder_l2_tameEnvelope
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg -
                deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ := palatiniCovDerivTermDiff_pointwise_gridWindow (I := I) (M := M)
    g₀ g_bg hδ₁_lt
  obtain ⟨Kg, hKg_nn, hKg⟩ := palatiniL2_tameEnvelope_of_gridWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by positivity
  have hsubj : deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg -
      deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g₀ =
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀ := by
    rw [covariantDerivativeTermField_eq_deTurckLieConnectionDifferenceDerivativeCoeffField, covariantDerivativeTermField_eq_deTurckLieConnectionDifferenceDerivativeCoeffField]
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ P hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    rw [hsubj]
    exact hKg P hPball i (C i) (hC_nn i)
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)
      (fun x => hpt g₁ P htie hδ_le' hδ0 hδ i x)
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀ g₁ g₀)‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    nlinarith [hwin_nn, hK_nn]

theorem exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_l2JetWindow
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg
              - deTurckLieCovariantDerivativeTermField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  obtain ⟨hs0, hs1⟩ := hs
  have habs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs0]
    exact hs1
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
    rw [convexPerturbation, smul_zero, zero_add]
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T 0 s)‖ ≤ R := by
    intro j hj
    rw [hcP, iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
        1 * ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ := one_mul _
      _ ≤ R := hball j hj
  refine le_trans (hK (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
    (convexPerturbation (I := I) g₀ T 0 s) hδ_le hδP htie hPball i) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [hcP, iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs, mul_pow]
  have h1 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
  nlinarith [sq_nonneg ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖, h1,
    norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 j T)]

def deTurckLieCovariantDerivativeDecompositionPairTraceFamily (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  s • ∑ i : Fin 3, ε i • ((1 / 2 : ℝ) •
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (domDomCongrSection (I := I) g₀
              ((q i).trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
              (iteratedCovGrad (I := I) g₀ 0 2 2 T))))
      + ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (domDomCongrSection (I := I) g₀
              (((q i).trans (Equiv.swap (0 : Fin 4) 1)).trans
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
              (iteratedCovGrad (I := I) g₀ 0 2 2 T))))))

def deTurckLieBackgroundDifferencePermutations : Fin 3 → Equiv.Perm (Fin 4) :=
  ![palatiniSigma2, palatiniSigma3, palatiniSigma4]

def deTurckLieBackgroundDifferenceLoweredCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀
    + domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))
    + domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    + domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lieBackground_dom_sub
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (A B : SmoothCcTensor g 0 s) :
    domDomCongrSection (I := I) g σ (A - B) =
      domDomCongrSection (I := I) g σ A -
        domDomCongrSection (I := I) g σ B := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  have hsub : ∀ (P Q : SmoothCcTensor g 0 s),
      unitModel (I := I) (M := M) g s (P - Q) x =
        unitModel (I := I) (M := M) g s P x -
          unitModel (I := I) (M := M) g s Q x := by
    intro P Q
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_sub]
    rfl
  rw [domDomCongrSection_unitModel, hsub A B]
  rw [hsub
    (domDomCongrSection (I := I) g σ A)
    (domDomCongrSection (I := I) g σ B)]
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [sub_apply,
    ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieBackgroundDifferenceLoweredCoefficient_sub
    (g₀ gT gU g_bg : SmoothRiemannianMetric I M) :
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ gU g_bg =
      (-1 : ℝ) • domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gT -
            metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gU))
      + domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gU)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
      + domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gU)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)) := by
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient, deTurckLieBackgroundDifferenceLoweredCoefficient]
  simp only [operatorFieldComposition_sub_right, operatorFieldComposition_sub_left, lieBackground_dom_sub]
  module

def deTurckLieBackgroundDifferenceCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  let half := ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
    (slotInsertEndoCc (I := I) (M := M) g₀ 3
      (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg)
  domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1) half + half

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieBackgroundDifferenceCoefficient_eq_canonical
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg := by
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq
    (g₀ g_bg g₁ : SmoothRiemannianMetric I M) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀ =
      (-1 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g₀ g₁ g_bg))) := by
  rw [cometricDoublePairTraceCoefficient, deTurckLieCovariantDerivativePairTracePermutation, deTurckLieBackgroundDifferenceCoefficient_eq_canonical]
  exact palatiniCovDerivTermDiff_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CovariantDerivativeTerm.lean ======
