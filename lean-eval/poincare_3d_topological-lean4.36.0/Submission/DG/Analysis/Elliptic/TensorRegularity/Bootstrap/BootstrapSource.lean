-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/Iteration.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/NirenbergH2.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapStep.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapMixed.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapSource.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Nirenberg.H2Regularity.SmoothWeakSolutionH2
import Submission.DG.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionHeadline
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/Iteration.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergIteration

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma contDiff_partial
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (l : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1)) := by
  have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single l 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff
  exact h_apply_smooth.comp h_fderiv_smooth

omit [NeZero d] in
private lemma contDiff_partial_partial
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (l i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => (fderiv ℝ
        (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single i 1)) :=
  contDiff_partial (contDiff_partial hu l) i

omit [NeZero d] in
private lemma integral_partial_eq_zero_of_compactSupport
    {F : E → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF_support : HasCompactSupport F)
    (l : Fin d) :
    ∫ x, (fderiv ℝ F x) (EuclideanSpace.single l 1) = 0 := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by simp)
  have h_const_diff : ∀ x : E, DifferentiableAt ℝ (fun _ : E => (1 : ℝ)) x :=
    fun x => differentiableAt_const _
  have h_F_partial_cont : Continuous
      (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h_F_partial_support : HasCompactSupport
      (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1)) :=
    hF_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
  have h_F_cont : Continuous F := hF.continuous
  have h_fg_int : Integrable (fun x : E => F x * (1 : ℝ)) := by
    have h_support : HasCompactSupport (fun x : E => F x * (1 : ℝ)) := by
      have : (fun x : E => F x * (1 : ℝ)) = F := by funext x; ring
      rw [this]; exact hF_support
    exact (h_F_cont.mul continuous_const).integrable_of_hasCompactSupport h_support
  have h_f'g_int : Integrable
      (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1) * (1 : ℝ)) := by
    have h_support : HasCompactSupport
        (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1) * (1 : ℝ)) := by
      have : (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1) * (1 : ℝ)) =
          (fun x : E => (fderiv ℝ F x) (EuclideanSpace.single l 1)) := by
        funext x; ring
      rw [this]; exact h_F_partial_support
    exact (h_F_partial_cont.mul continuous_const).integrable_of_hasCompactSupport h_support
  have h_fg'_int : Integrable
      (fun x : E => F x * (fderiv ℝ (fun _ : E => (1 : ℝ)) x) (EuclideanSpace.single l 1))
        := by
    have h_zero : (fun x : E => F x *
        (fderiv ℝ (fun _ : E => (1 : ℝ)) x) (EuclideanSpace.single l 1)) =
        (fun _ : E => (0 : ℝ)) := by
      funext x
      have hd : fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0 := fderiv_const_apply (1 : ℝ)
      rw [hd]
      simp
    rw [h_zero]
    exact integrable_zero _ _ _
  have h_ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    (f := F) (g := fun _ : E => (1 : ℝ))
    (v := EuclideanSpace.single l 1)
    h_f'g_int h_fg'_int h_fg_int
    (fun x _ => hF_diff x) (fun x _ => h_const_diff x)
  have hLHS : ∫ x : E, F x *
      (fderiv ℝ (fun _ : E => (1 : ℝ)) x) (EuclideanSpace.single l 1) = 0 := by
    have heq : (fun x : E => F x *
        (fderiv ℝ (fun _ : E => (1 : ℝ)) x) (EuclideanSpace.single l 1)) =
        (fun _ : E => (0 : ℝ)) := by
      funext x
      have hd : fderiv ℝ (fun _ : E => (1 : ℝ)) x = 0 := fderiv_const_apply (1 : ℝ)
      rw [hd]
      simp
    rw [heq, integral_zero]
  rw [hLHS] at h_ibp
  have hRHS : ∫ x : E, (fderiv ℝ F x) (EuclideanSpace.single l 1) * (1 : ℝ) =
      ∫ x : E, (fderiv ℝ F x) (EuclideanSpace.single l 1) := by
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x; ring
  rw [hRHS] at h_ibp
  linarith

omit [NeZero d] in
private lemma setIntegral_partial_eq_zero_of_compactSupport_subset
    {F : E → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF_support : HasCompactSupport F)
    {Ω : Set E} (h_support_Ω : tsupport F ⊆ Ω) (l : Fin d) :
    ∫ x in Ω, (fderiv ℝ F x) (EuclideanSpace.single l 1) = 0 := by
  have h_partial_tsupp : tsupport (fun x : E =>
      (fderiv ℝ F x) (EuclideanSpace.single l 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single l 1)).trans
      h_support_Ω
  have h_outside_zero : ∀ x, x ∉ Ω →
      (fderiv ℝ F x) (EuclideanSpace.single l 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport (fun y : E =>
        (fderiv ℝ F y) (EuclideanSpace.single l 1)) :=
      fun h => hx (h_partial_tsupp h)
    exact image_eq_zero_of_notMem_tsupport (f := fun y : E =>
      (fderiv ℝ F y) (EuclideanSpace.single l 1)) hx_notin
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_outside_zero]
  exact integral_partial_eq_zero_of_compactSupport hF hF_support l

omit [NeZero d] in
private lemma fderiv_triple_mul_apply_diff
    {a b c : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (l : Fin d) :
    (fderiv ℝ (fun y => a y * b y * c y) x) (EuclideanSpace.single l 1) =
      (fderiv ℝ a x) (EuclideanSpace.single l 1) * b x * c x +
        a x * (fderiv ℝ b x) (EuclideanSpace.single l 1) * c x +
        a x * b x * (fderiv ℝ c x) (EuclideanSpace.single l 1) := by
  have hab_diff : DifferentiableAt ℝ (fun y => a y * b y) x := ha.mul hb
  have h_prod_rule_outer : fderiv ℝ (fun y => a y * b y * c y) x =
      (a x * b x) • fderiv ℝ c x + c x • fderiv ℝ (fun y => a y * b y) x :=
    fderiv_fun_mul hab_diff hc
  have h_prod_rule_inner : fderiv ℝ (fun y => a y * b y) x =
      a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
    fderiv_fun_mul ha hb
  rw [h_prod_rule_outer, h_prod_rule_inner]
  simp only [add_apply, smul_apply,
    smul_eq_mul]
  ring

omit [NeZero d] in
private lemma fderiv_triple_mul_apply
    {a b c : E → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (x : E) (l : Fin d) :
    (fderiv ℝ (fun y => a y * b y * c y) x) (EuclideanSpace.single l 1) =
      (fderiv ℝ a x) (EuclideanSpace.single l 1) * b x * c x +
        a x * (fderiv ℝ b x) (EuclideanSpace.single l 1) * c x +
        a x * b x * (fderiv ℝ c x) (EuclideanSpace.single l 1) :=
  fderiv_triple_mul_apply_diff (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x) (hc.differentiable (by simp) x) l

omit [NeZero d] in
private lemma fderiv_binary_mul_apply_diff
    {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (l : Fin d) :
    (fderiv ℝ (fun y => a y * b y) x) (EuclideanSpace.single l 1) =
      (fderiv ℝ a x) (EuclideanSpace.single l 1) * b x +
        a x * (fderiv ℝ b x) (EuclideanSpace.single l 1) := by
  have h_prod_rule : fderiv ℝ (fun y => a y * b y) x =
      a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
    fderiv_fun_mul ha hb
  rw [h_prod_rule]
  simp only [add_apply, smul_apply,
    smul_eq_mul]
  ring

omit [NeZero d] in
private lemma fderiv_binary_mul_apply
    {a b : E → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : E) (l : Fin d) :
    (fderiv ℝ (fun y => a y * b y) x) (EuclideanSpace.single l 1) =
      (fderiv ℝ a x) (EuclideanSpace.single l 1) * b x +
        a x * (fderiv ℝ b x) (EuclideanSpace.single l 1) :=
  fderiv_binary_mul_apply_diff (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x) l

private lemma contDiff_principal_summand
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      B.a y i j * (fderiv ℝ u y) (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) := by
  have h_a : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => B.a y i j) := B.contDiff_a i j
  have h_du : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    contDiff_partial hu i
  have h_dψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    contDiff_partial hψ j
  exact (h_a.mul h_du).mul h_dψ

private lemma hasCompactSupport_principal_summand
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ}
    (hψ_support : HasCompactSupport ψ) (i j : Fin d) :
    HasCompactSupport (fun y : E =>
      B.a y i j * (fderiv ℝ u y) (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) := by
  have h_dψ_support : HasCompactSupport (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  exact h_dψ_support.mul_left

private lemma tsupport_principal_summand_subset_tsupport_ψ
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ} (i j : Fin d) :
    tsupport (fun y : E =>
        B.a y i j * (fderiv ℝ u y) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) ⊆ tsupport ψ := by
  have h_dψ_tsupp : tsupport (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single j 1)
  refine subset_trans ?_ h_dψ_tsupp
  refine subset_trans (closure_mono ?_) (subset_refl _)
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro h0
  apply hx
  rw [h0]; ring

private lemma principal_summand_partial_decomp
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (i j l : Fin d) (x : E) :
    (fderiv ℝ (fun y : E =>
        B.a y i j * (fderiv ℝ u y) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
      (EuclideanSpace.single l 1) =
      (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
        B.a x i j *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
        B.a x i j * (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single l 1) := by
  have h_a : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => B.a y i j) := B.contDiff_a i j
  have h_du : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    contDiff_partial hu i
  have h_dψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    contDiff_partial hψ j
  exact fderiv_triple_mul_apply h_a h_du h_dψ x l

private lemma principal_summand_integral_zero
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : HasCompactSupport ψ) (hψ_tsub : tsupport ψ ⊆ Ω)
    (i j l : Fin d) :
    (∫ x in Ω, (fderiv ℝ (fun y : E => B.a y i j) x)
            (EuclideanSpace.single l 1) *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) +
      (∫ x in Ω, B.a x i j *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single l 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) +
      (∫ x in Ω, B.a x i j *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single l 1)) = 0 := by
  set F : E → ℝ := fun y =>
    B.a y i j * (fderiv ℝ u y) (EuclideanSpace.single i 1) *
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1) with hF_def
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_principal_summand B hu hψ i j
  have hF_support : HasCompactSupport F :=
    hasCompactSupport_principal_summand B hψ_support i j
  have hF_tsub : tsupport F ⊆ Ω :=
    (tsupport_principal_summand_subset_tsupport_ψ B (u := u) (ψ := ψ) i j).trans
      hψ_tsub
  have hzero := setIntegral_partial_eq_zero_of_compactSupport_subset
    (F := F) (l := l) hF_smooth hF_support hF_tsub
  have h_pointwise : ∀ x : E,
      (fderiv ℝ F x) (EuclideanSpace.single l 1) =
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
          B.a x i j *
              (fderiv ℝ (fun y : E =>
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
                (EuclideanSpace.single l 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
          B.a x i j * (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1) :=
    fun x => principal_summand_partial_decomp B hu hψ i j l x
  have h_int_eq :
      ∫ x in Ω, (fderiv ℝ F x) (EuclideanSpace.single l 1) =
        (∫ x in Ω,
          (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
              (fderiv ℝ u x) (EuclideanSpace.single i 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
            B.a x i j *
                (fderiv ℝ (fun y : E =>
                  (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
                  (EuclideanSpace.single l 1) *
                (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
            B.a x i j * (fderiv ℝ u x) (EuclideanSpace.single i 1) *
              (fderiv ℝ (fun y : E =>
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
                (EuclideanSpace.single l 1)) := by
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact h_pointwise x
  rw [h_int_eq] at hzero
  have h_smooth_T1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) := by
    have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1)) :=
      contDiff_partial (B.contDiff_a i j) l
    have h_du : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
      contDiff_partial hu i
    have h_dψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
      contDiff_partial hψ j
    exact (h_deTurckLieConnectionDifferenceDerivative.mul h_du).mul h_dψ
  have h_smooth_T2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        B.a x i j *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) := by
    have h_a : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => B.a y i j) := B.contDiff_a i j
    have h_dlu_du : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1)) :=
      contDiff_partial (contDiff_partial hu i) l
    have h_dψ : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
      contDiff_partial hψ j
    exact (h_a.mul h_dlu_du).mul h_dψ
  have h_smooth_T3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1)) := by
    have h_a : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => B.a y i j) := B.contDiff_a i j
    have h_du : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
      contDiff_partial hu i
    have h_dlψ_dψ : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
          (EuclideanSpace.single l 1)) :=
      contDiff_partial (contDiff_partial hψ j) l
    exact (h_a.mul h_du).mul h_dlψ_dψ
  have h_support_T1 : HasCompactSupport (fun x : E =>
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) := by
    have h_dψ_support : HasCompactSupport (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
      hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    exact h_dψ_support.mul_left
  have h_support_T2 : HasCompactSupport (fun x : E =>
        B.a x i j *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) := by
    have h_dψ_support : HasCompactSupport (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
      hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    exact h_dψ_support.mul_left
  have h_support_T3 : HasCompactSupport (fun x : E =>
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1)) := by
    have h_dlψ_support : HasCompactSupport (fun y : E =>
        (fderiv ℝ (fun y' : E =>
          (fderiv ℝ ψ y') (EuclideanSpace.single j 1)) y)
          (EuclideanSpace.single l 1)) := by
      have hψ_dj_support : HasCompactSupport (fun y : E =>
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
        hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
      exact hψ_dj_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
    exact h_dlψ_support.mul_left
  have h_int_T1 : Integrable (fun x : E =>
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1))
      (volume.restrict Ω) :=
    (h_smooth_T1.continuous.integrable_of_hasCompactSupport h_support_T1).restrict
  have h_int_T2 : Integrable (fun x : E =>
        B.a x i j *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1))
      (volume.restrict Ω) :=
    (h_smooth_T2.continuous.integrable_of_hasCompactSupport h_support_T2).restrict
  have h_int_T3 : Integrable (fun x : E =>
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1))
      (volume.restrict Ω) :=
    (h_smooth_T3.continuous.integrable_of_hasCompactSupport h_support_T3).restrict
  have hsplit_outer : ∫ x in Ω,
      ((fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
        B.a x i j *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) +
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1) =
      (∫ x in Ω,
        ((fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1) +
          B.a x i j *
              (fderiv ℝ (fun y : E =>
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
                (EuclideanSpace.single l 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1))) +
      ∫ x in Ω,
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1) :=
    integral_add (h_int_T1.add h_int_T2) h_int_T3
  rw [hsplit_outer] at hzero
  rw [integral_add h_int_T1 h_int_T2] at hzero
  exact hzero

private lemma zeroth_summand_integral_zero
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u ψ : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : HasCompactSupport ψ) (hψ_tsub : tsupport ψ ⊆ Ω)
    (l : Fin d) :
    (∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) +
      (∫ x in Ω, B.c x *
          (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x) +
      (∫ x in Ω, B.c x * u x *
          (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) = 0 := by
  set F : E → ℝ := fun y => B.c y * u y * ψ y with hF_def
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (B.smooth_c.mul hu).mul hψ
  have hF_support : HasCompactSupport F := by
    exact hψ_support.mul_left
  have hF_tsub : tsupport F ⊆ Ω := by
    refine subset_trans ?_ hψ_tsub
    refine subset_trans (closure_mono ?_) (subset_refl _)
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    change B.c x * u x * ψ x = 0
    rw [h0]; ring
  have hzero := setIntegral_partial_eq_zero_of_compactSupport_subset
    (F := F) (l := l) hF_smooth hF_support hF_tsub
  have h_pointwise : ∀ x : E,
      (fderiv ℝ F x) (EuclideanSpace.single l 1) =
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x +
          B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) :=
    fun x => fderiv_triple_mul_apply B.smooth_c hu hψ x l
  have h_int_eq :
      ∫ x in Ω, (fderiv ℝ F x) (EuclideanSpace.single l 1) =
        (∫ x in Ω,
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
            B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x +
            B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) := by
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact h_pointwise x
  rw [h_int_eq] at hzero
  have h_smooth_T1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) := by
    have h_dlc : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1)) :=
      contDiff_partial B.smooth_c l
    exact (h_dlc.mul hu).mul hψ
  have h_smooth_T2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x) := by
    have h_dlu : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ u x) (EuclideanSpace.single l 1)) :=
      contDiff_partial hu l
    exact (B.smooth_c.mul h_dlu).mul hψ
  have h_smooth_T3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) := by
    have h_dlψ : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) :=
      contDiff_partial hψ l
    exact (B.smooth_c.mul hu).mul h_dlψ
  have h_support_T1 : HasCompactSupport (fun x : E =>
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) :=
    hψ_support.mul_left
  have h_support_T2 : HasCompactSupport (fun x : E =>
        B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x) :=
    hψ_support.mul_left
  have h_support_T3 : HasCompactSupport (fun x : E =>
        B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) := by
    have h_dlψ_support : HasCompactSupport (fun x : E =>
        (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) :=
      hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
    exact h_dlψ_support.mul_left
  have h_int_T1 : Integrable (fun x : E =>
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x)
      (volume.restrict Ω) :=
    (h_smooth_T1.continuous.integrable_of_hasCompactSupport h_support_T1).restrict
  have h_int_T2 : Integrable (fun x : E =>
        B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x)
      (volume.restrict Ω) :=
    (h_smooth_T2.continuous.integrable_of_hasCompactSupport h_support_T2).restrict
  have h_int_T3 : Integrable (fun x : E =>
        B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1))
      (volume.restrict Ω) :=
    (h_smooth_T3.continuous.integrable_of_hasCompactSupport h_support_T3).restrict
  have hsplit_outer : ∫ x in Ω,
      ((fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
        B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x) +
        B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) =
      (∫ x in Ω,
        ((fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          B.c x * (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x)) +
      ∫ x in Ω,
        B.c x * u x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) :=
    integral_add (h_int_T1.add h_int_T2) h_int_T3
  rw [hsplit_outer] at hzero
  rw [integral_add h_int_T1 h_int_T2] at hzero
  exact hzero

def perturbedSource
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (u f : E → ℝ) (l : Fin d) (x : E) : ℝ :=
  (fderiv ℝ f x) (EuclideanSpace.single l 1) -
    (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x +
  ∑ i : Fin d, ∑ j : Fin d,
    (fderiv ℝ (fun y : E =>
      (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
      (EuclideanSpace.single j 1)

private lemma contDiff_perturbedSource
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (perturbedSource B u f l) := by
  unfold perturbedSource
  have h_dlf : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      (fderiv ℝ f x) (EuclideanSpace.single l 1)) :=
    contDiff_partial hf l
  have h_dlc : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1)) :=
    contDiff_partial B.smooth_c l
  have h_dlc_u : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x) :=
    h_dlc.mul hu
  refine (h_dlf.sub h_dlc_u).add ?_
  refine ContDiff.sum ?_
  intro i _
  refine ContDiff.sum ?_
  intro j _
  have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1)) :=
    contDiff_partial (B.contDiff_a i j) l
  have h_diu : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    contDiff_partial hu i
  exact contDiff_partial (h_deTurckLieConnectionDifferenceDerivative.mul h_diu) j

omit [NeZero d] in
private lemma ibp_smooth_against_test
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : HasCompactSupport ψ) (hψ_tsub : tsupport ψ ⊆ Ω)
    (l : Fin d) :
    ∫ x in Ω, f x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) =
      -∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x := by
  have hf_C1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have h_weak := DeGiorgi.HasWeakPartialDeriv.of_contDiff (d := d) hΩ
    (i := l) (f := f) hf_C1
  exact h_weak ψ hψ hψ_support hψ_tsub

private lemma ibp_principal_correction
    {Ω : Set E} (hΩ : IsOpen Ω) (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : HasCompactSupport ψ) (hψ_tsub : tsupport ψ ⊆ Ω)
    (l i j : Fin d) :
    ∫ x in Ω,
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1) =
      -∫ x in Ω, (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1) * ψ x := by
  have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1)) :=
    contDiff_partial (B.contDiff_a i j) l
  have h_diu : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    contDiff_partial hu i
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) := h_deTurckLieConnectionDifferenceDerivative.mul h_diu
  exact ibp_smooth_against_test (l := j) hg_smooth hΩ hψ hψ_support hψ_tsub

private lemma bilin_integrand_pieces_integrable
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u v : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_support : HasCompactSupport v) :
    (Integrable (fun x => B.principalIntegrand u v x) (volume.restrict Ω)) ∧
    (Integrable (fun x => B.c x * u x * v x) (volume.restrict Ω)) ∧
    (∀ i j : Fin d, Integrable (fun x => B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ v x) (EuclideanSpace.single j 1)) (volume.restrict Ω)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h_cont : Continuous (B.principalIntegrand u v) :=
      B.continuous_principalIntegrand (hu.of_le (by norm_cast)) (hv.of_le (by norm_cast))
    have h_support : HasCompactSupport (B.principalIntegrand u v) := by
      unfold SmoothEllipticBilinearForm.principalIntegrand
      have h_dv_support : ∀ j : Fin d, HasCompactSupport (fun x : E =>
          (fderiv ℝ v x) (EuclideanSpace.single j 1)) :=
        fun j => hv_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
      apply HasCompactSupport.intro' hv_support (isClosed_tsupport _)
      intro x hx
      have hx_eq : v =ᶠ[𝓝 x] 0 :=
        (isClosed_tsupport (f := v)).isOpen_compl.eventually_mem hx |>.mono
          (fun y hy => image_eq_zero_of_notMem_tsupport hy)
      have h_dv_zero : ∀ j : Fin d,
          (fderiv ℝ v x) (EuclideanSpace.single j 1) = 0 := by
        intro j
        rw [Filter.EventuallyEq.fderiv_eq hx_eq]
        simp
      rw [Finset.sum_eq_zero]
      intro i _
      rw [Finset.sum_eq_zero]
      intro j _
      rw [h_dv_zero j]
      ring
    exact (h_cont.integrable_of_hasCompactSupport h_support).restrict
  · have h_cont : Continuous (fun x => B.c x * u x * v x) :=
      (B.continuous_c.mul hu.continuous).mul hv.continuous
    have h_support : HasCompactSupport (fun x => B.c x * u x * v x) :=
      hv_support.mul_left
    exact (h_cont.integrable_of_hasCompactSupport h_support).restrict
  · intro i j
    have h_cont : Continuous (fun x : E =>
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ v x) (EuclideanSpace.single j 1)) := by
      refine ((B.continuous_a i j).mul ?_).mul ?_
      · exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
      · exact (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have h_support : HasCompactSupport (fun x : E =>
        B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ v x) (EuclideanSpace.single j 1)) := by
      have h_dv_support : HasCompactSupport (fun x : E =>
          (fderiv ℝ v x) (EuclideanSpace.single j 1)) :=
        hv_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
      exact h_dv_support.mul_left
    exact (h_cont.integrable_of_hasCompactSupport h_support).restrict

private lemma bilin_decomp
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u v : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_support : HasCompactSupport v) :
    B.bilin u v =
      (∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ v x) (EuclideanSpace.single j 1)) +
      ∫ x in Ω, B.c x * u x * v x := by
  classical
  obtain ⟨h_princ_int, h_zero_int, h_summand_int⟩ :=
    bilin_integrand_pieces_integrable B hu hv hv_support
  unfold SmoothEllipticBilinearForm.bilin
  rw [integral_add h_princ_int h_zero_int]
  congr 1
  unfold SmoothEllipticBilinearForm.principalIntegrand
  rw [integral_finsetSum (s := Finset.univ) (f := fun (i : Fin d) (x : E) =>
      ∑ j : Fin d, B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ v x) (EuclideanSpace.single j 1))
    (fun i _ => integrable_finsetSum _ (fun j _ => h_summand_int i j))]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [integral_finsetSum (s := Finset.univ) (f := fun (j : Fin d) (x : E) =>
      B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ v x) (EuclideanSpace.single j 1))
    (fun j _ => h_summand_int i j)]

omit [NeZero d] in
private lemma mixed_partial_symm
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E) (i l : Fin d) :
    (fderiv ℝ (fun y : E =>
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single l 1) =
      (fderiv ℝ (fun y : E =>
        (fderiv ℝ u y) (EuclideanSpace.single l 1)) x)
        (EuclideanSpace.single i 1) := by
  set f' : E → (E →L[ℝ] ℝ) := fderiv ℝ u with hf'_def
  set f'' : E →L[ℝ] (E →L[ℝ] ℝ) := fderiv ℝ f' x with hf''_def
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hf'_diff : Differentiable ℝ f' :=
    (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h_hasFDerivAt_u : ∀ y : E, HasFDerivAt u (f' y) y :=
    fun y => (hu_diff y).hasFDerivAt
  have h_hasFDerivAt_f' : HasFDerivAt f' f'' x := (hf'_diff x).hasFDerivAt
  have h_symm := second_derivative_symmetric (𝕜 := ℝ) (f' := f')
    h_hasFDerivAt_u h_hasFDerivAt_f' (EuclideanSpace.single l 1)
    (EuclideanSpace.single i 1)
  have h_apply_e_i : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have h_apply_e_l : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt
  have h_lhs_HasFDerivAt :
      HasFDerivAt (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).comp f'') x :=
    h_apply_e_i.comp x h_hasFDerivAt_f'
  have h_rhs_HasFDerivAt :
      HasFDerivAt (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single l (1 : ℝ))).comp f'') x :=
    h_apply_e_l.comp x h_hasFDerivAt_f'
  rw [h_lhs_HasFDerivAt.fderiv, h_rhs_HasFDerivAt.fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
        (f'' (EuclideanSpace.single l 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
        (f'' (EuclideanSpace.single i 1))
  simp only [ContinuousLinearMap.apply_apply]
  exact h_symm

private theorem bilin_partial_eq_integral_perturbed
    {Ω : Set E} (hΩ : IsOpen Ω) (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ} (h_weak : B.IsSmoothWeakSolution u f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : HasCompactSupport ψ) (hψ_tsub : tsupport ψ ⊆ Ω)
    (l : Fin d) :
    B.bilin (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1)) ψ =
      ∫ x in Ω, perturbedSource B u f l x * ψ x := by
  classical
  obtain ⟨hu, hu_test⟩ := h_weak
  have hu_l : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ u y) (EuclideanSpace.single l 1)) := contDiff_partial hu l
  have hψ_l : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := contDiff_partial hψ l
  have hψ_l_support : HasCompactSupport (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) :=
    hψ_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
  have hψ_l_tsub : tsupport (fun y : E =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single l 1)).trans
      hψ_tsub
  have h_lhs := bilin_decomp B hu_l hψ hψ_support
  have h_orig := bilin_decomp B hu hψ_l hψ_l_support
  have h_orig_eq : B.bilin u (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) =
      ∫ x in Ω, f x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) :=
    hu_test (fun y : E => (fderiv ℝ ψ y) (EuclideanSpace.single l 1))
      hψ_l hψ_l_support hψ_l_tsub
  have h_ibp_f : ∫ x in Ω, f x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) =
      -∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x :=
    ibp_smooth_against_test hf hΩ hψ hψ_support hψ_tsub l
  have h_ibp_correction : ∀ i j : Fin d,
      ∫ x in Ω,
        (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
          (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1) =
      -∫ x in Ω, (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1) * ψ x :=
    fun i j => ibp_principal_correction hΩ B hu hψ hψ_support hψ_tsub l i j
  have h_princ_zero := fun i j =>
    principal_summand_integral_zero B hu hψ hψ_support hψ_tsub i j l
  have h_zero_zero := zeroth_summand_integral_zero B hu hψ hψ_support hψ_tsub l
  rw [h_lhs]
  have h_princ_substitute : ∀ i j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1) =
      (-∫ x in Ω, (fderiv ℝ (fun y : E => B.a y i j) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) -
      ∫ x in Ω, B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
          (EuclideanSpace.single l 1) := by
    intro i j
    have := h_princ_zero i j
    linarith
  have h_lhs_swap : ∀ i j : Fin d,
      ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single l 1)) x)
          (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1) =
      ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1) := by
    intro i j
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    change B.a x i j * (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single l 1)) x)
          (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1) =
      B.a x i j * (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1)
    rw [(mixed_partial_symm hu x i l).symm]
  have h_lhs_swap_sum :
      (∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single l 1)) x)
          (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) =
      (∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    exact h_lhs_swap i j
  rw [h_lhs_swap_sum]
  set S₁ : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω,
      (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
      (fderiv ℝ u x) (EuclideanSpace.single i 1) *
      (fderiv ℝ ψ x) (EuclideanSpace.single j 1) with hS₁_def
  set S₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
      (fderiv ℝ u x) (EuclideanSpace.single i 1) *
      (fderiv ℝ (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
        (EuclideanSpace.single l 1) with hS₂_def
  set Z₁ : ℝ := ∫ x in Ω, B.c x *
      (fderiv ℝ u x) (EuclideanSpace.single l 1) * ψ x with hZ₁_def
  set Z₂ : ℝ := ∫ x in Ω, B.c x * u x *
      (fderiv ℝ ψ x) (EuclideanSpace.single l 1) with hZ₂_def
  set Z₃ : ℝ := ∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) *
      u x * ψ x with hZ₃_def
  have h_principal_sum_eq :
      (∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single l 1) *
        (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) = -S₁ - S₂ := by
    rw [hS₁_def, hS₂_def]
    have hsubst : ∀ i j : Fin d,
        (∫ x in Ω, B.a x i j *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single l 1) *
          (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) =
        ((-∫ x in Ω, (fderiv ℝ (fun y : E => B.a y i j) x)
              (EuclideanSpace.single l 1) *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) -
          ∫ x in Ω, B.a x i j *
            (fderiv ℝ u x) (EuclideanSpace.single i 1) *
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
              (EuclideanSpace.single l 1)) := h_princ_substitute
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => hsubst i j))]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [h_principal_sum_eq]
  have h_Z : Z₁ = -Z₃ - Z₂ := by
    rw [hZ₁_def, hZ₂_def, hZ₃_def]
    have := h_zero_zero
    linarith
  change -S₁ - S₂ + Z₁ = ∫ x in Ω, perturbedSource B u f l x * ψ x
  rw [h_Z]
  have h_orig_combined : S₂ + Z₂ =
      ∫ x in Ω, f x * (fderiv ℝ ψ x) (EuclideanSpace.single l 1) := by
    have h_S₂_swap : S₂ = ∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω, B.a x i j *
        (fderiv ℝ u x) (EuclideanSpace.single i 1) *
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) x)
          (EuclideanSpace.single j 1) := by
      rw [hS₂_def]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change B.a x i j * (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) x)
            (EuclideanSpace.single l 1) =
        B.a x i j * (fderiv ℝ u x) (EuclideanSpace.single i 1) *
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) x)
            (EuclideanSpace.single j 1)
      rw [mixed_partial_symm hψ x j l]
    have h_eq : S₂ + Z₂ = B.bilin u (fun y : E =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := by
      rw [h_orig, h_S₂_swap, hZ₂_def]
    rw [h_eq, h_orig_eq]
  have h_S₂_Z₂ : S₂ + Z₂ =
      -∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x := by
    rw [h_orig_combined, h_ibp_f]
  have h_S₁_eq_neg_correction : S₁ = -(∑ i : Fin d, ∑ j : Fin d,
      ∫ x in Ω, (fderiv ℝ (fun y : E =>
        (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x) := by
    rw [hS₁_def]
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω,
              (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
              (fderiv ℝ u x) (EuclideanSpace.single i 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1)) =
        ∑ i : Fin d, ∑ j : Fin d, -(-(∫ x in Ω,
              (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
              (fderiv ℝ u x) (EuclideanSpace.single i 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1))) by simp]
    rw [show (∑ i : Fin d, ∑ j : Fin d, -(-(∫ x in Ω,
              (fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single l 1) *
              (fderiv ℝ u x) (EuclideanSpace.single i 1) *
              (fderiv ℝ ψ x) (EuclideanSpace.single j 1)))) =
        ∑ i : Fin d, ∑ j : Fin d, -(∫ x in Ω,
              (fderiv ℝ (fun y : E =>
                (fderiv ℝ (fun z : E => B.a z i j) y)
                  (EuclideanSpace.single l 1) *
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
                (EuclideanSpace.single j 1) * ψ x) by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      have h := h_ibp_correction i j
      linarith]
    simp only [Finset.sum_neg_distrib]
  rw [h_S₁_eq_neg_correction]
  have h_dlf : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      (fderiv ℝ f x) (EuclideanSpace.single l 1)) :=
    contDiff_partial hf l
  have h_dlc_u : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x) :=
    (contDiff_partial B.smooth_c l).mul hu
  have h_pert_ψ_int :
      Integrable (fun x : E => perturbedSource B u f l x * ψ x)
        (volume.restrict Ω) := by
    have h_pert_smooth : ContDiff ℝ (⊤ : ℕ∞) (perturbedSource B u f l) :=
      contDiff_perturbedSource B hu hf l
    have h_support : HasCompactSupport (fun x : E =>
        perturbedSource B u f l x * ψ x) := hψ_support.mul_left
    exact ((h_pert_smooth.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      h_support).restrict
  have h_pert_decomp : ∫ x in Ω, perturbedSource B u f l x * ψ x =
      (∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x) -
      (∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) +
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω,
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x := by
    have hpw : ∀ x : E, perturbedSource B u f l x * ψ x =
        (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
        (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1)) * ψ x := by
      intro x
      unfold perturbedSource
      ring
    have h_int_eq : ∫ x in Ω, perturbedSource B u f l x * ψ x =
        ∫ x in Ω, ((fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1)) * ψ x) := by
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall hpw
    rw [h_int_eq]
    have h_T1_int : Integrable (fun x : E =>
        (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x)
        (volume.restrict Ω) :=
      ((h_dlf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
        hψ_support.mul_left).restrict
    have h_T2_int : Integrable (fun x : E =>
        (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x)
        (volume.restrict Ω) :=
      ((h_dlc_u.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
        hψ_support.mul_left).restrict
    have h_correction_smooth : ∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x) := by
      intro i j
      have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1)) :=
        contDiff_partial (B.contDiff_a i j) l
      have h_diu : ContDiff ℝ (⊤ : ℕ∞) (fun y : E =>
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
        contDiff_partial hu i
      have h_pj : ContDiff ℝ (⊤ : ℕ∞) (fun x : E =>
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1)) :=
        contDiff_partial (h_deTurckLieConnectionDifferenceDerivative.mul h_diu) j
      exact h_pj.mul hψ
    have h_correction_int : ∀ i j : Fin d, Integrable (fun x : E =>
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x) (volume.restrict Ω) := by
      intro i j
      exact (((h_correction_smooth i j).continuous).integrable_of_hasCompactSupport
        hψ_support.mul_left).restrict
    have h_sum_int : Integrable (fun x : E =>
        (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1)) * ψ x) (volume.restrict Ω) := by
      have heq : (fun x : E =>
          (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1)) * ψ x) =
        (fun x : E => ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1) * ψ x) := by
        funext x; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
      rw [heq]
      exact integrable_finsetSum _
        (fun i _ => integrable_finsetSum _ (fun j _ => h_correction_int i j))
    have h_form_eq : (fun x : E =>
          (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1)) * ψ x) =
        (fun x : E =>
          ((fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) +
          (∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single j 1) * ψ x)) := by
      funext x
      rw [Finset.sum_mul]
      refine congrArg (fun e =>
          (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
            (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x + e)
        ?_
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
    rw [show (∫ x in Ω,
          (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          (∑ i : Fin d, ∑ j : Fin d, (fderiv ℝ (fun y : E =>
            (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single j 1)) * ψ x) =
        ∫ x in Ω,
          ((fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) +
          (∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single j 1) * ψ x) by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have := congr_fun h_form_eq x
      exact this]
    have h_correction_sum_int : Integrable (fun x : E => ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x) (volume.restrict Ω) :=
      integrable_finsetSum _
        (fun i _ => integrable_finsetSum _ (fun j _ => h_correction_int i j))
    have hLHS : ∫ x in Ω,
          (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x +
          (∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single j 1) * ψ x) =
        (∫ x in Ω,
          (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x -
          (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) +
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
            (fderiv ℝ (fun y : E =>
              (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
                (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single j 1) * ψ x) :=
      integral_add (h_T1_int.sub h_T2_int) h_correction_sum_int
    rw [hLHS]
    rw [integral_sub h_T1_int h_T2_int]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
        (fun j _ => h_correction_int i j))]
    refine congrArg (fun e =>
        ((∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x) -
          ∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x) + e)
      ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finsetSum _ (fun j _ => h_correction_int i j)]
  rw [h_pert_decomp]
  change -(-(∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω,
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x)) - S₂ + (-Z₃ - Z₂) =
      ((∫ x in Ω, (fderiv ℝ f x) (EuclideanSpace.single l 1) * ψ x) -
      (∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x)) +
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in Ω,
        (fderiv ℝ (fun y : E =>
          (fderiv ℝ (fun z : E => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single j 1) * ψ x
  have hZ₃_explicit : Z₃ =
      ∫ x in Ω, (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x * ψ x := by
    rw [hZ₃_def]
  rw [hZ₃_explicit]
  linarith

theorem partial_smooth_weak_solution
    {Ω : Set E} (hΩ : IsOpen Ω) (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ} (h_weak : B.IsSmoothWeakSolution u f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : Fin d) :
    B.IsSmoothWeakSolution
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1))
      (perturbedSource B u f l) := by
  refine ⟨contDiff_partial h_weak.1 l, ?_⟩
  intro ψ hψ hψ_support hψ_tsub
  exact bilin_partial_eq_integral_perturbed hΩ B h_weak hf hψ hψ_support hψ_tsub l

theorem partial_u_in_h2_local
    {Ω : Set E} (hΩ : IsOpen Ω) (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ} (h_weak : B.IsSmoothWeakSolution u f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {Ω'' : Set E} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω''))
    (h_room : Metric.cthickening 2 (closure Ω'') ⊆ Ω) (l : Fin d) :
    ∀ i k : Fin d, ∃ g : E → ℝ,
      MemLp g 2 (volume.restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := d) k g
        (fun y : E => (fderiv ℝ
          (fun z : E => (fderiv ℝ u z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set E, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧ closure Ω' ⊆ Ω ∧
        IsCompact (closure Ω') ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∫ x in Ω'', g x ^ 2 ∂(volume : Measure E) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin d, ((fderiv ℝ
                    (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1)) x)
                    (EuclideanSpace.single j 1))^2
                ∂(volume : Measure E) +
              ∫ x in Ω', ((fderiv ℝ u x) (EuclideanSpace.single l 1))^2
                ∂(volume : Measure E) +
              ∫ x in Ω', (perturbedSource B u f l x)^2 ∂(volume : Measure E)) := by
  classical
  have h_part_weak : B.IsSmoothWeakSolution
      (fun y : E => (fderiv ℝ u y) (EuclideanSpace.single l 1))
      (perturbedSource B u f l) :=
    partial_smooth_weak_solution hΩ B h_weak hf l
  have h_pert_l2 : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp (perturbedSource B u f l) 2 (volume.restrict Ω') := by
    intro Ω' hΩ'_cc
    have h_smooth : ContDiff ℝ (⊤ : ℕ∞) (perturbedSource B u f l) :=
      contDiff_perturbedSource B h_weak.1 hf l
    have h_cont : Continuous (perturbedSource B u f l) := h_smooth.continuous
    have h_volume_lt_top : volume Ω' < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) hΩ'_cc.measure_lt_top
    have : IsFiniteMeasure (volume.restrict Ω') := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact h_volume_lt_top
    obtain ⟨M, hM⟩ := hΩ'_cc.bddAbove_image h_cont.abs.continuousOn
    refine MemLp.of_bound h_cont.aestronglyMeasurable (max M 0) ?_
    rw [ae_restrict_iff (μ := volume) (s := Ω')
      ((isClosed_le (h_cont.norm) continuous_const).measurableSet)]
    refine Filter.Eventually.of_forall ?_
    intro x hx
    have hx_closure : x ∈ closure Ω' := subset_closure hx
    have h := hM (Set.mem_image_of_mem _ hx_closure)
    rw [Real.norm_eq_abs]
    exact h.trans (le_max_left _ _)
  obtain ⟨C, hC_nn, h_eng⟩ := local_smooth_solution (d := d) B
    hΩ'' hΩ''_compact_closure h_room
  intro i k
  obtain ⟨g, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, hbound⟩ := h_eng h_part_weak h_pert_l2 i k
  exact ⟨g, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, C, hC_nn, hbound⟩

end DifferentialGeometry.Analysis.Sobolev.NirenbergIteration
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/Iteration.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/NirenbergH2.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] in
private lemma memLp_two_contDiff_hasCompactSupport_restrict
    {f : EuclN → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (Ω' : Set EuclN) :
    MemLp f 2 ((volume : Measure EuclN).restrict Ω') :=
  (hf_cd.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    hf_cs).restrict _

theorem tensor_h2_local_chartComp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    {Ω'' : Set EuclN} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∀ i k : Fin (Module.finrank ℝ E), ∃ g_ik : EuclN → ℝ,
      MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k g_ik
        (fun y : EuclN =>
          (fderiv ℝ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
            (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set EuclN, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧
        closure Ω' ⊆ (Set.univ : Set EuclN) ∧
        IsCompact (closure Ω') ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EuclN) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin (Module.finrank ℝ E),
                    ((fderiv ℝ
                      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) x)
                        (EuclideanSpace.single j 1)) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (tensorComponentEuclid (I := I) (M := M) g r s T α P₀ x) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (tensorComponentWeakRHS (I := I) (M := M)
                    g r s T F α P₀ x) ^ 2
                ∂(volume : Measure EuclN)) := by
  classical
  have h_weak :
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponent_isSmoothWeakSolution (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hRHS_cd : ContDiff ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  have hRHS_cs : HasCompactSupport
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponentWeakRHS_hasCompactSupport (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hf_l2_local : ∀ {Ω' : Set EuclN}, IsCompact (closure Ω') →
      MemLp (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        2 ((volume : Measure EuclN).restrict Ω') := by
    intro Ω' _
    exact memLp_two_contDiff_hasCompactSupport_restrict (E := E)
      hRHS_cd hRHS_cs Ω'
  have h_room :
      Metric.cthickening 2 (closure Ω'') ⊆ (Set.univ : Set EuclN) :=
    fun y _ => Set.mem_univ y
  obtain ⟨C, hC_nn, h_eng⟩ := local_smooth_solution
    (d := Module.finrank ℝ E)
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
    hΩ'' hΩ''_compact_closure h_room
  intro i k
  obtain ⟨g_ik, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, hbound⟩ := h_eng h_weak hf_l2_local i k
  exact ⟨g_ik, hg_memLp, hg_weak, Ω', hΩ'_open, hΩ''_in_Ω', hΩ'_in,
    hΩ'_compact, C, hC_nn, hbound⟩

theorem tensor_h2_local_chartComp_all
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : ∀ P₀ : CompIdx E r s,
      tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    {Ω'' : Set EuclN} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∀ (P₀ : CompIdx E r s) (i k : Fin (Module.finrank ℝ E)),
      ∃ g_ik : EuclN → ℝ,
      MemLp g_ik 2 ((volume : Measure EuclN).restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k g_ik
        (fun y : EuclN =>
          (fderiv ℝ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
            (EuclideanSpace.single i 1)) Ω'' ∧
      ∃ Ω' : Set EuclN, IsOpen Ω' ∧ closure Ω'' ⊆ Ω' ∧
        closure Ω' ⊆ (Set.univ : Set EuclN) ∧
        IsCompact (closure Ω') ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EuclN) ≤
            C * (∫ x in Ω',
                  ∑ j : Fin (Module.finrank ℝ E),
                    ((fderiv ℝ
                      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) x)
                        (EuclideanSpace.single j 1)) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (tensorComponentEuclid (I := I) (M := M) g r s T α P₀ x) ^ 2
                ∂(volume : Measure EuclN) +
              ∫ x in Ω',
                  (tensorComponentWeakRHS (I := I) (M := M)
                    g r s T F α P₀ x) ^ 2
                ∂(volume : Measure EuclN)) :=
  fun P₀ => tensor_h2_local_chartComp (I := I) (M := M)
    g r s T F α hK hK_target P₀ hT_support hF_support (hT_K P₀) hweak hΩ'' hΩ''_compact_closure

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/NirenbergH2.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapStep.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergIteration
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section ChartPerturbedSource

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [T2Space M] in
theorem tensorComponent_perturbedSource_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞
      (perturbedSource (d := Module.finrank ℝ E)
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        l) := by
  classical
  have hu_cd : ContDiff ℝ ∞
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
    tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P₀ hT_support
  have hf_cd : ContDiff ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  set B := tensorPrincipalForm (I := I) (M := M) g α hK hK_target with hB_def
  set u := tensorComponentEuclid (I := I) (M := M) g r s T α P₀ with hu_def
  set f := tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀
    with hf_def
  unfold perturbedSource
  have h_dlf : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ f x) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_dlc : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ B.c) :=
      B.smooth_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_dlc_u : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclN =>
      (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x) :=
    h_dlc.mul hu_cd
  refine (h_dlf.sub h_dlc_u).add ?_
  refine ContDiff.sum ?_
  intro i _
  refine ContDiff.sum ?_
  intro j _
  have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun z : EuclN => B.a z i j)) :=
      (B.contDiff_a i j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_diu : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ u y) (EuclideanSpace.single i 1)) := by
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have h_prod : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    h_deTurckLieConnectionDifferenceDerivative.mul h_diu
  have h_fderiv_prod : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y : EuclN =>
      (fderiv ℝ (fun z : EuclN => B.a z i j) y) (EuclideanSpace.single l 1) *
        (fderiv ℝ u y) (EuclideanSpace.single i 1))) :=
    h_prod.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h_fderiv_prod

theorem tensorComponent_partial_isSmoothWeakSolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    (l : Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (fun y : EuclN =>
        (fderiv ℝ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y)
          (EuclideanSpace.single l 1))
      (perturbedSource (d := Module.finrank ℝ E)
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        l) := by
  classical
  have h_base :
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponent_isSmoothWeakSolution (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞)
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  exact partial_smooth_weak_solution (d := Module.finrank ℝ E)
    (Ω := (Set.univ : Set EuclN)) isOpen_univ
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target)
    h_base hf_cd l

end ChartPerturbedSource

section GenericAdapter

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem memW1p_of_smooth_compactSupport_anyOpen
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) {p : ℝ≥0∞} :
    DeGiorgi.MemW1p p ψ Ω := by
  classical
  refine ⟨(hψ_smooth.continuous.memLp_of_hasCompactSupport
    (μ := (volume : Measure EE)) hψ_compact).restrict _, ?_⟩
  intro i
  refine ⟨fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1), ?_, ?_⟩
  · have h_cont : Continuous
        (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
      (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have h_compact : HasCompactSupport
        (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
      hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    exact (h_cont.memLp_of_hasCompactSupport
      (μ := (volume : Measure EE)) h_compact).restrict _
  · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ_open
      (hψ_smooth.of_le (by norm_cast))

omit [NeZero d] in
theorem memWkp_of_smooth_compactSupport_anyOpen
    {Ω : Set EE} (hΩ_open : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    MemWkp (d := d) k p ψ Ω := by
  classical
  induction k generalizing ψ with
  | zero =>
      rw [MemWkp_zero]
      exact (hψ_smooth.continuous.memLp_of_hasCompactSupport
        (μ := (volume : Measure EE)) hψ_compact).restrict _
  | succ k ih =>
      rw [MemWkp_succ]
      have hψ_W1p : DeGiorgi.MemW1p p ψ Ω :=
        memW1p_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hψ_smooth hψ_compact
      refine ⟨hψ_W1p, ?_⟩
      intro i
      have h_ae := chosenWeakPartial_smooth_ae_eq (d := d) hp hΩ_open hψ_smooth
        hψ_W1p i
      have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_classical_compact : HasCompactSupport
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      have h_ih_classical := ih h_classical_smooth h_classical_compact
      exact (MemWkp_congr_ae (d := d) hp hΩ_open h_ae).mpr h_ih_classical

omit [NeZero d] in
private theorem iterWeakPartial_smooth_ae_eq_iterClassical_anyOpen
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set EE} (hΩ_open : IsOpen Ω) :
    ∀ (j : ℕ) (β : Fin j → Fin d) {ψ : EE → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      iterWeakPartial (d := d) p j β ψ Ω
        =ᵐ[volume.restrict Ω] iterClassicalPartial (d := d) j β ψ := by
  intro j
  induction j with
  | zero =>
      intro β ψ _ _
      rw [iterWeakPartial_zero, iterClassicalPartial_zero]
  | succ j ih =>
      intro β ψ hψ_smooth hψ_compact
      rw [iterWeakPartial_succ, iterClassicalPartial_succ]
      have hψ_W1p : DeGiorgi.MemW1p p ψ Ω :=
        memW1p_of_smooth_compactSupport_anyOpen (d := d) hΩ_open hψ_smooth hψ_compact
      have h_ae := chosenWeakPartial_smooth_ae_eq (d := d) hp hΩ_open hψ_smooth
        hψ_W1p (β 0)
      have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_classical_compact : HasCompactSupport
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)
      have h_ih := ih (fun i : Fin j => β i.succ) h_classical_smooth h_classical_compact
      have h_iter_congr := iterWeakPartial_ae_congr (d := d) hp hΩ_open j
        (fun i : Fin j => β i.succ) h_ae
      exact h_iter_congr.trans h_ih

omit [NeZero d] in
lemma hasCompactSupport_sq {h : EE → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (fun x => h x ^ 2) := by
  have h_eq : (fun x => h x ^ 2) = h * h := by funext x; rw [Pi.mul_apply, sq]
  rw [h_eq]
  exact hh.mul_right

private lemma le_rpow_half_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  have h_xpow : x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
    norm_num
  conv_lhs => rw [h_xpow]
  exact ENNReal.rpow_le_rpow h (by norm_num)

lemma rpow_half_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [show S = Real.sqrt S * Real.sqrt S from (Real.mul_self_sqrt hS).symm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (ENNReal.ofReal (Real.sqrt S)) * (ENNReal.ofReal (Real.sqrt S)) =
      (ENNReal.ofReal (Real.sqrt S)) ^ 2 from by ring,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

omit [NeZero d] in
private lemma eLpNorm_two_sq_eq_ofReal_integral_sq
    {Ω : Set EE} {h : EE → ℝ}
    (hh_l2 : MemLp h 2 (volume.restrict Ω)) :
    (eLpNorm h 2 (volume.restrict Ω)) ^ 2 =
      ENNReal.ofReal (∫ x in Ω, h x ^ 2 ∂(volume : Measure EE)) := by
  classical
  have h_sq_lintegral :
      (eLpNorm h 2 (volume.restrict Ω)) ^ 2 =
        ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume.restrict Ω) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
      hh_l2.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
    rw [h2]
    have h_inner_eq : ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂(volume.restrict Ω) =
        ∫⁻ x, (‖h x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume.restrict Ω) := by
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
    rw [h_inner_eq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h_sq_lintegral]
  have h_pt : ∀ x : EE, (‖h x‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (h x ^ 2) := by
    intro x
    rw [← Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [show h x ^ 2 = h x * h x from by ring, enorm_mul]
    rw [show (‖h x‖ₑ : ℝ≥0∞) ^ 2 = ‖h x‖ₑ * ‖h x‖ₑ from by ring]
  rw [lintegral_congr (fun x => h_pt x)]
  have h_sq_int : Integrable (fun x => h x ^ 2) (volume.restrict Ω) := by
    have := hh_l2.integrable_sq
    simpa [pow_two] using this
  have h_sq_nn : 0 ≤ᵐ[volume.restrict Ω] fun x => h x ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  exact (ofReal_integral_eq_lintegral_ofReal h_sq_int h_sq_nn).symm

theorem smooth_cc_h2_local_memWkp_two
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    {Ω'' : Set EE} (hΩ'' : IsOpen Ω'')
    (hΩ''_compact_closure : IsCompact (closure Ω'')) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u f : EE → ℝ}, B.IsSmoothWeakSolution u f →
        HasCompactSupport u → ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      MemWkp (d := d) 2 2 u Ω'' ∧
        iteratedWeakSobolevNorm (d := d) 2 2 u Ω'' ≤
          ENNReal.ofReal
            (C * Real.sqrt
              ((∫ x, ∑ j : Fin d,
                  ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
                  ∂(volume : Measure EE)) +
                (∫ x, (u x) ^ 2 ∂(volume : Measure EE)) +
                (∫ x, (f x) ^ 2 ∂(volume : Measure EE)))) := by
  classical
  have h_room :
      Metric.cthickening 2 (closure Ω'') ⊆ (Set.univ : Set EE) :=
    fun y _ => Set.mem_univ y
  obtain ⟨C_engine, hC_engine_nn, h_engine⟩ :=
    local_smooth_solution (d := d) B hΩ'' hΩ''_compact_closure
      h_room
  set C₀ : ℝ :=
    ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ)) * C_engine + 1
    with hC₀_def
  have hC₀_nn : 0 ≤ C₀ := by
    rw [hC₀_def]
    have : 0 ≤ ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ))
        * C_engine :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        hC_engine_nn
    linarith
  have h_one_le_C₀ : (1 : ℝ) ≤ C₀ := by
    rw [hC₀_def]
    have : 0 ≤ ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ))
        * C_engine :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        hC_engine_nn
    linarith
  have hC_engine_le_C₀ : C_engine ≤ C₀ := by
    rw [hC₀_def]
    have h_card_pos : (1 : ℝ) ≤ (Fintype.card (Fin d) : ℝ) := by
      have := Fintype.card_pos (α := Fin d)
      exact_mod_cast this
    have h_le : C_engine ≤
        ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ)) * C_engine := by
      have h_one_le : (1 : ℝ) ≤
          (Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) : ℝ) := by
        nlinarith [h_card_pos]
      nlinarith [h_one_le, hC_engine_nn]
    linarith
  set Nterms : ℕ := ∑ j ∈ Finset.range 3, (d ^ j : ℕ) with hN_def
  have hNterms_real_nn : (0 : ℝ) ≤ (Nterms : ℝ) := Nat.cast_nonneg _
  refine ⟨(Nterms : ℝ) * Real.sqrt C₀, by positivity, ?_⟩
  intro u f h_weak hu_compact hf_cd hf_compact
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := h_weak.1
  have hu_partial_smooth : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
    intro j
    have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
      hu_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h_fderiv_smooth
  have hu_partial_compact : ∀ j : Fin d, HasCompactSupport
      (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single j 1)) := by
    intro j
    exact hu_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  set D : ℝ :=
    (∫ x, ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
      ∂(volume : Measure EE)) +
    (∫ x, (u x) ^ 2 ∂(volume : Measure EE)) +
    (∫ x, (f x) ^ 2 ∂(volume : Measure EE)) with hD_def
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ ∫ x, ∑ j : Fin d,
        ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have h2 : 0 ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => sq_nonneg _)
    have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
      integral_nonneg (fun x => sq_nonneg _)
    rw [hD_def]; positivity
  have hΩ''_meas : MeasurableSet Ω'' := hΩ''.measurableSet
  have h_memWkp : MemWkp (d := d) 2 2 u Ω'' :=
    memWkp_of_smooth_compactSupport_anyOpen (d := d) hΩ'' hu_cd hu_compact
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2
  refine ⟨h_memWkp, ?_⟩
  have hf_l2_local : ∀ {Ω' : Set EE}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω') := by
    intro Ω' _
    exact (hf_cd.continuous.memLp_of_hasCompactSupport
      (μ := (volume : Measure EE)) (p := 2) hf_compact).restrict _
  have h_engine_inst := h_engine h_weak hf_l2_local
  have h_engine_bound : ∀ i k : Fin d,
      ∫ x in Ω'',
          ((fderiv ℝ (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
            (EuclideanSpace.single k 1)) ^ 2 ∂(volume : Measure EE) ≤
        C_engine * D := by
    intro i k
    obtain ⟨g_ik, hg_memLp, hg_weak, Ω', _hΩ'_open, _hΩ''_in_Ω', _hΩ'_in,
      _hΩ'_compact, hC_bound⟩ := h_engine_inst i k
    have h_classical_weak :
        DeGiorgi.HasWeakPartialDeriv (d := d) k
          (fun y : EE => (fderiv ℝ
            (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
            (EuclideanSpace.single k 1))
          (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω'' :=
      DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ''
        ((hu_partial_smooth i).of_le (by norm_cast))
    have hg_local : LocallyIntegrable g_ik (volume.restrict Ω'') :=
      hg_memLp.locallyIntegrable (by norm_num)
    have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) := by
      have h_fderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fderiv ℝ (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1))) :=
        (hu_partial_smooth i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single k (1 : ℝ))).contDiff.comp h_fderiv_smooth
    have h_classical_local : LocallyIntegrable
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) (volume.restrict Ω'') :=
      h_classical_smooth.continuous.locallyIntegrable.mono_measure
        Measure.restrict_le_self
    have h_ae : g_ik =ᵐ[volume.restrict Ω'']
        (fun y : EE => (fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) y)
          (EuclideanSpace.single k 1)) :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ'' hg_weak h_classical_weak
        hg_local h_classical_local
    have h_sq_ae : (fun x => g_ik x ^ 2) =ᵐ[volume.restrict Ω'']
        (fun x => ((fderiv ℝ
          (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
          (EuclideanSpace.single k 1)) ^ 2) := by
      filter_upwards [h_ae] with x hx
      rw [hx]
    have h_int_eq :
        ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EE) =
          ∫ x in Ω'',
            ((fderiv ℝ
              (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single i 1)) x)
              (EuclideanSpace.single k 1)) ^ 2 ∂(volume : Measure EE) :=
      integral_congr_ae h_sq_ae
    have h_data_le :
        (∫ x in Ω',
            ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
          ∂(volume : Measure EE)) +
          (∫ x in Ω', (u x) ^ 2 ∂(volume : Measure EE)) +
          (∫ x in Ω', (f x) ^ 2 ∂(volume : Measure EE)) ≤ D := by
      have h_grad_int : Integrable
          (fun x => ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (volume : Measure EE) := by
        refine integrable_finsetSum Finset.univ (fun j _ => ?_)
        have h_cont : Continuous
            (fun x => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2) :=
          ((hu_partial_smooth j).continuous).pow 2
        have h_compact : HasCompactSupport
            (fun x => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2) :=
          hasCompactSupport_sq (d := d) (hu_partial_compact j)
        exact h_cont.integrable_of_hasCompactSupport h_compact
      have h_u_int : Integrable (fun x => (u x) ^ 2) (volume : Measure EE) :=
        (hu_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hu_compact)
      have h_f_int : Integrable (fun x => (f x) ^ 2) (volume : Measure EE) :=
        (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hf_compact)
      have h_grad_le :
          ∫ x in Ω', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
        setIntegral_le_integral h_grad_int
          (Filter.Eventually.of_forall
            (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have h_u_le :
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_u_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      have h_f_le :
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_f_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      rw [hD_def]
      exact add_le_add (add_le_add h_grad_le h_u_le) h_f_le
    have hC_bound' :
        ∫ x in Ω'', g_ik x ^ 2 ∂(volume : Measure EE) ≤ C_engine * D := by
      refine hC_bound.trans ?_
      exact mul_le_mul_of_nonneg_left h_data_le hC_engine_nn
    rw [← h_int_eq]
    exact hC_bound'
  have h_iter_classical_bound : ∀ (j : ℕ), j ≤ 2 → ∀ β : Fin j → Fin d,
      ∫ x in Ω'', (iterClassicalPartial (d := d) j β u x) ^ 2
        ∂(volume : Measure EE) ≤ C₀ * D := by
    intro j hj β
    have h_iter_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (iterClassicalPartial (d := d) j β u) :=
      contDiff_iterClassicalPartial (d := d) j β hu_cd
    have h_iter_compact : HasCompactSupport (iterClassicalPartial (d := d) j β u) :=
      hasCompactSupport_iterClassicalPartial (d := d) j β hu_compact
    interval_cases j
    · have h_eq : iterClassicalPartial (d := d) 0 β u = u := by
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_u_int : Integrable (fun x => (u x) ^ 2) (volume : Measure EE) :=
        (hu_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) hu_compact)
      have h_le : ∫ x in Ω'', (u x) ^ 2 ∂(volume : Measure EE) ≤
          ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
        setIntegral_le_integral h_u_int
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      have h_le_D : ∫ x, (u x) ^ 2 ∂(volume : Measure EE) ≤ D := by
        have h1 : 0 ≤ ∫ x, ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
          integral_nonneg (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        rw [hD_def]; linarith
      calc ∫ x in Ω'', (u x) ^ 2 ∂(volume : Measure EE)
          ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) := h_le
        _ ≤ D := h_le_D
        _ = 1 * D := (one_mul D).symm
        _ ≤ C₀ * D := mul_le_mul_of_nonneg_right h_one_le_C₀ hD_nn
    · have h_eq : iterClassicalPartial (d := d) 1 β u =
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) := by
        rw [iterClassicalPartial_succ]
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_ptwise : ∀ x : EE,
          ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2 ≤
          ∑ j : Fin d, ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2 :=
        fun x => Finset.single_le_sum
          (f := fun j => ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (β 0))
      have h_grad_int : Integrable
          (fun x => ∑ j : Fin d,
            ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2)
          (volume : Measure EE) := by
        refine integrable_finsetSum Finset.univ (fun j _ => ?_)
        exact (((hu_partial_smooth j).continuous).pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) (hu_partial_compact j))
      have h_partial_sq_int : Integrable
          (fun x => ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2)
          (volume : Measure EE) :=
        (((hu_partial_smooth (β 0)).continuous).pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (d := d) (hu_partial_compact (β 0)))
      have h_step1 :
          ∫ x in Ω'', ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := by
        refine setIntegral_mono_on h_partial_sq_int.restrict h_grad_int.restrict
          hΩ''_meas ?_
        intro x _
        exact h_ptwise x
      have h_step2 :
          ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) ≤
          ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) :=
        setIntegral_le_integral h_grad_int
          (Filter.Eventually.of_forall
            (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have h_le_D : ∫ x, ∑ j : Fin d,
          ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
          ∂(volume : Measure EE) ≤ D := by
        have h2 : 0 ≤ ∫ x, (u x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        have h3 : 0 ≤ ∫ x, (f x) ^ 2 ∂(volume : Measure EE) :=
          integral_nonneg (fun x => sq_nonneg _)
        rw [hD_def]; linarith
      calc ∫ x in Ω'', ((fderiv ℝ u x) (EuclideanSpace.single (β 0) 1)) ^ 2
              ∂(volume : Measure EE)
          ≤ ∫ x in Ω'', ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := h_step1
        _ ≤ ∫ x, ∑ j : Fin d,
              ((fderiv ℝ u x) (EuclideanSpace.single j 1)) ^ 2
            ∂(volume : Measure EE) := h_step2
        _ ≤ D := h_le_D
        _ = 1 * D := (one_mul D).symm
        _ ≤ C₀ * D := mul_le_mul_of_nonneg_right h_one_le_C₀ hD_nn
    · have h_eq : iterClassicalPartial (d := d) 2 β u =
          (fun x => (fderiv ℝ
            (fun z : EE => (fderiv ℝ u z) (EuclideanSpace.single (β 0) 1)) x)
            (EuclideanSpace.single (β 1) 1)) := by
        rw [iterClassicalPartial_succ, iterClassicalPartial_succ]
        simp [iterClassicalPartial_zero]
      rw [h_eq]
      have h_engine_term := h_engine_bound (β 0) (β 1)
      have h_pair_le :
          C_engine * D ≤ C₀ * D :=
        mul_le_mul_of_nonneg_right hC_engine_le_C₀ hD_nn
      exact h_engine_term.trans h_pair_le
  have hΩ''_open := hΩ''
  have h_iterWeak_ae : ∀ (j : ℕ) (β : Fin j → Fin d),
      iterWeakPartial (d := d) 2 j β u Ω''
        =ᵐ[volume.restrict Ω''] iterClassicalPartial (d := d) j β u :=
    fun j β => iterWeakPartial_smooth_ae_eq_iterClassical_anyOpen (d := d)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open j β hu_cd hu_compact
  have h_term_bound : ∀ (j : ℕ), j ∈ Finset.range 3 → ∀ β : Fin j → Fin d,
      eLpNorm (iterWeakPartial (d := d) 2 j β u Ω'') 2 (volume.restrict Ω'') ≤
        ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    intro j hj β
    have hj_le : j ≤ 2 := by rw [Finset.mem_range] at hj; omega
    have h_ae := h_iterWeak_ae j β
    rw [eLpNorm_congr_ae h_ae]
    have h_iter_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (iterClassicalPartial (d := d) j β u) :=
      contDiff_iterClassicalPartial (d := d) j β hu_cd
    have h_iter_compact : HasCompactSupport (iterClassicalPartial (d := d) j β u) :=
      hasCompactSupport_iterClassicalPartial (d := d) j β hu_compact
    have h_iter_l2 : MemLp (iterClassicalPartial (d := d) j β u) 2
        (volume.restrict Ω'') :=
      (h_iter_smooth.continuous.memLp_of_hasCompactSupport
        (μ := (volume : Measure EE)) (p := 2) h_iter_compact).restrict _
    have h_sq_eq := eLpNorm_two_sq_eq_ofReal_integral_sq (d := d)
      (Ω := Ω'') (h := iterClassicalPartial (d := d) j β u) h_iter_l2
    have h_int_le := h_iter_classical_bound j hj_le β
    have h_sq_le : (eLpNorm (iterClassicalPartial (d := d) j β u) 2
        (volume.restrict Ω'')) ^ 2 ≤ ENNReal.ofReal (C₀ * D) := by
      rw [h_sq_eq]
      exact ENNReal.ofReal_le_ofReal h_int_le
    have h_le_rpow := le_rpow_half_of_sq_le h_sq_le
    rwa [rpow_half_ofReal_eq_ofReal_sqrt (by positivity)] at h_le_rpow
  have h_wkp_le :
      iteratedWeakSobolevNorm (d := d) 2 2 u Ω'' ≤
        ∑ j ∈ Finset.range 3, ∑ _β : Fin j → Fin d,
          ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    rw [wkpNorm_eq_sum]
    refine Finset.sum_le_sum ?_
    intro j hj
    refine Finset.sum_le_sum ?_
    intro β _
    exact h_term_bound j hj β
  have h_const_sum :
      ∑ j ∈ Finset.range 3, ∑ _β : Fin j → Fin d,
        ENNReal.ofReal (Real.sqrt (C₀ * D)) =
      (Nterms : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (C₀ * D)) := by
    rw [hN_def, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  refine h_wkp_le.trans ?_
  rw [h_const_sum, ← ENNReal.ofReal_natCast Nterms,
    ← ENNReal.ofReal_mul hNterms_real_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_mul hC₀_nn]
  exact le_of_eq (by ring)

end GenericAdapter

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapStep.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapMixed.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergIteration
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section GenericArithmetic

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem exists_uniform_iteratedFDeriv_bound_of_smooth_on_compact
    {η : EE → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {S : Set EE} (hS : IsCompact S) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ j ≤ m, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  classical
  have h_per_j : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x ∈ S, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj := by
    intro j
    have h_cont : Continuous (fun x : EE => iteratedFDeriv ℝ j η x) := by
      have h := hη.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
      simpa using h.continuous
    obtain ⟨Cj, hCj⟩ := hS.exists_bound_of_continuousOn h_cont.continuousOn
    refine ⟨max 0 Cj, le_max_left _ _, ?_⟩
    intro x hx
    exact (hCj x hx).trans (le_max_right _ _)
  let Cj : ℕ → ℝ := fun j => Classical.choose (h_per_j j)
  have hCj_nn : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (h_per_j j)).1
  have hCj_bound : ∀ j, ∀ x ∈ S, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (h_per_j j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have hC_ge : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  have hC_nn : 0 ≤ C :=
    le_trans (hCj_nn 0) (hC_ge 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  refine ⟨C, hC_nn, ?_⟩
  intro x hx j hj
  have hj_mem : j ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact le_trans (hCj_bound j x hx) (hC_ge j hj_mem)

omit [NeZero d] in
private theorem exists_uniform_iteratedFDeriv_bound_on_precompact_open
    {η : EE → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {Ω : Set EE} (hΩ_compact_closure : IsCompact (closure Ω)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_on_compact (d := d) hη
      hΩ_compact_closure m
  refine ⟨C, hC_nn, ?_⟩
  intro j hj x hx
  exact hC_bound x (subset_closure hx) j hj

omit [NeZero d] in
theorem memWkp_finset_sum
    {k : ℕ} {Ω : Set EE} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → EE → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k 2 (F a) Ω) :
    MemWkp (d := d) k 2 (fun x => ∑ a ∈ S, F a x) Ω := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ
  | insert a S ha ih =>
      have hF_a : MemWkp (d := d) k 2 (F a) Ω :=
        hF a (Finset.mem_insert_self a S)
      have hF_S : ∀ b ∈ S, MemWkp (d := d) k 2 (F b) Ω :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have h_sum : MemWkp (d := d) k 2 (fun x => ∑ b ∈ S, F b x) Ω := ih hF_S
      have h_add :=
        MemWkp.add (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hF_a h_sum
      have h_eq :
          (fun x => F a x + ∑ b ∈ S, F b x) =
            (fun x => ∑ b ∈ insert a S, F b x) := by
        funext x
        rw [Finset.sum_insert ha]
      rwa [h_eq] at h_add

omit [NeZero d] in
theorem wkpNorm_finset_sum_le
    {k : ℕ} {Ω : Set EE} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → EE → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k 2 (F a) Ω)
    (κ : ι → ℝ) (hκ_nn : ∀ a ∈ S, 0 ≤ κ a) (D : ℝ≥0∞)
    (hbound : ∀ a ∈ S,
      iteratedWeakSobolevNorm (d := d) k 2 (F a) Ω ≤ ENNReal.ofReal (κ a) * D) :
    iteratedWeakSobolevNorm (d := d) k 2 (fun x => ∑ a ∈ S, F a x) Ω ≤
      ENNReal.ofReal (∑ a ∈ S, κ a) * D := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      rw [wkpNorm_zero_fun_zero (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ,
        ENNReal.ofReal_zero, zero_mul]
  | insert a S ha ih =>
      have hF_a : MemWkp (d := d) k 2 (F a) Ω :=
        hF a (Finset.mem_insert_self a S)
      have hF_S : ∀ b ∈ S, MemWkp (d := d) k 2 (F b) Ω :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have hκ_S : ∀ b ∈ S, 0 ≤ κ b :=
        fun b hb => hκ_nn b (Finset.mem_insert_of_mem hb)
      have hbound_S : ∀ b ∈ S,
          iteratedWeakSobolevNorm (d := d) k 2 (F b) Ω ≤ ENNReal.ofReal (κ b) * D :=
        fun b hb => hbound b (Finset.mem_insert_of_mem hb)
      have h_sum_mem : MemWkp (d := d) k 2 (fun x => ∑ b ∈ S, F b x) Ω :=
        memWkp_finset_sum (d := d) hΩ S F hF_S
      have h_ih := ih hF_S hκ_S hbound_S
      have h_eq :
          (fun x => ∑ b ∈ insert a S, F b x) =
            (fun x => F a x + ∑ b ∈ S, F b x) := by
        funext x
        rw [Finset.sum_insert ha]
      rw [h_eq]
      have h_tri :=
        wkpNorm_add_le (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hF_a h_sum_mem
      refine h_tri.trans ?_
      have h_terms :
          iteratedWeakSobolevNorm (d := d) k 2 (F a) Ω +
              iteratedWeakSobolevNorm (d := d) k 2 (fun x => ∑ b ∈ S, F b x) Ω ≤
            ENNReal.ofReal (κ a) * D + ENNReal.ofReal (∑ b ∈ S, κ b) * D :=
        add_le_add (hbound a (Finset.mem_insert_self a S)) h_ih
      refine h_terms.trans ?_
      rw [Finset.sum_insert ha,
        ENNReal.ofReal_add (hκ_nn a (Finset.mem_insert_self a S))
          (Finset.sum_nonneg hκ_S),
        add_mul]

omit [NeZero d] in
theorem classicalPartial_memWkp_of_memWkp_succ
    {k : ℕ} {Ω : Set EE} (hΩ : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ : MemWkp (d := d) (k + 1) 2 ψ Ω) (l : Fin d) :
    MemWkp (d := d) k 2
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) Ω := by
  classical
  have hψ_W1 : DeGiorgi.MemW1p (d := d) 2 ψ Ω := hψ.memW1p
  have h_ae := chosenWeakPartial_smooth_ae_eq (d := d)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hψ_smooth hψ_W1 l
  have h_chosen_mem : MemWkp (d := d) k 2 (chosenWeakPartialOrZero 2 l ψ Ω) Ω :=
    hψ.chosenWeakPartial_mem l
  exact (MemWkp_congr_ae (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ h_ae).mp
    h_chosen_mem

omit [NeZero d] in
theorem wkpNorm_classicalPartial_le
    {k : ℕ} {Ω : Set EE} (hΩ : IsOpen Ω)
    {ψ : EE → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ : MemWkp (d := d) (k + 1) 2 ψ Ω) (l : Fin d) :
    iteratedWeakSobolevNorm (d := d) k 2
        (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single l 1)) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) 2 ψ Ω := by
  classical
  have hψ_W1 : DeGiorgi.MemW1p (d := d) 2 ψ Ω := hψ.memW1p
  have h_ae := chosenWeakPartial_smooth_ae_eq (d := d)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hψ_smooth hψ_W1 l
  rw [← wkpNorm_congr_ae (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ h_ae]
  exact wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) k ψ l

private theorem exists_wkpNorm_smul_smooth_le_on_precompact
    (k : ℕ) {Ω : Set EE} (hΩ_open : IsOpen Ω)
    (hΩ_compact_closure : IsCompact (closure Ω))
    {η : EE → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : EE → ℝ}, MemWkp (d := d) k 2 u Ω →
      MemWkp (d := d) k 2 (fun x => η x * u x) Ω ∧
        iteratedWeakSobolevNorm (d := d) k 2 (fun x => η x * u x) Ω ≤
          ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) k 2 u Ω := by
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_on_precompact_open (d := d) hη_smooth
      hΩ_compact_closure k
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    wkpNorm_smul_smooth_bounded_le (d := d) k
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
      hΩ_open hη_smooth hC_nn hC_bound
  refine ⟨K, hK_pos.le, fun {u} hu => ⟨?_, hK_bound hu⟩⟩
  exact MemWkp.smul_smooth_bounded (d := d) k (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ_open hη_smooth hC_bound hu

end GenericArithmetic

section ArithmeticHeadline

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)


theorem perturbedSource_memWkp_of_source_memWkp
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE)) (m : ℕ)
    {Ω : Set EE} (hΩ_open : IsOpen Ω) (hΩ_compact_closure : IsCompact (closure Ω))
    (l : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u f : EE → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      ContDiff ℝ (⊤ : ℕ∞) f →
      MemWkp (d := d) (m + 2) 2 u Ω → MemWkp (d := d) (m + 1) 2 f Ω →
      MemWkp (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ∧
        iteratedWeakSobolevNorm (d := d) m 2 (perturbedSource (d := d) B u f l) Ω ≤
          ENNReal.ofReal K *
            (iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω +
              iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) := by
  classical
  set dlc : EE → ℝ :=
    fun x => (fderiv ℝ B.c x) (EuclideanSpace.single l 1) with hdlc_def
  have hdlc_smooth : ContDiff ℝ (⊤ : ℕ∞) dlc :=
    contDiff_partial_eta (d := d) B.smooth_c l
  obtain ⟨K_c, hK_c_nn, hK_c_bound⟩ :=
    exists_wkpNorm_smul_smooth_le_on_precompact (d := d) m hΩ_open
      hΩ_compact_closure hdlc_smooth
  have h_dla_smooth : ∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1)) :=
    fun i j => contDiff_partial_eta (d := d) (B.contDiff_a i j) l
  have h_pair_data : ∀ i j : Fin d, ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ {w : EE → ℝ}, MemWkp (d := d) (m + 1) 2 w Ω →
        MemWkp (d := d) (m + 1) 2
            (fun y : EE => (fderiv ℝ (fun z : EE => B.a z i j) y)
              (EuclideanSpace.single l 1) * w y) Ω ∧
          iteratedWeakSobolevNorm (d := d) (m + 1) 2
              (fun y : EE => (fderiv ℝ (fun z : EE => B.a z i j) y)
                (EuclideanSpace.single l 1) * w y) Ω ≤
            ENNReal.ofReal K' * iteratedWeakSobolevNorm (d := d) (m + 1) 2 w Ω := fun i j =>
    exists_wkpNorm_smul_smooth_le_on_precompact (d := d) (m + 1) hΩ_open
      hΩ_compact_closure (h_dla_smooth i j)
  choose K_pair hK_pair_nn hK_pair_bound using h_pair_data
  set K_div : ℝ := ∑ i : Fin d, ∑ j : Fin d, K_pair i j with hKdiv_def
  have hK_div_nn : 0 ≤ K_div :=
    Finset.sum_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hK_pair_nn i j))
  refine ⟨K_c + K_div + 1, by positivity, ?_⟩
  intro u f hu_smooth _hu_compact hf_smooth hu_memWkp hf_memWkp
  set D : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := d) (m + 1) 2 f Ω + iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω
      with hD_def
  set termA : EE → ℝ :=
    fun x => (fderiv ℝ f x) (EuclideanSpace.single l 1) with hA_def
  have hA_mem : MemWkp (d := d) m 2 termA Ω :=
    classicalPartial_memWkp_of_memWkp_succ (d := d) hΩ_open hf_smooth
      hf_memWkp l
  have hA_norm : iteratedWeakSobolevNorm (d := d) m 2 termA Ω ≤ D := by
    have h := wkpNorm_classicalPartial_le (d := d) hΩ_open hf_smooth hf_memWkp l
    exact h.trans le_self_add
  set termB : EE → ℝ := fun x => dlc x * u x with hB_def
  have hu_m : MemWkp (d := d) m 2 u Ω :=
    MemWkp.le_of_le (by omega) hu_memWkp
  have hB_mem : MemWkp (d := d) m 2 termB Ω := (hK_c_bound hu_m).1
  have hB_norm :
      iteratedWeakSobolevNorm (d := d) m 2 termB Ω ≤ ENNReal.ofReal K_c * D := by
    refine (hK_c_bound hu_m).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_mono : iteratedWeakSobolevNorm (d := d) m 2 u Ω ≤ iteratedWeakSobolevNorm (d := d)
      (m + 2) 2 u Ω :=
      wkpNorm_mono_order (d := d) (by omega) u Ω
    exact h_mono.trans le_add_self
  have h_diu_mem : ∀ i : Fin d, MemWkp (d := d) (m + 1) 2
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) Ω := fun i =>
    classicalPartial_memWkp_of_memWkp_succ (d := d) hΩ_open hu_smooth
      hu_memWkp i
  have h_diu_norm : ∀ i : Fin d,
      iteratedWeakSobolevNorm (d := d) (m + 1) 2
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) Ω ≤
        iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω := fun i =>
    wkpNorm_classicalPartial_le (d := d) hΩ_open hu_smooth hu_memWkp i
  have h_pair_mem : ∀ i j : Fin d, MemWkp (d := d) (m + 1) 2
      (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω :=
    fun i j => (hK_pair_bound i j (h_diu_mem i)).1
  have h_pair_norm : ∀ i j : Fin d,
      iteratedWeakSobolevNorm (d := d) (m + 1) 2
          (fun y : EE =>
            (fderiv ℝ (fun z : EE => B.a z i j) y)
                (EuclideanSpace.single l 1) *
              (fderiv ℝ u y) (EuclideanSpace.single i 1)) Ω ≤
        ENNReal.ofReal (K_pair i j) * iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω := by
    intro i j
    refine (hK_pair_bound i j (h_diu_mem i)).2.trans ?_
    exact mul_le_mul_of_nonneg_left (h_diu_norm i) (by positivity)
  set termC_summand : Fin d → Fin d → EE → ℝ :=
    fun i j x =>
      (fderiv ℝ (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
          (fderiv ℝ u y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single j 1) with hCsum_def
  have hCsum_mem : ∀ i j : Fin d, MemWkp (d := d) m 2 (termC_summand i j) Ω := by
    intro i j
    have h_prod_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EE =>
          (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
      (h_dla_smooth i j).mul (contDiff_partial_eta (d := d) hu_smooth i)
    exact classicalPartial_memWkp_of_memWkp_succ (d := d) hΩ_open
      h_prod_smooth (h_pair_mem i j) j
  have hCsum_norm : ∀ i j : Fin d,
      iteratedWeakSobolevNorm (d := d) m 2 (termC_summand i j) Ω ≤
        ENNReal.ofReal (K_pair i j) * iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω := by
    intro i j
    have h_prod_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EE =>
          (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1) *
            (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
      (h_dla_smooth i j).mul (contDiff_partial_eta (d := d) hu_smooth i)
    have h_partial_le := wkpNorm_classicalPartial_le (d := d) hΩ_open
      h_prod_smooth (h_pair_mem i j) j
    exact h_partial_le.trans (h_pair_norm i j)
  set termC_row : Fin d → EE → ℝ :=
    fun i x => ∑ j : Fin d, termC_summand i j x with hCrow_def
  have hCrow_mem : ∀ i : Fin d, MemWkp (d := d) m 2 (termC_row i) Ω := fun i =>
    memWkp_finset_sum (d := d) hΩ_open Finset.univ (termC_summand i)
      (fun j _ => hCsum_mem i j)
  have hCrow_norm : ∀ i : Fin d,
      iteratedWeakSobolevNorm (d := d) m 2 (termC_row i) Ω ≤
        ENNReal.ofReal (∑ j : Fin d, K_pair i j) *
          iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω := fun i =>
    wkpNorm_finset_sum_le (d := d) hΩ_open Finset.univ (termC_summand i)
      (fun j _ => hCsum_mem i j) (fun j => K_pair i j)
      (fun j _ => hK_pair_nn i j) (iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω)
      (fun j _ => hCsum_norm i j)
  set termC : EE → ℝ := fun x => ∑ i : Fin d, termC_row i x with hC_def
  have hC_mem : MemWkp (d := d) m 2 termC Ω :=
    memWkp_finset_sum (d := d) hΩ_open Finset.univ termC_row
      (fun i _ => hCrow_mem i)
  have hC_norm :
      iteratedWeakSobolevNorm (d := d) m 2 termC Ω ≤
        ENNReal.ofReal K_div * iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω := by
    have h := wkpNorm_finset_sum_le (d := d) hΩ_open Finset.univ termC_row
      (fun i _ => hCrow_mem i) (fun i => ∑ j : Fin d, K_pair i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => hK_pair_nn i j))
      (iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω) (fun i _ => hCrow_norm i)
    rwa [hKdiv_def]
  have h_pert_eq :
      perturbedSource (d := d) B u f l =
        (fun x => (termA x - termB x) + termC x) := by
    funext x
    unfold perturbedSource
    rfl
  have h_AB_mem : MemWkp (d := d) m 2 (fun x => termA x - termB x) Ω :=
    MemWkp.sub (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hA_mem hB_mem
  have h_pert_mem : MemWkp (d := d) m 2 (perturbedSource (d := d) B u f l) Ω := by
    rw [h_pert_eq]
    exact MemWkp.add (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_AB_mem
      hC_mem
  refine ⟨h_pert_mem, ?_⟩
  rw [h_pert_eq]
  have h_tri₁ :=
    wkpNorm_add_le (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_AB_mem
      hC_mem
  have h_AB_eq : (fun x => termA x - termB x) =
      (fun x => termA x + (fun y => - termB y) x) := by
    funext x; ring
  have hnegB_mem : MemWkp (d := d) m 2 (fun y => - termB y) Ω :=
    MemWkp.neg (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hB_mem
  have h_negB_norm :
      iteratedWeakSobolevNorm (d := d) m 2 (fun y => - termB y) Ω =
        iteratedWeakSobolevNorm (d := d) m 2 termB Ω := by
    have h_neg_eq : (fun y => - termB y) = (fun y => (-1 : ℝ) * termB y) := by
      funext y; ring
    rw [h_neg_eq,
      wkpNorm_const_smul (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open
        hB_mem (-1)]
    simp
  have h_tri₂ :
      iteratedWeakSobolevNorm (d := d) m 2 (fun x => termA x - termB x) Ω ≤
        iteratedWeakSobolevNorm (d := d) m 2 termA Ω + iteratedWeakSobolevNorm (d := d) m 2 termB
          Ω := by
    have h := wkpNorm_add_le (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open
      hA_mem hnegB_mem
    rw [← h_AB_eq, h_negB_norm] at h
    exact h
  have h_combine :
      iteratedWeakSobolevNorm (d := d) m 2 (fun x => (termA x - termB x) + termC x) Ω ≤
        (iteratedWeakSobolevNorm (d := d) m 2 termA Ω + iteratedWeakSobolevNorm (d := d) m 2 termB
          Ω) +
          iteratedWeakSobolevNorm (d := d) m 2 termC Ω :=
    h_tri₁.trans (add_le_add h_tri₂ le_rfl)
  refine h_combine.trans ?_
  have hA_final : iteratedWeakSobolevNorm (d := d) m 2 termA Ω ≤ ENNReal.ofReal 1 * D := by
    rw [ENNReal.ofReal_one, one_mul]; exact hA_norm
  have hC_final : iteratedWeakSobolevNorm (d := d) m 2 termC Ω ≤ ENNReal.ofReal K_div * D := by
    refine hC_norm.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hD_def]; exact le_add_self
  have h_sum_le :
      (iteratedWeakSobolevNorm (d := d) m 2 termA Ω + iteratedWeakSobolevNorm (d := d) m 2 termB Ω)
        +
          iteratedWeakSobolevNorm (d := d) m 2 termC Ω ≤
        (ENNReal.ofReal 1 * D + ENNReal.ofReal K_c * D) +
          ENNReal.ofReal K_div * D :=
    add_le_add (add_le_add hA_final hB_norm) hC_final
  refine h_sum_le.trans ?_
  rw [← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hK_c_nn,
    ← ENNReal.ofReal_add (by positivity) hK_div_nn]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (zero_le)
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  ring

end ArithmeticHeadline

section IteratedSource

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

noncomputable def iteratedPerturbedSource
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE)) :
    ∀ (m : ℕ), (EE → ℝ) → (EE → ℝ) → (Fin m → Fin d) → EE → ℝ
  | 0,     _, f, _   => f
  | m + 1, u, f, idx =>
      iteratedPerturbedSource B m
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single (idx 0) 1))
        (perturbedSource (d := d) B u f (idx 0))
        (fun i : Fin m => idx i.succ)

@[simp] theorem iteratedPerturbedSource_zero
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    (u f : EE → ℝ) (idx : Fin 0 → Fin d) :
    iteratedPerturbedSource (d := d) B 0 u f idx = f := rfl

theorem iteratedPerturbedSource_succ
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    (m : ℕ) (u f : EE → ℝ) (idx : Fin (m + 1) → Fin d) :
    iteratedPerturbedSource (d := d) B (m + 1) u f idx =
      iteratedPerturbedSource (d := d) B m
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single (idx 0) 1))
        (perturbedSource (d := d) B u f (idx 0))
        (fun i : Fin m => idx i.succ) := rfl

theorem contDiff_perturbedSource
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    {u f : EE → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (perturbedSource (d := d) B u f l) := by
  unfold perturbedSource
  have h_dlf : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EE => (fderiv ℝ f x) (EuclideanSpace.single l 1)) :=
    contDiff_partial_eta (d := d) hf l
  have h_dlc : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EE => (fderiv ℝ B.c x) (EuclideanSpace.single l 1)) :=
    contDiff_partial_eta (d := d) B.smooth_c l
  have h_dlc_u : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EE => (fderiv ℝ B.c x) (EuclideanSpace.single l 1) * u x) :=
    h_dlc.mul hu
  refine (h_dlf.sub h_dlc_u).add ?_
  refine ContDiff.sum ?_
  intro i _
  refine ContDiff.sum ?_
  intro j _
  have h_deTurckLieConnectionDifferenceDerivative : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EE =>
        (fderiv ℝ (fun z : EE => B.a z i j) y) (EuclideanSpace.single l 1)) :=
    contDiff_partial_eta (d := d) (B.contDiff_a i j) l
  have h_diu : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single i 1)) :=
    contDiff_partial_eta (d := d) hu i
  exact contDiff_partial_eta (d := d) (h_deTurckLieConnectionDifferenceDerivative.mul h_diu) j

theorem iterated_partial_isSmoothWeakSolution
    (B : SmoothEllipticBilinearForm d (Set.univ : Set EE))
    (m : ℕ) :
    ∀ {u f : EE → ℝ}, B.IsSmoothWeakSolution u f → ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ (idx : Fin m → Fin d),
        B.IsSmoothWeakSolution
          (iterClassicalPartial (d := d) m idx u)
          (iteratedPerturbedSource (d := d) B m u f idx) := by
  induction m with
  | zero =>
      intro u f h_weak _hf idx
      simpa [iterClassicalPartial_zero, iteratedPerturbedSource_zero] using h_weak
  | succ m ih =>
      intro u f h_weak hf idx
      have h_step :
          B.IsSmoothWeakSolution
            (fun y : EE => (fderiv ℝ u y) (EuclideanSpace.single (idx 0) 1))
            (perturbedSource (d := d) B u f (idx 0)) :=
        partial_smooth_weak_solution (d := d) (Ω := (Set.univ : Set EE))
          isOpen_univ B h_weak hf (idx 0)
      have h_step_source_smooth :
          ContDiff ℝ (⊤ : ℕ∞) (perturbedSource (d := d) B u f (idx 0)) :=
        contDiff_perturbedSource (d := d) B h_weak.1 hf (idx 0)
      have h_rec := ih h_step h_step_source_smooth (fun i : Fin m => idx i.succ)
      rw [iterClassicalPartial_succ, iteratedPerturbedSource_succ]
      exact h_rec

end IteratedSource

section TensorMixed

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem tensorComponent_iterated_partial_isSmoothWeakSolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (iterClassicalPartial (d := Module.finrank ℝ E) m idx
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀))
      (iteratedPerturbedSource (d := Module.finrank ℝ E)
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target) m
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
        idx) := by
  classical
  have h_base :
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponent_isSmoothWeakSolution (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hF_support hT_K hweak
  have h_base_source_smooth :
      ContDiff ℝ (⊤ : ℕ∞)
        (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    tensorComponentWeakRHS_contDiff (I := I) (M := M)
      g r s T F α P₀ hT_support hF_support
  exact iterated_partial_isSmoothWeakSolution (d := Module.finrank ℝ E)
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target) m h_base
    h_base_source_smooth idx

end TensorMixed

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapMixed.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapSource.lean ======
section



noncomputable section


open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section UniformMultiplier

variable {d : ℕ} [NeZero d]

local notation "EE" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma wkpNorm_chosenWeakPartial_le_succ
    (k : ℕ) {Ω : Set EE} (u : EE → ℝ) (i : Fin d) :
    iteratedWeakSobolevNorm (d := d) k 2 (chosenWeakPartialOrZero 2 i u Ω) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) 2 u Ω := by
  classical
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k 2 Ω u]
  refine le_trans ?_ le_add_self
  exact Finset.single_le_sum
    (f := fun j : Fin d => iteratedWeakSobolevNorm (d := d) k 2 (chosenWeakPartialOrZero 2 j u Ω) Ω)
    (fun j _ => zero_le) (Finset.mem_univ i)

omit [NeZero d] in
theorem wkpNorm_smul_globalSmooth_uniform
    (k : ℕ) {η : EE → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j ≤ k, ∀ x : EE, ‖iteratedFDeriv ℝ j η x‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Set EE}, IsOpen Ω → ∀ {u : EE → ℝ},
      MemWkp (d := d) k 2 u Ω →
      iteratedWeakSobolevNorm (d := d) k 2 (fun x => η x * u x) Ω ≤
        ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) k 2 u Ω := by
  classical
  induction k generalizing η with
  | zero =>
      refine ⟨C + 1, by linarith, ?_⟩
      intro Ω hΩ u hu
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x _
        have h := hbound 0 (le_refl 0) x
        rwa [norm_iteratedFDeriv_zero] at h
      rw [wkpNorm_zero (d := d), wkpNorm_zero (d := d)]
      refine (eLpNorm_eta_mul_le (d := d) hΩ h0 u
        (hη_smooth.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by linarith)) (zero_le)
  | succ k ih =>
      have hbound_k : ∀ j ≤ k, ∀ x : EE, ‖iteratedFDeriv ℝ j η x‖ ≤ C :=
        fun j hj x => hbound j (hj.trans (Nat.le_succ _)) x
      obtain ⟨Kη, hKη_nn, hKη⟩ := ih hη_smooth hbound_k
      have h_partial_smooth : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞)
          (fun x : EE => (fderiv ℝ η x) (EuclideanSpace.single i 1)) := fun i =>
        contDiff_partial_eta (d := d) hη_smooth i
      have h_partial_bound : ∀ i : Fin d, ∀ j ≤ k, ∀ x : EE,
          ‖iteratedFDeriv ℝ j
            (fun x : EE => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖ ≤ C := by
        intro i j hj x
        exact (norm_iteratedFDeriv_partial_le (d := d) hη_smooth i j x).trans
          (hbound (j + 1) (Nat.succ_le_succ hj) x)
      have h_partial_ih : ∀ i : Fin d, ∃ K' : ℝ, 0 ≤ K' ∧
          ∀ {Ω : Set EE}, IsOpen Ω → ∀ {u : EE → ℝ}, MemWkp (d := d) k 2 u Ω →
            iteratedWeakSobolevNorm (d := d) k 2
              (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
              ENNReal.ofReal K' * iteratedWeakSobolevNorm (d := d) k 2 u Ω := fun i =>
        ih (h_partial_smooth i) (h_partial_bound i)
      choose Ki hKi_nn hKi using h_partial_ih
      have hsummand_nn : ∀ i : Fin d, 0 ≤ Kη + Ki i :=
        fun i => add_nonneg hKη_nn (hKi_nn i)
      refine ⟨C + ∑ i : Fin d, (Kη + Ki i),
        add_nonneg hC (Finset.sum_nonneg (fun i _ => hsummand_nn i)), ?_⟩
      intro Ω hΩ u hu
      have hη_bound_succ : ∀ j ≤ k + 1, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ j η x‖ ≤ C := fun j hj x _ => hbound j hj x
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k 2 Ω
        (fun x => η x * u x)]
      set D : ℝ≥0∞ := iteratedWeakSobolevNorm (d := d) (k + 1) 2 u Ω with hD_def
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x _
        have h := hbound 0 (Nat.zero_le _) x
        rwa [norm_iteratedFDeriv_zero] at h
      have hLp_le : eLpNorm (fun x => η x * u x) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C * D := by
        refine (eLpNorm_eta_mul_le (d := d) hΩ h0 u
          (hη_smooth.continuous.aestronglyMeasurable.mul
            hu.memLp.aestronglyMeasurable)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (zero_le)
        rw [hD_def, wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k 2 Ω u]
        exact le_self_add
      have hpartial_le : ∀ i : Fin d,
          iteratedWeakSobolevNorm (d := d) k 2
            (chosenWeakPartialOrZero 2 i (fun x => η x * u x) Ω) Ω ≤
            ENNReal.ofReal (Kη + Ki i) * D := by
        intro i
        have hu_W1 : DeGiorgi.MemW1p (d := d) 2 u Ω := hu.memW1p
        have hae := chosenWeakPartialOrZero_smul_smooth_bounded_ae (d := d)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hη_smooth h0
          (fun x hx => by
            have h := hbound 1 (by omega) x
            rwa [norm_iteratedFDeriv_one] at h) hu_W1 i
        rw [wkpNorm_congr_ae (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hae]
        have h_du_mem : MemWkp (d := d) k 2 (chosenWeakPartialOrZero 2 i u Ω) Ω :=
          hu.chosenWeakPartial_mem i
        have hu_k : MemWkp (d := d) k 2 u Ω := hu.le_succ
        have h_eta_du_mem : MemWkp (d := d) k 2
            (fun x => η x * chosenWeakPartialOrZero 2 i u Ω x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hΩ hη_smooth (fun j hj x _ => hbound_k j hj x) h_du_mem
        have h_dei_u_mem : MemWkp (d := d) k 2
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hΩ (h_partial_smooth i) (fun j hj x _ => h_partial_bound i j hj x) hu_k
        refine (wkpNorm_add_le (d := d) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ
          h_eta_du_mem h_dei_u_mem).trans ?_
        have hA : iteratedWeakSobolevNorm (d := d) k 2
            (fun x => η x * chosenWeakPartialOrZero 2 i u Ω x) Ω ≤
            ENNReal.ofReal Kη * D := by
          refine (hKη hΩ h_du_mem).trans ?_
          exact mul_le_mul_of_nonneg_left
            (wkpNorm_chosenWeakPartial_le_succ (d := d) k u i) (zero_le)
        have hB : iteratedWeakSobolevNorm (d := d) k 2
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
            ENNReal.ofReal (Ki i) * D := by
          refine (hKi i hΩ hu_k).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (zero_le)
          rw [hD_def]
          exact wkpNorm_mono_order (d := d) (Nat.le_succ k) u Ω
        refine (add_le_add hA hB).trans ?_
        rw [← add_mul, ← ENNReal.ofReal_add hKη_nn (hKi_nn i)]
      have hsum_le :
          (∑ i : Fin d, iteratedWeakSobolevNorm (d := d) k 2
            (chosenWeakPartialOrZero 2 i (fun x => η x * u x) Ω) Ω) ≤
            ENNReal.ofReal (∑ i : Fin d, (Kη + Ki i)) * D := by
        refine (Finset.sum_le_sum (fun i _ => hpartial_le i)).trans ?_
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => hsummand_nn i)]
      refine (add_le_add hLp_le hsum_le).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add hC
        (Finset.sum_nonneg (fun i _ => hsummand_nn i))]

end UniformMultiplier

section Headline

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

local notation "dimE" => Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [NeZero dimE] in
private lemma contDiff_of_contDiffOn_zero_off_closed
    {P : EuclN → ℝ} {U C : Set EuclN}
    (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hP : ContDiffOn ℝ ∞ P U) (hzero : ∀ y, y ∉ C → P y = 0) :
    ContDiff ℝ ∞ P := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hP.contDiffAt (hU.mem_nhds hy)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds (fun hyC => hy (hCU hyC))] with z hz
      using hzero z hz

private structure ChartCutoff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    where
  toFun : EuclN → ℝ
  smooth : ContDiff ℝ ∞ toFun
  one_on : ∀ y ∈ K, toFun y = 1
  tsupport_subset : tsupport toFun ⊆ chartTargetEuclid (I := I) (M := M) α
  hasCompactSupport : HasCompactSupport toFun

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_chartCutoff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Nonempty (ChartCutoff (I := I) (M := M) α hK hK_target) := by
  classical
  have hcTE_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨L, hL_compact, hKL, hL_target⟩ :=
    exists_compact_between hK hcTE_open hK_target
  obtain ⟨ζ, hζ_one, hζ_zero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, EuclN))
      (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hζ_cd : ContDiff ℝ ∞ (fun y => ζ y) :=
    (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mp ζ.contMDiff
  have hζ_support : tsupport (fun y => ζ y) ⊆ L := by
    refine closure_minimal (fun y hy => ?_) hL_compact.isClosed
    rw [Function.mem_support] at hy
    by_contra hyL
    exact hy (hζ_zero y hyL)
  exact ⟨{ toFun := fun y => ζ y
           smooth := hζ_cd
           one_on := fun y hy =>
             (hζ_one.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
           tsupport_subset := hζ_support.trans hL_target
           hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
             hL_compact ((subset_tsupport _).trans hζ_support) }⟩

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma cutoff_mul_coeff_contDiff (α : M) {K : Set EuclN}
    {hK : IsCompact K} {hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α}
    (ζ : ChartCutoff (I := I) (M := M) α hK hK_target)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) := by
  classical
  refine contDiff_of_contDiffOn_zero_off_closed
    (U := chartTargetEuclid (I := I) (M := M) α) (C := tsupport ζ.toFun)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α) (isClosed_tsupport _)
    ζ.tsupport_subset (ζ.smooth.contDiffOn.mul hc) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_wkpNorm_chartCoeff_mul_le (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : EuclN → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ K → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => c y * v y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c y * v y) Ω'' ≤
          ENNReal.ofReal Kc * iteratedWeakSobolevNorm (d := dimE) m 2 v Ω'' := by
  classical
  obtain ⟨ζ⟩ := exists_chartCutoff (I := I) (M := M) α hK hK_target
  have hζc_smooth : ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) :=
    cutoff_mul_coeff_contDiff (I := I) (M := M) α ζ hc
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := dimE)
      (η := fun y => ζ.toFun y * c y)
      (by simpa using hζc_smooth)
      (ζ.hasCompactSupport.mul_right) m
  have hC_bound' : ∀ j ≤ m, ∀ x : EuclN, ‖iteratedFDeriv ℝ j
      (fun y => ζ.toFun y * c y) x‖ ≤ C := fun j hj x => hC_bound x j hj
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    wkpNorm_smul_globalSmooth_uniform (d := dimE) m
      (η := fun y => ζ.toFun y * c y) (by simpa using hζc_smooth) hC_nn hC_bound'
  refine ⟨K₀, hK₀_nn, ?_⟩
  intro v hv_smooth hv_compact hv_K Ω'' hΩ''_open _hΩ''_target
  have hv_mem : MemWkp (d := dimE) m 2 v Ω'' :=
    memWkp_of_smooth_compactSupport_anyOpen (d := dimE) hΩ''_open
      (by simpa using hv_smooth) hv_compact (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have h_eq : (fun y => c y * v y) = (fun y => (ζ.toFun y * c y) * v y) := by
    funext y
    by_cases hyK : y ∈ K
    · rw [ζ.one_on y hyK, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hyK (hv_K hy)),
        mul_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [h_eq]
    exact MemWkp.smul_smooth_bounded (d := dimE) m
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open (by simpa using hζc_smooth)
      (fun j hj x _ => hC_bound x j hj) hv_mem
  · rw [h_eq]
    exact hK₀ hΩ''_open hv_mem

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_contDiff {v : EuclN → ℝ} (hv : ContDiff ℝ ∞ v)
    (l : Fin dimE) :
    ContDiff ℝ ∞ (euclidPartial (E := E) l v) := by
  have h := contDiff_partial_eta (d := dimE) (by simpa using hv) l
  change ContDiff ℝ ∞
    (fun x => fderiv ℝ v x (EuclideanSpace.single l (1 : ℝ)))
  exact h

omit [FiniteDimensional ℝ E] [NeZero dimE] in
private lemma euclidPartial_eq_zero_of_notMem_tsupport {v : EuclN → ℝ}
    (l : Fin dimE) {y : EuclN} (hy : y ∉ tsupport v) :
    euclidPartial (E := E) l v y = 0 := by
  classical
  have hy_nhds : (tsupport v)ᶜ ∈ 𝓝 y :=
    (isClosed_tsupport v).isOpen_compl.mem_nhds hy
  have hv_zero_evt : v =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem hy_nhds
      (fun y' hy' => image_eq_zero_of_notMem_tsupport hy')
  rw [euclidPartial_def, Filter.EventuallyEq.fderiv_eq hv_zero_evt,
    fderiv_const_apply, zero_apply]

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_tsupport_subset {v : EuclN → ℝ}
    (l : Fin dimE) :
    tsupport (euclidPartial (E := E) l v) ⊆ tsupport v := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  rw [Function.mem_support] at hy
  by_contra hyv
  exact hy (euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hyv)

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_hasCompactSupport {K : Set EuclN} (hK : IsCompact K)
    {v : EuclN → ℝ} (hv_K : tsupport v ⊆ K) (l : Fin dimE) :
    HasCompactSupport (euclidPartial (E := E) l v) :=
  HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans
      ((euclidPartial_tsupport_subset (E := E) l).trans hv_K))

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma wkpNorm_euclidPartial_le {m : ℕ} {Ω'' : Set EuclN}
    (hΩ'' : IsOpen Ω'') {v : EuclN → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv : MemWkp (d := dimE) (m + 1) 2 v Ω'') (l : Fin dimE) :
    iteratedWeakSobolevNorm (d := dimE) m 2 (euclidPartial (E := E) l v) Ω'' ≤
      iteratedWeakSobolevNorm (d := dimE) (m + 1) 2 v Ω'' :=
  wkpNorm_classicalPartial_le (d := dimE) hΩ'' (by simpa using hv_smooth) hv l

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma memWkp_euclidPartial {m : ℕ} {Ω'' : Set EuclN}
    (hΩ'' : IsOpen Ω'') {v : EuclN → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv : MemWkp (d := dimE) (m + 1) 2 v Ω'') (l : Fin dimE) :
    MemWkp (d := dimE) m 2 (euclidPartial (E := E) l v) Ω'' :=
  classicalPartial_memWkp_of_memWkp_succ (d := dimE) hΩ''
    (by simpa using hv_smooth) hv l

omit [NeZero dimE] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma covDerivLowerOrderTerm_eq_sum_componentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (k : Fin dimE)
    (Idx : Fin r → Fin dimE) (Jdx : Fin s → Fin dimE)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx y =
      ∑ p : CompIdx E r s,
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
          tensorComponentEuclid (I := I) (M := M) g r s T α p y := by
  classical
  rw [covDerivLowerOrderTerm_def]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s T α p hy]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartCoeff_mul_contDiff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {v : EuclN → ℝ} (hv : ContDiff ℝ ∞ v) (hv_K : tsupport v ⊆ K) :
    ContDiff ℝ ∞ (fun y => c y * v y) := by
  classical
  obtain ⟨ζ⟩ := exists_chartCutoff (I := I) (M := M) α hK hK_target
  have hζc_smooth : ContDiff ℝ ∞ (fun y => ζ.toFun y * c y) :=
    cutoff_mul_coeff_contDiff (I := I) (M := M) α ζ hc
  have h_eq : (fun y => c y * v y) = (fun y => (ζ.toFun y * c y) * v y) := by
    funext y
    by_cases hyK : y ∈ K
    · rw [ζ.one_on y hyK, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hyK (hv_K hy)),
        mul_zero, mul_zero]
  rw [h_eq]
  exact hζc_smooth.mul hv

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
lemma chartCoeffSum_contDiff (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {ι : Type*} (S : Finset ι) (c v : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α))
    (hv : ∀ a ∈ S, ContDiff ℝ ∞ (v a))
    (hv_K : ∀ a ∈ S, tsupport (v a) ⊆ K) :
    ContDiff ℝ ∞ (fun y => ∑ a ∈ S, c a y * v a y) := by
  classical
  refine ContDiff.sum (fun a ha => ?_)
  exact chartCoeff_mul_contDiff (I := I) (M := M) α hK hK_target
    (hc a ha) (hv a ha) (hv_K a ha)

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma chartCoeffSum_hasCompactSupport {K : Set EuclN}
    (hK : IsCompact K)
    {ι : Type*} (S : Finset ι) (c v : ι → EuclN → ℝ)
    (hv_K : ∀ a ∈ S, tsupport (v a) ⊆ K) :
    HasCompactSupport (fun y => ∑ a ∈ S, c a y * v a y) := by
  classical
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  exact hy (Finset.sum_eq_zero (fun a ha => by
    rw [image_eq_zero_of_notMem_tsupport (fun hy' => hyK (hv_K a ha hy')),
      mul_zero]))

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_wkpNorm_chartCoeffSum_le (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {ι : Type*} (S : Finset ι) (c : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : ι → EuclN → ℝ},
      (∀ a ∈ S, ContDiff ℝ ∞ (v a)) → (∀ a ∈ S, HasCompactSupport (v a)) →
      (∀ a ∈ S, tsupport (v a) ⊆ K) → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' := by
  classical
  have hper : ∀ a ∈ S, ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ {v : EuclN → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ K → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2 (fun y => c a y * v y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c a y * v y) Ω'' ≤
          ENNReal.ofReal Ka * iteratedWeakSobolevNorm (d := dimE) m 2 v Ω'' :=
    fun a ha => exists_wkpNorm_chartCoeff_mul_le (I := I) (M := M)
      α hK hK_target m (hc a ha)
  choose! Ka hKa_nn hKa using hper
  refine ⟨∑ a ∈ S, Ka a, Finset.sum_nonneg (fun a ha => hKa_nn a ha), ?_⟩
  intro v hv_smooth hv_compact hv_K Ω'' hΩ''_open hΩ''_target
  have h_term_mem : ∀ a ∈ S,
      MemWkp (d := dimE) m 2 (fun y => c a y * v a y) Ω'' :=
    fun a ha => (hKa a ha (hv_smooth a ha) (hv_compact a ha) (hv_K a ha)
      hΩ''_open hΩ''_target).1
  refine ⟨memWkp_finset_sum (d := dimE) hΩ''_open S _ h_term_mem, ?_⟩
  set D : ℝ≥0∞ := ∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' with hD_def
  have h_term_le : ∀ a ∈ S,
      iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => c a y * v a y) Ω'' ≤
        ENNReal.ofReal (Ka a) * D := by
    intro a ha
    refine ((hKa a ha (hv_smooth a ha) (hv_compact a ha) (hv_K a ha)
      hΩ''_open hΩ''_target).2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    exact Finset.single_le_sum
      (f := fun b => iteratedWeakSobolevNorm (d := dimE) m 2 (v b) Ω'') (fun b _ => zero_le) ha
  refine (wkpNorm_finset_sum_le (d := dimE) hΩ''_open S _ h_term_mem
    Ka (fun a ha => hKa_nn a ha) D h_term_le).trans ?_
  rw [hD_def]

omit [NeZero dimE] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
lemma exists_wkpNorm_chartCoeffSum_bddBy (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) {ι : Type*} (S : Finset ι) (c : ι → EuclN → ℝ)
    (hc : ∀ a ∈ S, ContDiffOn ℝ ∞ (c a)
      (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {v : ι → EuclN → ℝ},
      (∀ a ∈ S, ContDiff ℝ ∞ (v a)) → (∀ a ∈ S, HasCompactSupport (v a)) →
      (∀ a ∈ S, tsupport (v a) ⊆ K) → ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α → ∀ {G : ℝ≥0∞},
      (∀ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'' ≤ G) →
      MemWkp (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => ∑ a ∈ S, c a y * v a y) Ω'' ≤
          ENNReal.ofReal Kc * G := by
  classical
  obtain ⟨Kc, hKc_nn, hKc⟩ :=
    exists_wkpNorm_chartCoeffSum_le (I := I) (M := M) α hK hK_target m S c hc
  refine ⟨Kc * (S.card : ℝ), mul_nonneg hKc_nn (by positivity), ?_⟩
  intro v hv_cd hv_compact hv_K Ω'' hΩ''_open hΩ''_target G hG
  obtain ⟨h_mem, h_le⟩ := hKc hv_cd hv_compact hv_K hΩ''_open hΩ''_target
  refine ⟨h_mem, h_le.trans ?_⟩
  have hsum : (∑ a ∈ S, iteratedWeakSobolevNorm (d := dimE) m 2 (v a) Ω'') ≤ S.card • G :=
    Finset.sum_le_card_nsmul S _ G hG
  refine (mul_le_mul_of_nonneg_left hsum (zero_le)).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul hKc_nn, ENNReal.ofReal_natCast]

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma eqOn_open_imp_ae_restrict {U : Set EuclN} (hU : IsOpen U)
    {f h : EuclN → ℝ} (hfh : Set.EqOn f h U) :
    f =ᵐ[volume.restrict U] h := by
  have hmem : ∀ᵐ y ∂(volume.restrict U), y ∈ U :=
    ae_restrict_mem hU.measurableSet
  filter_upwards [hmem] with y hy using hfh hy

omit [FiniteDimensional ℝ E] [NeZero dimE] in
lemma euclidPartial_congr_of_eqOn_open {U : Set EuclN} (hU : IsOpen U)
    {f h : EuclN → ℝ} (hfh : Set.EqOn f h U)
    (l : Fin dimE) {y : EuclN} (hy : y ∈ U) :
    euclidPartial (E := E) l f y = euclidPartial (E := E) l h y := by
  have hevt : f =ᶠ[𝓝 y] h :=
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => hfh hz)
  rw [euclidPartial_def, euclidPartial_def, Filter.EventuallyEq.fderiv_eq hevt]

end Headline

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/Bootstrap/BootstrapSource.lean ======
