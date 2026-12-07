-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Smoothness/AnisotropicJoint.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/RawComponentJetBounds.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Projection/JointGramJetBounds.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/EigenChartIncrementMajorant.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/SobolevWeightSummability.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/JointSmoothness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.InteriorTimeSmoothing
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.SmoothRepresentativeRealization
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.MetricGramDifference
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import Submission.DG.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
import Submission.DG.Analysis.Calculus.Smoothness.Tsum
import Submission.DG.Analysis.Spectral.Tensor.SmoothSection.CompactChartJetBound
import Submission.DG.Analysis.Spectral.Tensor.Spectrum.WeylSummability
import Submission.DG.Analysis.Spectral.Tensor.Spectrum.SobolevDecay
import Submission.DG.Analysis.Parabolic.DeTurckRicci.Regularity.JointChart
import Submission.DG.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
import Submission.DG.Analysis.Spectral.Tensor.SmoothSection.SmoothTensorAllOrderCompleteness
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Smoothness/AnisotropicJoint.lean ======
section


open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry

namespace Analysis

section PdIter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma inftyW_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

noncomputable def dirDeriv (v : X) (u : X → ℝ) : X → ℝ := fun y => fderiv ℝ u y v

noncomputable def iteratedDirDeriv : List X → (X → ℝ) → X → ℝ
  | [], u => u
  | v :: L, u => iteratedDirDeriv L (dirDeriv v u)

@[simp] lemma pdIter_nil (u : X → ℝ) : iteratedDirDeriv ([] : List X) u = u := rfl

@[simp] lemma pdIter_cons (v : X) (L : List X) (u : X → ℝ) :
    iteratedDirDeriv (v :: L) u = iteratedDirDeriv L (dirDeriv v u) := rfl

lemma pdDir_congrOn {V : Set X} (hV : IsOpen V) {u₁ u₂ : X → ℝ}
    (h : Set.EqOn u₁ u₂ V) (v : X) : Set.EqOn (dirDeriv v u₁) (dirDeriv v u₂) V := by
  intro y hy
  have hev : u₁ =ᶠ[nhds y] u₂ :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h
  unfold dirDeriv
  rw [hev.fderiv_eq]

lemma pdIter_congrOn {V : Set X} (hV : IsOpen V) {u₁ u₂ : X → ℝ}
    (h : Set.EqOn u₁ u₂ V) (L : List X) :
    Set.EqOn (iteratedDirDeriv L u₁) (iteratedDirDeriv L u₂) V := by
  induction L generalizing u₁ u₂ with
  | nil => exact h
  | cons v L ih => exact ih (pdDir_congrOn hV h v)

lemma pdDir_contDiffOn {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) (v : X) : ContDiffOn ℝ ∞ (dirDeriv v u) V := by
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y) V :=
    hu.fderiv_of_isOpen hV (by exact_mod_cast le_top)
  exact hfd.clm_apply contDiffOn_const

lemma pdIter_contDiffOn {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) (L : List X) : ContDiffOn ℝ ∞ (iteratedDirDeriv L u) V := by
  induction L generalizing u with
  | nil => exact hu
  | cons v L ih => exact ih (pdDir_contDiffOn hV hu v)

lemma differentiableAt_of_contDiffOn_isOpen {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) {y : X} (hy : y ∈ V) : DifferentiableAt ℝ u y := by
  have hdo : DifferentiableOn ℝ u V := hu.differentiableOn inftyW_ne_zero
  exact (hdo y hy).differentiableAt (hV.mem_nhds hy)

lemma pdDir_add_eqOn {V : Set X} (hV : IsOpen V) {u₁ u₂ : X → ℝ}
    (hu₁ : ContDiffOn ℝ ∞ u₁ V) (hu₂ : ContDiffOn ℝ ∞ u₂ V) (v : X) :
    Set.EqOn (dirDeriv v (fun y => u₁ y + u₂ y))
      (fun y => dirDeriv v u₁ y + dirDeriv v u₂ y) V := by
  intro y hy
  unfold dirDeriv
  rw [fderiv_fun_add (differentiableAt_of_contDiffOn_isOpen hV hu₁ hy)
    (differentiableAt_of_contDiffOn_isOpen hV hu₂ hy)]
  rfl

lemma pdIter_add_eqOn {V : Set X} (hV : IsOpen V) {u₁ u₂ : X → ℝ}
    (hu₁ : ContDiffOn ℝ ∞ u₁ V) (hu₂ : ContDiffOn ℝ ∞ u₂ V) (L : List X) :
    Set.EqOn (iteratedDirDeriv L (fun y => u₁ y + u₂ y))
      (fun y => iteratedDirDeriv L u₁ y + iteratedDirDeriv L u₂ y) V := by
  induction L generalizing u₁ u₂ with
  | nil => intro y _; rfl
  | cons v L ih =>
      intro y hy
      have h1 : iteratedDirDeriv (v :: L) (fun y => u₁ y + u₂ y) y
          = iteratedDirDeriv L (dirDeriv v (fun y => u₁ y + u₂ y)) y := rfl
      have h2 := pdIter_congrOn hV (pdDir_add_eqOn hV hu₁ hu₂ v) L hy
      rw [h1, h2]
      exact ih (pdDir_contDiffOn hV hu₁ v) (pdDir_contDiffOn hV hu₂ v) hy

lemma pdDir_const (v : X) (c : ℝ) : dirDeriv v (fun _ => c) = fun _ => (0 : ℝ) := by
  funext y
  unfold dirDeriv
  rw [fderiv_fun_const]
  rfl

lemma pdIter_zero_fun (L : List X) :
    iteratedDirDeriv L (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
      rw [pdIter_cons, pdDir_const]
      exact ih

lemma pdIter_const_of_ne_nil (c : ℝ) {L : List X} (hL : L ≠ []) :
    iteratedDirDeriv L (fun _ => c) = fun _ => (0 : ℝ) := by
  rcases L with - | ⟨v, L'⟩
  · exact absurd rfl hL
  · rw [pdIter_cons, pdDir_const]
    exact pdIter_zero_fun L'

lemma pdDir_smul_eqOn {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) (c : ℝ) (v : X) :
    Set.EqOn (dirDeriv v (fun y => c * u y)) (fun y => c * dirDeriv v u y) V := by
  intro y hy
  unfold dirDeriv
  rw [fderiv_const_mul (differentiableAt_of_contDiffOn_isOpen hV hu hy) c]
  rfl

lemma pdIter_smul_eqOn {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) (c : ℝ) (L : List X) :
    Set.EqOn (iteratedDirDeriv L (fun y => c * u y)) (fun y => c * iteratedDirDeriv L u y) V := by
  induction L generalizing u with
  | nil => intro y _; rfl
  | cons v L ih =>
      intro y hy
      have h2 := pdIter_congrOn hV (pdDir_smul_eqOn hV hu c v) L hy
      rw [pdIter_cons, h2]
      exact ih (pdDir_contDiffOn hV hu v) hy

lemma pdDir_mul_eqOn {V : Set X} (hV : IsOpen V) {u₁ u₂ : X → ℝ}
    (hu₁ : ContDiffOn ℝ ∞ u₁ V) (hu₂ : ContDiffOn ℝ ∞ u₂ V) (v : X) :
    Set.EqOn (dirDeriv v (fun y => u₁ y * u₂ y))
      (fun y => dirDeriv v u₁ y * u₂ y + u₁ y * dirDeriv v u₂ y) V := by
  intro y hy
  unfold dirDeriv
  rw [fderiv_fun_mul (differentiableAt_of_contDiffOn_isOpen hV hu₁ hy)
    (differentiableAt_of_contDiffOn_isOpen hV hu₂ hy)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma pdDir_inv_eqOn {V : Set X} (hV : IsOpen V) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u V) (hne : ∀ y ∈ V, u y ≠ 0) (v : X) :
    Set.EqOn (dirDeriv v (fun y => (u y)⁻¹))
      (fun y => -(u y ^ 2)⁻¹ * dirDeriv v u y) V := by
  intro y hy
  have hdu : HasFDerivAt u (fderiv ℝ u y) y :=
    (differentiableAt_of_contDiffOn_isOpen hV hu hy).hasFDerivAt
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(u y ^ 2)⁻¹) (u y) :=
    hasDerivAt_inv (hne y hy)
  have hcomp : HasFDerivAt (fun z => (u z)⁻¹) ((-(u y ^ 2)⁻¹) • fderiv ℝ u y) y :=
    hinv.comp_hasFDerivAt y hdu
  unfold dirDeriv
  rw [hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul]

end PdIter

section PdIterBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma norm_iteratedFDerivWithin_pdDir_le {O : Set X} (hO : IsOpen O) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u O) (v : X) {y : X} (hy : y ∈ O) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (dirDeriv v u) O y‖ ≤
      ‖v‖ * ‖iteratedFDerivWithin ℝ (n + 1) u O y‖ := by
  have hUD : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  set A : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v with hA_def
  have hA_norm : ‖A‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (fun f => ?_)
    rw [hA_def]
    calc ‖ContinuousLinearMap.apply ℝ ℝ v f‖ = ‖f v‖ := rfl
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
      _ = ‖v‖ * ‖f‖ := by ring
  have heq : Set.EqOn (dirDeriv v u) (A ∘ (fun z => fderivWithin ℝ u O z)) O := by
    intro z hz
    unfold dirDeriv
    rw [Function.comp_apply, ← fderivWithin_of_isOpen hO hz]
    rfl
  have hfd : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ u O z) O :=
    hu.fderivWithin hUD (by exact_mod_cast le_top)
  calc ‖iteratedFDerivWithin ℝ n (dirDeriv v u) O y‖
      = ‖iteratedFDerivWithin ℝ n (A ∘ (fun z => fderivWithin ℝ u O z)) O y‖ := by
        rw [iteratedFDerivWithin_congr heq hy]
    _ ≤ ‖A‖ * ‖iteratedFDerivWithin ℝ n (fun z => fderivWithin ℝ u O z) O y‖ :=
        A.norm_iteratedFDerivWithin_comp_left (hfd y hy) hUD hy
          (by exact_mod_cast le_top)
    _ ≤ ‖v‖ * ‖iteratedFDerivWithin ℝ n (fun z => fderivWithin ℝ u O z) O y‖ :=
        mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
    _ = ‖v‖ * ‖iteratedFDerivWithin ℝ (n + 1) u O y‖ := by
        rw [norm_iteratedFDerivWithin_fderivWithin hUD hy]

lemma norm_iteratedFDerivWithin_pdIter_le {O : Set X} (hO : IsOpen O) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u O) (L : List X) {y : X} (hy : y ∈ O) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (iteratedDirDeriv L u) O y‖ ≤
      (L.map (fun v => ‖v‖)).prod * ‖iteratedFDerivWithin ℝ (n + L.length) u O y‖ := by
  induction L generalizing u n with
  | nil =>
      simp only [pdIter_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil,
        Nat.add_zero]
      exact le_refl _
  | cons v L ih =>
      have h1 := ih (pdDir_contDiffOn hO hu v) n
      have h2 := norm_iteratedFDerivWithin_pdDir_le hO hu v hy (n + L.length)
      have hnn : (0 : ℝ) ≤ (L.map (fun w => ‖w‖)).prod :=
        List.prod_nonneg (by
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨w, _, hw⟩ := ha
          rw [← hw]; exact norm_nonneg w)
      have h3 : ‖iteratedFDerivWithin ℝ n (iteratedDirDeriv (v :: L) u) O y‖ ≤
          (L.map (fun w => ‖w‖)).prod *
            (‖v‖ * ‖iteratedFDerivWithin ℝ (n + L.length + 1) u O y‖) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 hnn)
      have h4 : ((v :: L).map (fun w => ‖w‖)).prod
          = ‖v‖ * (L.map (fun w => ‖w‖)).prod := by
        simp [List.prod_cons]
      have h5 : n + (v :: L).length = n + L.length + 1 := by
        simp [List.length_cons]
        omega
      refine le_trans h3 (le_of_eq ?_)
      rw [h4, h5]
      ring

@[simp] noncomputable def pdVec : (L : List X) → Fin L.length → X
  | [] => fun i => i.elim0
  | v :: L => Fin.snoc (pdVec L) v

lemma pdIter_eq_iteratedFDerivWithin_apply {O : Set X} (hO : IsOpen O) {u : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u O) (L : List X) {y : X} (hy : y ∈ O) :
    iteratedDirDeriv L u y = iteratedFDerivWithin ℝ L.length u O y (pdVec L) := by
  have hUD : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  induction L generalizing u with
  | nil => exact (iteratedFDerivWithin_zero_apply _).symm
  | cons v L ih =>
      have heq : Set.EqOn (dirDeriv v u)
          ((ContinuousLinearMap.apply ℝ ℝ v) ∘ (fun z => fderivWithin ℝ u O z)) O := by
        intro z hz
        unfold dirDeriv
        rw [Function.comp_apply, ← fderivWithin_of_isOpen hO hz]
        rfl
      have hfd : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ u O z) O :=
        hu.fderivWithin hUD (by exact_mod_cast le_top)
      have h2 := ih (pdDir_contDiffOn hO hu v)
      have h3 : iteratedFDerivWithin ℝ L.length (dirDeriv v u) O y
          = (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ L.length (fun z => fderivWithin ℝ u O z) O y) := by
        rw [iteratedFDerivWithin_congr heq hy]
        exact (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDerivWithin_comp_left
          (hfd y hy) hUD hy (by exact_mod_cast le_top)
      have h4 := iteratedFDerivWithin_succ_apply_right (𝕜 := ℝ) (f := u)
        (s := O) hUD hy (Fin.snoc (pdVec L) v : Fin (L.length + 1) → X)
      calc iteratedDirDeriv (v :: L) u y = iteratedDirDeriv L (dirDeriv v u) y := rfl
        _ = iteratedFDerivWithin ℝ L.length (dirDeriv v u) O y (pdVec L) := h2
        _ = (iteratedFDerivWithin ℝ L.length (fun z => fderivWithin ℝ u O z) O y
              (pdVec L)) v := by rw [h3]; rfl
        _ = iteratedFDerivWithin ℝ (L.length + 1) u O y (Fin.snoc (pdVec L) v) := by
              rw [h4]
              simp only [Fin.init_snoc, Fin.snoc_last]
        _ = iteratedFDerivWithin ℝ ((v :: L).length) u O y (pdVec (v :: L)) := rfl

end PdIterBounds

section AnisotropicJointContDiffOn

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def AnisotropicJointContDiffOn (k : ℕ) (T : ℝ) (V : Set X) (W : ℝ → X → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (W t) V) ∧
  (∀ L : List X, ContDiffOn ℝ (k : ℕ)
    (fun q : ℝ × X => iteratedDirDeriv L (W q.1) q.2) (Set.Icc (0 : ℝ) T ×ˢ V))

lemma AnisotropicJointContDiffOn.slice {k : ℕ} {T : ℝ} {V : Set X} {W : ℝ → X → ℝ}
    (h : AnisotropicJointContDiffOn k T V W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContDiffOn ℝ ∞ (W t) V := h.1 t ht

lemma AnisotropicJointContDiffOn.clause {k : ℕ} {T : ℝ} {V : Set X} {W : ℝ → X → ℝ}
    (h : AnisotropicJointContDiffOn k T V W) (L : List X) :
    ContDiffOn ℝ (k : ℕ) (fun q : ℝ × X => iteratedDirDeriv L (W q.1) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ V) := h.2 L

lemma AnisotropicJointContDiffOn.joint {k : ℕ} {T : ℝ} {V : Set X} {W : ℝ → X → ℝ}
    (h : AnisotropicJointContDiffOn k T V W) :
    ContDiffOn ℝ (k : ℕ) (fun q : ℝ × X => W q.1 q.2)
      (Set.Icc (0 : ℝ) T ×ˢ V) := h.2 []

lemma AnisotropicJointContDiffOn.congr {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W₁ : ℝ → X → ℝ} (W₂ : ℝ → X → ℝ) (h : AnisotropicJointContDiffOn k T V W₁)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, Set.EqOn (W₁ t) (W₂ t) V) :
    AnisotropicJointContDiffOn k T V W₂ := by
  refine ⟨fun t ht => (h.1 t ht).congr (fun y hy => (heq t ht hy).symm), fun L => ?_⟩
  refine (h.2 L).congr ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact (pdIter_congrOn hV (heq t ht) L hy).symm

lemma AnisotropicJointContDiffOn.mono {k : ℕ} {T : ℝ} {V V' : Set X} {W : ℝ → X → ℝ}
    (h : AnisotropicJointContDiffOn k T V W) (hsub : V' ⊆ V) : AnisotropicJointContDiffOn k T V'
      W :=
  ⟨fun t ht => (h.1 t ht).mono hsub,
   fun L => (h.2 L).mono (Set.prod_mono (le_refl _) hsub)⟩

lemma AnisotropicJointContDiffOn.pdShift {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W : ℝ → X → ℝ} (h : AnisotropicJointContDiffOn k T V W) (v : X) :
    AnisotropicJointContDiffOn k T V (fun t => dirDeriv v (W t)) :=
  ⟨fun t ht => pdDir_contDiffOn hV (h.1 t ht) v, fun L => h.2 (v :: L)⟩

lemma anisoOn_const {k : ℕ} {T : ℝ} {V : Set X} (c : ℝ) :
    AnisotropicJointContDiffOn k T V (fun _ _ => c) := by
  refine ⟨fun t _ => contDiffOn_const, fun L => ?_⟩
  rcases L with - | ⟨v, L'⟩
  · exact contDiffOn_const
  · have hz : iteratedDirDeriv (v :: L') (fun _ => c) = fun _ => (0 : ℝ) :=
      pdIter_const_of_ne_nil c (by simp)
    simp only [hz]
    exact contDiffOn_const

lemma anisoOn_timeIndep {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u V) :
    AnisotropicJointContDiffOn k T V (fun _ => u) := by
  refine ⟨fun t _ => hu, fun L => ?_⟩
  have hL : ContDiffOn ℝ ∞ (iteratedDirDeriv L u) V := pdIter_contDiffOn hV hu L
  exact (hL.of_le (by exact_mod_cast le_top)).comp contDiffOn_snd
    (fun q hq => hq.2)

lemma AnisotropicJointContDiffOn.add {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W₁ W₂ : ℝ → X → ℝ} (h₁ : AnisotropicJointContDiffOn k T V W₁)
      (h₂ : AnisotropicJointContDiffOn k T V W₂) :
    AnisotropicJointContDiffOn k T V (fun t y => W₁ t y + W₂ t y) := by
  refine ⟨fun t ht => (h₁.1 t ht).add (h₂.1 t ht), fun L => ?_⟩
  refine ((h₁.2 L).add (h₂.2 L)).congr ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact pdIter_add_eqOn hV (h₁.1 t ht) (h₂.1 t ht) L hy

lemma AnisotropicJointContDiffOn.smul {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W : ℝ → X → ℝ} (h : AnisotropicJointContDiffOn k T V W) (c : ℝ) :
    AnisotropicJointContDiffOn k T V (fun t y => c * W t y) := by
  refine ⟨fun t ht => contDiffOn_const.mul (h.1 t ht), fun L => ?_⟩
  refine ((contDiffOn_const (c := c)).mul (h.2 L)).congr ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact pdIter_smul_eqOn hV (h.1 t ht) c L hy

lemma AnisotropicJointContDiffOn.neg {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W : ℝ → X → ℝ} (h : AnisotropicJointContDiffOn k T V W) :
    AnisotropicJointContDiffOn k T V (fun t y => -W t y) := by
  refine (h.smul hV (-1)).congr hV (fun t y => -W t y) (fun t ht z hz => by ring)

lemma AnisotropicJointContDiffOn.sub {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W₁ W₂ : ℝ → X → ℝ} (h₁ : AnisotropicJointContDiffOn k T V W₁)
      (h₂ : AnisotropicJointContDiffOn k T V W₂) :
    AnisotropicJointContDiffOn k T V (fun t y => W₁ t y - W₂ t y) := by
  refine ((h₁.add hV (h₂.neg hV)).congr hV (fun t y => W₁ t y - W₂ t y)
    (fun t ht z hz => by ring))

lemma anisoOn_finsetSum {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {ι : Type*} (s : Finset ι) {W : ι → ℝ → X → ℝ}
    (h : ∀ i ∈ s, AnisotropicJointContDiffOn k T V (W i)) :
    AnisotropicJointContDiffOn k T V (fun t y => ∑ i ∈ s, W i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (anisoOn_const 0).congr hV (fun t y => ∑ i ∈ (∅ : Finset ι), W i t y)
        (fun t _ y _ => by simp)
  | insert a s ha ih =>
      have hWa := h a (Finset.mem_insert_self a s)
      have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine (hWa.add hV hs).congr hV _ (fun t _ y _ => ?_)
      rw [Finset.sum_insert ha]

private lemma anisoOn_mul_clause_graded {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V) :
    ∀ (m : ℕ) (L : List X), L.length ≤ m → ∀ (W₁ W₂ : ℝ → X → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (W₁ t) V) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (W₂ t) V) →
      (∀ L₁ : List X, L₁.length ≤ m → ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × X => iteratedDirDeriv L₁ (W₁ q.1) q.2) (Set.Icc (0 : ℝ) T ×ˢ V)) →
      (∀ L₂ : List X, L₂.length ≤ m → ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × X => iteratedDirDeriv L₂ (W₂ q.1) q.2) (Set.Icc (0 : ℝ) T ×ˢ V)) →
      ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × X => iteratedDirDeriv L (fun y => W₁ q.1 y * W₂ q.1 y) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ V) := by
  intro m
  induction m with
  | zero =>
      intro L hL W₁ W₂ hs₁ hs₂ hc₁ hc₂
      have hLnil : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)
      subst hLnil
      exact (hc₁ [] (le_refl _)).mul (hc₂ [] (le_refl _))
  | succ m ih =>
      intro L hL W₁ W₂ hs₁ hs₂ hc₁ hc₂
      rcases L with - | ⟨v, L'⟩
      · exact (hc₁ [] (Nat.zero_le _)).mul (hc₂ [] (Nat.zero_le _))
      · have hL' : L'.length ≤ m := by
          have hlen : L'.length + 1 ≤ m + 1 := by simpa using hL
          omega
        have hA := ih L' hL' (fun t => dirDeriv v (W₁ t)) W₂
          (fun t ht => pdDir_contDiffOn hV (hs₁ t ht) v) hs₂
          (fun L₁ hlen => hc₁ (v :: L₁) (by simpa using Nat.succ_le_succ hlen))
          (fun L₂ hlen => hc₂ L₂ (Nat.le_succ_of_le hlen))
        have hB := ih L' hL' W₁ (fun t => dirDeriv v (W₂ t)) hs₁
          (fun t ht => pdDir_contDiffOn hV (hs₂ t ht) v)
          (fun L₁ hlen => hc₁ L₁ (Nat.le_succ_of_le hlen))
          (fun L₂ hlen => hc₂ (v :: L₂) (by simpa using Nat.succ_le_succ hlen))
        refine (hA.add hB).congr ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        have hmul : Set.EqOn (dirDeriv v (fun z => W₁ t z * W₂ t z))
            (fun z => dirDeriv v (W₁ t) z * W₂ t z + W₁ t z * dirDeriv v (W₂ t) z) V :=
          pdDir_mul_eqOn hV (hs₁ t ht) (hs₂ t ht) v
        have hstep1 : iteratedDirDeriv (v :: L') (fun z => W₁ t z * W₂ t z) y
            = iteratedDirDeriv L' (fun z => dirDeriv v (W₁ t) z * W₂ t z +
                W₁ t z * dirDeriv v (W₂ t) z) y := by
          rw [pdIter_cons]
          exact pdIter_congrOn hV hmul L' hy
        have hsm₁ : ContDiffOn ℝ ∞ (fun z => dirDeriv v (W₁ t) z * W₂ t z) V :=
          (pdDir_contDiffOn hV (hs₁ t ht) v).mul (hs₂ t ht)
        have hsm₂ : ContDiffOn ℝ ∞ (fun z => W₁ t z * dirDeriv v (W₂ t) z) V :=
          (hs₁ t ht).mul (pdDir_contDiffOn hV (hs₂ t ht) v)
        have hstep2 := pdIter_add_eqOn hV hsm₁ hsm₂ L' hy
        rw [hstep1, hstep2]

lemma AnisotropicJointContDiffOn.mul {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W₁ W₂ : ℝ → X → ℝ} (h₁ : AnisotropicJointContDiffOn k T V W₁)
      (h₂ : AnisotropicJointContDiffOn k T V W₂) :
    AnisotropicJointContDiffOn k T V (fun t y => W₁ t y * W₂ t y) :=
  ⟨fun t ht => (h₁.1 t ht).mul (h₂.1 t ht),
   fun L => anisoOn_mul_clause_graded hV L.length L (le_refl _) W₁ W₂ h₁.1 h₂.1
     (fun L₁ _ => h₁.2 L₁) (fun L₂ _ => h₂.2 L₂)⟩

lemma anisoOn_finsetProd {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {ι : Type*} (s : Finset ι) {W : ι → ℝ → X → ℝ}
    (h : ∀ i ∈ s, AnisotropicJointContDiffOn k T V (W i)) :
    AnisotropicJointContDiffOn k T V (fun t y => ∏ i ∈ s, W i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (anisoOn_const 1).congr hV (fun t y => ∏ i ∈ (∅ : Finset ι), W i t y)
        (fun t _ y _ => by simp)
  | insert a s ha ih =>
      have hWa := h a (Finset.mem_insert_self a s)
      have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine (hWa.mul hV hs).congr hV _ (fun t _ y _ => ?_)
      rw [Finset.prod_insert ha]

private lemma anisoOn_inv_clause {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V) :
    ∀ (m : ℕ) (L : List X), L.length ≤ m → ∀ (W : ℝ → X → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (W t) V) →
      (∀ L' : List X, L'.length ≤ m → ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × X => iteratedDirDeriv L' (W q.1) q.2) (Set.Icc (0 : ℝ) T ×ˢ V)) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ V, W t y ≠ 0) →
      ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × X => iteratedDirDeriv L (fun y => (W q.1 y)⁻¹) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ V) := by
  intro m
  induction m with
  | zero =>
      intro L hL W hsW hcW hne
      have hLnil : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)
      subst hLnil
      exact (hcW [] (le_refl _)).inv
        (by rintro ⟨t, y⟩ ⟨ht, hy⟩; exact hne t ht y hy)
  | succ m ih =>
      intro L hL W hsW hcW hne
      rcases L with - | ⟨v, L'⟩
      · exact (hcW [] (Nat.zero_le _)).inv
          (by rintro ⟨t, y⟩ ⟨ht, hy⟩; exact hne t ht y hy)
      · have hL' : L'.length ≤ m := by
          have hlen : L'.length + 1 ≤ m + 1 := by simpa using hL
          omega
        have hsInv : ∀ t ∈ Set.Icc (0 : ℝ) T,
            ContDiffOn ℝ ∞ (fun z => (W t z)⁻¹) V :=
          fun t ht => (hsW t ht).inv (fun y hy => hne t ht y hy)
        have hcInv : ∀ L'' : List X, L''.length ≤ m → ContDiffOn ℝ (k : ℕ)
            (fun q : ℝ × X => iteratedDirDeriv L'' (fun z => (W q.1 z)⁻¹) q.2)
            (Set.Icc (0 : ℝ) T ×ˢ V) :=
          fun L'' hlen => ih L'' hlen W hsW
            (fun L₃ hlen₃ => hcW L₃ (Nat.le_succ_of_le hlen₃)) hne
        have hsShift : ∀ t ∈ Set.Icc (0 : ℝ) T,
            ContDiffOn ℝ ∞ (dirDeriv v (W t)) V :=
          fun t ht => pdDir_contDiffOn hV (hsW t ht) v
        have hcShift : ∀ L'' : List X, L''.length ≤ m → ContDiffOn ℝ (k : ℕ)
            (fun q : ℝ × X => iteratedDirDeriv L'' (dirDeriv v (W q.1)) q.2)
            (Set.Icc (0 : ℝ) T ×ˢ V) :=
          fun L'' hlen => hcW (v :: L'') (by simpa using Nat.succ_le_succ hlen)
        have hsII : ∀ t ∈ Set.Icc (0 : ℝ) T,
            ContDiffOn ℝ ∞ (fun z => (W t z)⁻¹ * (W t z)⁻¹) V :=
          fun t ht => (hsInv t ht).mul (hsInv t ht)
        have hcII : ∀ L'' : List X, L''.length ≤ m → ContDiffOn ℝ (k : ℕ)
            (fun q : ℝ × X => iteratedDirDeriv L''
              (fun z => (W q.1 z)⁻¹ * (W q.1 z)⁻¹) q.2)
            (Set.Icc (0 : ℝ) T ×ˢ V) :=
          fun L'' hlen =>
            anisoOn_mul_clause_graded hV m L'' hlen _ _ hsInv hsInv hcInv hcInv
        have hcProd : ContDiffOn ℝ (k : ℕ)
            (fun q : ℝ × X => iteratedDirDeriv L'
              (fun z => ((W q.1 z)⁻¹ * (W q.1 z)⁻¹) * dirDeriv v (W q.1) z) q.2)
            (Set.Icc (0 : ℝ) T ×ˢ V) :=
          anisoOn_mul_clause_graded hV m L' hL' _ _ hsII hsShift hcII hcShift
        have hsProd : ∀ t ∈ Set.Icc (0 : ℝ) T,
            ContDiffOn ℝ ∞
              (fun z => ((W t z)⁻¹ * (W t z)⁻¹) * dirDeriv v (W t) z) V :=
          fun t ht => (hsII t ht).mul (hsShift t ht)
        refine ((contDiffOn_const (c := (-1 : ℝ))).mul hcProd).congr ?_
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        have hinv_eq : Set.EqOn (dirDeriv v (fun z => (W t z)⁻¹))
            (fun z => (-1 : ℝ) *
              (((W t z)⁻¹ * (W t z)⁻¹) * dirDeriv v (W t) z)) V := by
          intro z hz
          have h := pdDir_inv_eqOn hV (hsW t ht) (fun w hw => hne t ht w hw) v hz
          rw [h]
          have hz2 : (W t z ^ 2)⁻¹ = (W t z)⁻¹ * (W t z)⁻¹ := by
            rw [sq, mul_inv]
          change -(W t z ^ 2)⁻¹ * dirDeriv v (W t) z
              = (-1 : ℝ) * ((W t z)⁻¹ * (W t z)⁻¹ * dirDeriv v (W t) z)
          rw [hz2]
          ring
        have hstep1 : iteratedDirDeriv (v :: L') (fun z => (W t z)⁻¹) y
            = iteratedDirDeriv L' (fun z => (-1 : ℝ) *
                (((W t z)⁻¹ * (W t z)⁻¹) * dirDeriv v (W t) z)) y := by
          rw [pdIter_cons]
          exact pdIter_congrOn hV hinv_eq L' hy
        have hstep2 := pdIter_smul_eqOn hV (hsProd t ht) (-1 : ℝ) L' hy
        rw [hstep1, hstep2]

lemma AnisotropicJointContDiffOn.inv {k : ℕ} {T : ℝ} {V : Set X} (hV : IsOpen V)
    {W : ℝ → X → ℝ} (h : AnisotropicJointContDiffOn k T V W)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ V, W t y ≠ 0) :
    AnisotropicJointContDiffOn k T V (fun t y => (W t y)⁻¹) :=
  ⟨fun t ht => (h.1 t ht).inv (fun y hy => hne t ht y hy),
   fun L => anisoOn_inv_clause hV L.length L (le_refl _) W h.1
     (fun L' _ => h.2 L') hne⟩

lemma AnisotropicJointContDiffOn.comp_clequiv {k : ℕ} {T : ℝ} {V : Set X}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Y ≃L[ℝ] X) {W : ℝ → X → ℝ} (h : AnisotropicJointContDiffOn k T V W) (hV : IsOpen V) :
    AnisotropicJointContDiffOn k T ((A : Y → X) ⁻¹' V) (fun t z => W t (A z)) := by
  have hVY : IsOpen ((A : Y → X) ⁻¹' V) := hV.preimage A.continuous
  have hkey : ∀ (L : List Y) (u : X → ℝ), ContDiffOn ℝ ∞ u V →
      Set.EqOn (iteratedDirDeriv L (fun z => u (A z)))
        (fun z => iteratedDirDeriv (L.map (fun v => A v)) u (A z)) ((A : Y → X) ⁻¹' V) := by
    intro L
    induction L with
    | nil => intro u hu z hz; rfl
    | cons v L ih =>
        intro u hu z hz
        have hstep : Set.EqOn (dirDeriv v (fun w => u (A w)))
            (fun w => dirDeriv (A v) u (A w)) ((A : Y → X) ⁻¹' V) := by
          intro w hw
          unfold dirDeriv
          have hdu : DifferentiableAt ℝ u (A w) :=
            differentiableAt_of_contDiffOn_isOpen hV hu hw
          have hcomp : fderiv ℝ (fun x => u (A x)) w =
              (fderiv ℝ u (A w)).comp (A : Y →L[ℝ] X) := by
            rw [show (fun x => u (A x)) = u ∘ (A : Y → X) from rfl]
            rw [fderiv_comp w hdu (A.differentiable.differentiableAt)]
            congr 1
            exact A.fderiv
          rw [hcomp]
          rfl
        have h1 : iteratedDirDeriv (v :: L) (fun z => u (A z)) z
            = iteratedDirDeriv L (dirDeriv v (fun w => u (A w))) z := rfl
        have h2 := pdIter_congrOn hVY hstep L hz
        have h3 := ih (dirDeriv (A v) u) (pdDir_contDiffOn hV hu (A v)) hz
        rw [h1, h2, h3]
        rfl
  constructor
  · intro t ht
    exact (h.1 t ht).comp (A.contDiff.contDiffOn (s := (A : Y → X) ⁻¹' V))
      (fun z hz => hz)
  · intro L
    have hjoint := h.2 (L.map (fun v => A v))
    have hmap : ContDiffOn ℝ (k : ℕ)
        (fun q : ℝ × Y => (q.1, (A q.2 : X)))
        (Set.Icc (0 : ℝ) T ×ˢ ((A : Y → X) ⁻¹' V)) :=
      (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)).contDiffOn
    have hmaps : Set.MapsTo (fun q : ℝ × Y => (q.1, (A q.2 : X)))
        (Set.Icc (0 : ℝ) T ×ˢ ((A : Y → X) ⁻¹' V)) (Set.Icc (0 : ℝ) T ×ˢ V) :=
      fun q hq => ⟨hq.1, hq.2⟩
    refine ((hjoint.comp hmap hmaps)).congr ?_
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact hkey L (W t) (h.1 t ht) hz

end AnisotropicJointContDiffOn

end Analysis

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Smoothness/AnisotropicJoint.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/RawComponentJetBounds.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma ccTensorBilinSymm_eq_half_rawComponent
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    (α : M) (a b : Fin (Module.finrank ℝ E)) {p : M}
    (hp : p ∈ (chartAt H α).source) :
    ccTensorBilinSymm (I := I) g S p
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α a p) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α b p) =
      (1 / 2 : ℝ) *
        (tensorChartComponentRaw (I := I) (M := M) g 0 2 S α ![] ![a, b] p +
          tensorChartComponentRaw (I := I) (M := M) g 0 2 S α ![] ![b, a] p) := by
  classical
  rw [ccTensorBilinSymm_apply]
  have hrawAB := tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g 0 2
    S α hp (![] : Fin 0 → Fin (Module.finrank ℝ E))
    (![a, b] : Fin 2 → Fin (Module.finrank ℝ E))
  have hrawBA := tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g 0 2
    S α hp (![] : Fin 0 → Fin (Module.finrank ℝ E))
    (![b, a] : Fin 2 → Fin (Module.finrank ℝ E))
  have hframe : chartFrameBasisModel (I := I) (M := M) α p 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) =
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I p) (1 : ℝ)) := by
    apply ContinuousMultilinearMap.ext
    intro v
    have h := chartFrameBasisModel_apply (I := I) (M := M) α p 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) v
    rw [Fin.prod_univ_zero] at h
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
    exact h
  rw [hframe] at hrawAB hrawBA
  have hbilin : ∀ (i j : Fin (Module.finrank ℝ E)),
      (S.toSection p
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I p) (1 : ℝ)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I p) ℝ)
          (fun k : Fin 2 =>
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α ((![i, j] : Fin 2 → _) k) p) =
        smoothCcTensorBilinForm (I := I) g S p
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p) := by
    intro i j
    have hvecAB : (fun k : Fin 2 =>
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α ((![i, j] : Fin 2 → _) k) p) =
        ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p] := by
      funext k; fin_cases k <;> rfl
    rw [hvecAB, ccTensorBilin_apply]
    rfl
  rw [hrawAB, hrawBA, hbilin a b, hbilin b a]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma norm_iteratedFDerivWithin_rawCompOnE_le_rawPullR
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    ‖iteratedFDerivWithin ℝ m (tensorChartComponentOnModel (I := I) (M := M) g S α Jdx)
        (interior (extChartAt I α).target) y‖ ≤
      ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m *
        ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g 0 2 S α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx)
          (toEuclidean (E := E) y)‖ := by
  classical
  set e : E ≃L[ℝ] EuclN := toEuclidean (E := E) with he_def
  set O : Set E := interior (extChartAt I α).target with hO_def
  have hO_open : IsOpen O := isOpen_interior
  have hcompose : tensorChartComponentOnModel (I := I) (M := M) g S α Jdx =
      (tensorComponentEuclideanChart (I := I) (M := M) g 0 2 S α
        (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) ∘ ⇑e := by
    have h := rawPullR_eq_rawCompOnE_comp (I := I) (M := M) g S α Jdx
    funext z
    have := congrFun h (e z)
    simp only [Function.comp_apply, he_def] at this ⊢
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  rw [hcompose]
  set Oe : Set EuclN := e '' O with hOe_def
  have hOe_open : IsOpen Oe := e.isOpenMap O hO_open
  have hUDe : UniqueDiffOn ℝ Oe := hOe_open.uniqueDiffOn
  have hpre : (⇑e) ⁻¹' Oe = O := by rw [hOe_def, Set.preimage_image_eq _ e.injective]
  have hey : e y ∈ Oe := ⟨y, hy, rfl⟩
  have hOe_sub : Oe ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I)
    (M := M) α := by
    rw [hOe_def]
    rintro z ⟨x, hx, rfl⟩
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm (I := I)
      (M := M)]
    simp only [Set.mem_preimage, he_def, ContinuousLinearEquiv.symm_apply_apply]
    exact interior_subset hx
  have hcr := e.iteratedFDerivWithin_comp_right
    (f := tensorComponentEuclideanChart (I := I) (M := M) g 0 2 S α
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx)
    hUDe (x := y) hey m
  rw [hpre] at hcr
  rw [hcr]
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hOe_open hey]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
lemma exists_rawCompOnE_jet_le_toHs_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m k : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m)
    {B : Set E} (hB_compact : IsCompact B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m (tensorChartComponentOnModel (I := I) (M := M) g S α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          C * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * k) S‖ := by
  classical
  set O : Set E := interior (extChartAt I α).target with hO_def
  set K : Set EuclN := (toEuclidean (E := E)) '' B with hK_def
  have hK_compact : IsCompact K := hB_compact.image (toEuclidean (E := E)).continuous
  have hK_sub : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M)
    α := by
    rw [hK_def]
    rintro z ⟨x, hx, rfl⟩
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm (I := I)
      (M := M)]
    simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact interior_subset (hB hx)
  set KM : Set M := (extChartAt I α).symm '' B with hKM_def
  have hKM_compact : IsCompact KM :=
    hB_compact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono
        (fun x hx => interior_subset (hB hx)))
  have hKM_sub : KM ⊆ (chartAt H α).source := by
    rw [hKM_def]
    rintro b ⟨x, hx, rfl⟩
    have hx' : x ∈ (extChartAt I α).target := interior_subset (hB hx)
    have := (extChartAt I α).map_target hx'
    rwa [extChartAt_source (I := I)] at this
  obtain ⟨Cpeel, hCpeel_nn, hpeel⟩ :=
    iteratedFDeriv_rawPullR_le_zeroContent_sum_on_compact (I := I) (M := M) g 0 2 α m
      hK_compact hK_sub m (le_refl m)
  have hz_per : ∀ i : ℕ, ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ (S : SmoothCcTensor g 0 2) {b : M}, b ∈ KM →
      tensorComponentAbsSum (I := I) (M := M) g 0 (2 + i)
          (iteratedCovGrad g 0 2 i S) α (toEuclidean (E := E) (extChartAt I α b)) ≤
        Cz * (letI : Bundle.RiemannianBundle
                (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
          ‖(iteratedCovGrad g 0 2 i S).toSection b‖) := by
    intro i
    obtain ⟨Cz, hCz_nn, hCz⟩ :=
      exists_zeroContentR_le_fiberNorm_on_compact (I := I) (M := M) g 0 (2 + i) α
        hKM_compact hKM_sub
    exact ⟨Cz, hCz_nn, fun S b hb => hCz (iteratedCovGrad g 0 2 i S) hb⟩
  choose Czf hCzf_nn hCzf using hz_per
  set Czmax : ℝ := (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    Czf with hCzmax_def
  have hCzmax_nn : 0 ≤ Czmax := by
    rw [hCzmax_def]
    exact le_trans (hCzf_nn 0) (Finset.le_sup' Czf (Finset.mem_range.mpr (Nat.succ_pos m)))
  have hCz_le : ∀ i ∈ Finset.range (m + 1), Czf i ≤ Czmax :=
    fun i hi => Finset.le_sup' Czf hi
  obtain ⟨Cemb, hCemb_pos, hCemb⟩ :=
    iteratedCovGrad_toSobolev_embedding_Cm_singleNorm (I := I) (M := M) g 0 2 k m h_super
  set Cnorm : ℝ := ‖(toEuclidean (E := E) : E →L[ℝ] EuclN)‖ ^ m with hCnorm_def
  have hCnorm_nn : 0 ≤ Cnorm := by rw [hCnorm_def]; positivity
  refine ⟨Cnorm * (Cpeel * (Czmax * Cemb)), by positivity, fun S y hy => ?_⟩
  set N : ℝ := ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * k) S‖ with hN_def
  have hN_nn : 0 ≤ N := norm_nonneg _
  set b : M := (extChartAt I α).symm y with hb_def
  have hyt : y ∈ (extChartAt I α).target := interior_subset (hB hy)
  have hb_mem : b ∈ KM := ⟨y, hy, rfl⟩
  have hyB : toEuclidean (E := E) y ∈ K := ⟨y, hy, rfl⟩
  have hy_eq : extChartAt I α b = y := by rw [hb_def]; exact (extChartAt I α).right_inv hyt
  have hrev := norm_iteratedFDerivWithin_rawCompOnE_le_rawPullR (I := I) (M := M) g S α Jdx m
    (hB hy)
  refine le_trans hrev ?_
  have hpeel_y := hpeel S m (le_refl m) 0 (by omega) (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
    (toEuclidean (E := E) y) hyB
  rw [iteratedCovGrad_zero] at hpeel_y
  have hsum_fiber : ∑ i ∈ Finset.range (m + 1),
        tensorComponentAbsSum (I := I) (M := M) g 0 (2 + (0 + i))
          (iteratedCovGrad g 0 2 (0 + i) S) α (toEuclidean (E := E) y) ≤
      Czmax * ∑ i ∈ Finset.range (m + 1),
        (letI : Bundle.RiemannianBundle
           (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
        ‖(iteratedCovGrad g 0 2 i S).toSection b‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Nat.zero_add]
    have hzi := hCzf i S hb_mem
    rw [hy_eq] at hzi
    refine le_trans hzi ?_
    let : Bundle.RiemannianBundle (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
    exact mul_le_mul_of_nonneg_right (hCz_le i hi) (norm_nonneg _)
  have hemb := hCemb S b
  have hpeel_y' : ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g 0 2 S α
        (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) (toEuclidean (E := E) y)‖ ≤
      Cpeel * (Czmax * (Cemb * N)) := by
    refine le_trans hpeel_y ?_
    have hstep1 : Cpeel * ∑ i ∈ Finset.range (m + 1),
          tensorComponentAbsSum (I := I) (M := M) g 0 (2 + (0 + i))
            (iteratedCovGrad g 0 2 (0 + i) S) α (toEuclidean (E := E) y) ≤
        Cpeel * (Czmax * ∑ i ∈ Finset.range (m + 1),
          (letI : Bundle.RiemannianBundle
             (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
          ‖(iteratedCovGrad g 0 2 i S).toSection b‖)) :=
      mul_le_mul_of_nonneg_left hsum_fiber hCpeel_nn
    refine le_trans hstep1 ?_
    have hfiber_le : ∑ i ∈ Finset.range (m + 1),
          (letI : Bundle.RiemannianBundle
             (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
          ‖(iteratedCovGrad g 0 2 i S).toSection b‖) ≤ Cemb * N := hemb
    have hthis : Czmax * ∑ i ∈ Finset.range (m + 1),
          (letI : Bundle.RiemannianBundle
             (fun bb : M => Tensor0SBundle.TensorRSSpace 0 (2 + i) I bb) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + i)
          ‖(iteratedCovGrad g 0 2 i S).toSection b‖) ≤ Czmax * (Cemb * N) :=
      mul_le_mul_of_nonneg_left hfiber_le hCzmax_nn
    exact mul_le_mul_of_nonneg_left hthis hCpeel_nn
  calc Cnorm * ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g 0 2 S α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) (toEuclidean (E := E) y)‖
      ≤ Cnorm * (Cpeel * (Czmax * (Cemb * N))) :=
        mul_le_mul_of_nonneg_left hpeel_y' hCnorm_nn
    _ = Cnorm * (Cpeel * (Czmax * Cemb)) * N := by ring

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
lemma exists_rawCompOnE_eigen_jet_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    {B : Set E} (hB_compact : IsCompact B) (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ (m' : ℕ), m' ≤ m → ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  set kE : ℕ := Module.finrank ℝ E + 2 * m + 1 with hkE_def
  obtain ⟨Cdec, hCdec_nn, hCdec⟩ :=
    eigenvectorSmooth_toHs_norm_le_lambda_pow (I := I) (M := M) g kE
  have hper : ∀ m' : ℕ, m' ≤ m → ∃ Cm' : ℝ, 0 ≤ Cm' ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          Cm' * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
    intro m' hm'
    have h_super : 2 * kE > Module.finrank ℝ E + 2 * m' := by rw [hkE_def]; omega
    obtain ⟨Cj, hCj_nn, hCj⟩ :=
      exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α Jdx m' kE h_super
        hB_compact hB
    refine ⟨Cj * Cdec, by positivity, fun i y hy => ?_⟩
    have h1 := hCj (eigenvectorSmooth (I := I) (M := M) g 0 2 i) y hy
    have h2 := hCdec i
    have hbase_nn : (0 : ℝ) ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
      have := tensor_lambda_nonneg (I := I) (M := M) i; positivity
    calc ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖
        ≤ Cj * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * kE)
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i)‖ := h1
      _ ≤ Cj * (Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE)) :=
          mul_le_mul_of_nonneg_left h2 hCj_nn
      _ = Cj * Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by ring
  choose Cf hCf_nn hCf using hper
  set Cmax : ℝ := (Finset.range (m + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (fun b => if hb : b ≤ m then Cf b hb else 0) with hCmax_def
  have hCmax_ge : ∀ (m' : ℕ) (h : m' ≤ m), Cf m' h ≤ Cmax := by
    intro m' h
    rw [hCmax_def]
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun b => if hb : b ≤ m then Cf b hb else 0)
      (Finset.mem_range.mpr (by omega : m' < m + 1)))
    rw [dite_eq_left h]
  refine ⟨Cmax, 2 * kE, ?_, fun m' hm' i y hy => ?_⟩
  · exact le_trans (hCf_nn 0 (Nat.zero_le m)) (hCmax_ge 0 (Nat.zero_le m))
  · refine le_trans (hCf m' hm' i y hy) ?_
    refine mul_le_mul_of_nonneg_right (hCmax_ge m' hm') ?_
    have := tensor_lambda_nonneg (I := I) (M := M) i; positivity

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/RawComponentJetBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Projection/JointGramJetBounds.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma norm_iteratedFDeriv_clm_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (i : ℕ) (hi : 1 ≤ i) (x : F) :
    ‖iteratedFDeriv ℝ i (fun p => L p) x‖ ≤ (‖L‖ + 1) ^ i := by
  have hD1 : (1 : ℝ) ≤ ‖L‖ + 1 := by have := norm_nonneg L; linarith
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · interval_cases i
    rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    simp only [pow_one]; linarith [norm_nonneg L]
  · obtain ⟨j, rfl⟩ : ∃ jj, i = (jj + 1) + 1 := ⟨i - 2, by omega⟩
    have hz : ‖iteratedFDeriv ℝ ((j + 1) + 1) (fun p => L p) x‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (fun p => L p) = fun _ : F => (L : F →L[ℝ] G) := by
        funext y; exact ContinuousLinearMap.fderiv L
      rw [hfd, iteratedFDeriv_const_of_ne (by omega) (L : F →L[ℝ] G)]
      simp
    rw [hz]; positivity

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma norm_iteratedFDerivWithin_compFst_le
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {a bb : ℝ} {B : Set E}
    (hUD : UniqueDiffOn ℝ (Set.Icc a bb ×ˢ B)) (hab : a < bb)
    (n : ℕ) (q : ℝ × E) (hq : q ∈ Set.Icc a bb ×ˢ B)
    (C : ℝ) (hC : ∀ j ≤ n, ‖iteratedDeriv j f q.1‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E => f p.1) (Set.Icc a bb ×ˢ B) q‖ ≤
      (n.factorial : ℝ) * C * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n := by
  classical
  set s := Set.Icc a bb ×ˢ B with hs_def
  set t := Set.Icc a bb with ht_def
  set L : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E with hL_def
  have hUDt : UniqueDiffOn ℝ t := uniqueDiffOn_Icc hab
  have hmaps : Set.MapsTo (fun p : ℝ × E => p.1) s t := fun p hp => hp.1
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f)
    (f := fun p : ℝ × E => p.1) (n := n) (s := s) (t := t) (x := q) (N := ∞)
    hf.contDiffOn contDiffOn_fst (by exact_mod_cast le_top) hUDt hUD hmaps hq
    (C := C) (D := ‖L‖ + 1)
    (fun i hi => by
      have heq : iteratedFDerivWithin ℝ i f t q.1 = iteratedFDeriv ℝ i f q.1 :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUDt
          (hf.contDiffAt.of_le (by exact_mod_cast le_top)) (hmaps hq)
      rw [heq, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hC i hi)
    (fun i hi1 hin => by
      have hwithin : iteratedFDerivWithin ℝ i (fun p : ℝ × E => p.1) s q =
          iteratedFDeriv ℝ i (fun p : ℝ × E => p.1) q :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUD
          ((contDiff_fst (𝕜 := ℝ)).contDiffAt.of_le (by exact_mod_cast le_top)) hq
      rw [hwithin]
      exact norm_iteratedFDeriv_clm_le L i hi1 q)
  have hcomp : (f ∘ (fun p : ℝ × E => p.1)) = (fun p : ℝ × E => f p.1) := rfl
  rw [hcomp] at hbound
  exact hbound

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma norm_iteratedFDerivWithin_compSnd_le
    (spatial : E → ℝ) {O : Set E} (hO_open : IsOpen O)
    (hspatial : ContDiffOn ℝ ∞ spatial O)
    {a bb : ℝ} {B : Set E} (hBO : B ⊆ O)
    (hUD : UniqueDiffOn ℝ (Set.Icc a bb ×ˢ B))
    (n : ℕ) (q : ℝ × E) (hq : q ∈ Set.Icc a bb ×ˢ B)
    (C : ℝ) (hC : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j spatial O q.2‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E => spatial p.2) (Set.Icc a bb ×ˢ B) q‖ ≤
      (n.factorial : ℝ) * C * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n := by
  classical
  set s := Set.Icc a bb ×ˢ B with hs_def
  set L : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E with hL_def
  have hUDO : UniqueDiffOn ℝ O := hO_open.uniqueDiffOn
  have hmaps : Set.MapsTo (fun p : ℝ × E => p.2) s O := fun p hp => hBO hp.2
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := spatial)
    (f := fun p : ℝ × E => p.2) (n := n) (s := s) (t := O) (x := q) (N := ∞)
    hspatial contDiffOn_snd (by exact_mod_cast le_top) hUDO hUD hmaps hq
    (C := C) (D := ‖L‖ + 1)
    (fun i hi => hC i hi)
    (fun i hi1 hin => by
      have hwithin : iteratedFDerivWithin ℝ i (fun p : ℝ × E => p.2) s q =
          iteratedFDeriv ℝ i (fun p : ℝ × E => p.2) q :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUD
          ((contDiff_snd (𝕜 := ℝ)).contDiffAt.of_le (by exact_mod_cast le_top)) hq
      rw [hwithin]
      exact norm_iteratedFDeriv_clm_le L i hi1 q)
  have hcomp : (spatial ∘ (fun p : ℝ × E => p.2)) = (fun p : ℝ × E => spatial p.2) := rfl
  rw [hcomp] at hbound
  exact hbound

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma norm_iteratedFDerivWithin_compFst_le_ofOrder
    (kk : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (kk : ℕ) f) {a bb : ℝ} {B : Set E}
    (hUD : UniqueDiffOn ℝ (Set.Icc a bb ×ˢ B)) (hab : a < bb)
    (n : ℕ) (hn : n ≤ kk) (q : ℝ × E) (hq : q ∈ Set.Icc a bb ×ˢ B)
    (C : ℝ) (hC : ∀ j ≤ n, ‖iteratedDeriv j f q.1‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E => f p.1) (Set.Icc a bb ×ˢ B) q‖ ≤
      (n.factorial : ℝ) * C * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n := by
  classical
  set s := Set.Icc a bb ×ˢ B with hs_def
  set t := Set.Icc a bb with ht_def
  set L : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E with hL_def
  have hUDt : UniqueDiffOn ℝ t := uniqueDiffOn_Icc hab
  have hmaps : Set.MapsTo (fun p : ℝ × E => p.1) s t := fun p hp => hp.1
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f)
    (f := fun p : ℝ × E => p.1) (n := n) (s := s) (t := t) (x := q)
    (N := ((kk : ℕ) : WithTop ℕ∞))
    hf.contDiffOn contDiffOn_fst (by exact_mod_cast hn) hUDt hUD hmaps hq
    (C := C) (D := ‖L‖ + 1)
    (fun i hi => by
      have heq : iteratedFDerivWithin ℝ i f t q.1 = iteratedFDeriv ℝ i f q.1 :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUDt
          (hf.contDiffAt.of_le (by exact_mod_cast le_trans hi hn)) (hmaps hq)
      rw [heq, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hC i hi)
    (fun i hi1 hin => by
      have hwithin : iteratedFDerivWithin ℝ i (fun p : ℝ × E => p.1) s q =
          iteratedFDeriv ℝ i (fun p : ℝ × E => p.1) q :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUD
          ((contDiff_fst (𝕜 := ℝ)).contDiffAt.of_le (by exact_mod_cast le_top)) hq
      rw [hwithin]
      exact norm_iteratedFDeriv_clm_le L i hi1 q)
  have hcomp : (f ∘ (fun p : ℝ × E => p.1)) = (fun p : ℝ × E => f p.1) := rfl
  rw [hcomp] at hbound
  exact hbound

end Calculus
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Projection/JointGramJetBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/EigenChartIncrementMajorant.lean ======
section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def eigenChartIncrementMode
    (g : SmoothRiemannianMetric I M)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) : ℝ × E → ℝ :=
  fun q : ℝ × E =>
    φ i q.1 *
      ccTensorBilinSymm (I := I) g
        (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.eigenvectorSmooth
          (I := I) (M := M) g 0 2 i)
        ((extChartAt I α).symm q.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2))

omit [BoundarylessManifold I M] in
theorem eigenChartIncrementMode_contDiffOn
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    ContDiffOn ℝ ∞ (eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  set S := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.eigenvectorSmooth
    (I := I) (M := M) g 0 2 i with hS_def
  have hB : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        b (ccTensorBilinSymm (I := I) g S b))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    (MetricRealization.ccTensorBilinSymm_contMDiff (I := I) g S).contMDiffOn
  have hv := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α i'
  have hw := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j'
  have happ :
      ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun m : M => (⟨m,
            ccTensorBilinSymm (I := I) g S m
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' m)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' m)⟩ :
              TotalSpace ℝ (Bundle.Trivial M ℝ)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id) hB hv hw
  have hScal : ContMDiffOn I 𝓘(ℝ) ∞
      (fun m : M => ccTensorBilinSymm (I := I) g S m
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' m)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' m))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro x hx
    have hpx := happ x hx
    rw [Bundle.contMDiffWithinAt_totalSpace] at hpx
    exact hpx.2
  rw [Integral.Measure.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hScal
  have hsource_eq : (chartAt H α).source = (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
  rw [hsource_eq] at hScal
  have hmapsTo : Set.MapsTo (extChartAt I α).symm (interior (extChartAt I α).target)
      (extChartAt I α).source := by
    intro y hy
    have hy' : y ∈ (extChartAt I α).target := interior_subset hy
    exact (extChartAt I α).map_target hy'
  have hsymm_cmdiff : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (interior (extChartAt I α).target) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α).mono interior_subset
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y : E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm y)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y)))
      (interior (extChartAt I α).target) :=
    hScal.comp hsymm_cmdiff hmapsTo
  have hSpace : ContDiffOn ℝ ∞
      (fun y : E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm y)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y)))
      (interior (extChartAt I α).target) :=
    hcomp.contDiffOn
  have htime : ContDiffOn ℝ ∞ (fun q : ℝ × E => φ i q.1)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
  have hspaceComp : ContDiffOn ℝ ∞
      (fun q : ℝ × E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm q.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    hSpace.comp contDiffOn_snd (Set.mapsTo_snd_prod)
  exact htime.mul hspaceComp

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
private def eigenSpatialFactor
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) : E → ℝ :=
  fun y : E =>
    ccTensorBilinSymm (I := I) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i)
      ((extChartAt I α).symm y)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y))

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
private lemma eigenSpatialFactor_eqOn
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    Set.EqOn (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
      (fun y : E => (1 / 2 : ℝ) *
        (tensorChartComponentOnModel (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![i', j'] y +
          tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![j', i'] y))
      (interior (extChartAt I α).target) := by
  intro y hy
  have hsrc : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    have hyt : y ∈ (extChartAt I α).target := interior_subset hy
    have := (extChartAt I α).map_target hyt
    rwa [extChartAt_source (I := I)] at this
  rw [eigenSpatialFactor,
    ccTensorBilinSymm_eq_half_rawComponent (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α i' j' hsrc]
  rfl

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
private lemma eigenSpatialFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    ContDiffOn ℝ ∞ (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
      (interior (extChartAt I α).target) := by
  refine ContDiffOn.congr ?_ (eigenSpatialFactor_eqOn (I := I) (M := M) g α i' j' i)
  have hadd : ContDiffOn ℝ ∞
      (fun y : E => tensorChartComponentOnModel (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![i', j'] y +
          tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![j', i'] y)
      (interior (extChartAt I α).target) :=
    (rawCompOnE_contDiffOn (I := I) (M := M) g (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α
      ![i', j']).add
      (rawCompOnE_contDiffOn (I := I) (M := M) g (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α
        ![j', i'])
  exact contDiffOn_const.mul hadd

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
private lemma exists_eigenSpatialFactor_jet_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E)) (m : ℕ)
    {B : Set E} (hB_compact : IsCompact B) (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ (m' : ℕ), m' ≤ m → ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
            (interior (extChartAt I α).target) y‖ ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  set O : Set E := interior (extChartAt I α).target with hO_def
  have hUDO : UniqueDiffOn ℝ O := isOpen_interior.uniqueDiffOn
  set kE : ℕ := Module.finrank ℝ E + 2 * m + 1 with hkE_def
  have hper : ∀ m' : ℕ, m' ≤ m → ∃ Cm' : ℝ, 0 ≤ Cm' ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i) O y‖ ≤
          Cm' * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
   intro m' hm'
   have h_super : 2 * kE > Module.finrank ℝ E + 2 * m' := by rw [hkE_def]; omega
   obtain ⟨Cab, hCab_nn, hCab⟩ :=
     exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α ![i', j'] m' kE h_super
       hB_compact hB
   obtain ⟨Cba, hCba_nn, hCba⟩ :=
     exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α ![j', i'] m' kE h_super
       hB_compact hB
   obtain ⟨Cdec, hCdec_nn, hCdec⟩ :=
     eigenvectorSmooth_toHs_norm_le_lambda_pow (I := I) (M := M) g kE
   refine ⟨(1 / 2 : ℝ) * (Cab + Cba) * Cdec, by positivity, fun i y hy => ?_⟩
   set S := eigenvectorSmooth (I := I) (M := M) g 0 2 i with hS_def
   have hcongr : iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i) O y =
       iteratedFDerivWithin ℝ m'
         ((1 / 2 : ℝ) • (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j'] +
           tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i'])) O y := by
     refine iteratedFDerivWithin_congr ?_ (hB hy) m'
     intro z hz
     rw [eigenSpatialFactor_eqOn (I := I) (M := M) g α i' j' i hz]
     simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS_def]
   rw [hcongr]
   have hcd_ab : ContDiffWithinAt ℝ (m' : ℕ∞)
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y :=
     ((rawCompOnE_contDiffOn (I := I) (M := M) g S α ![i', j']).contDiffWithinAt (hB hy)).of_le
       (by exact_mod_cast le_top)
   have hcd_ba : ContDiffWithinAt ℝ (m' : ℕ∞)
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O y :=
     ((rawCompOnE_contDiffOn (I := I) (M := M) g S α ![j', i']).contDiffWithinAt (hB hy)).of_le
       (by exact_mod_cast le_top)
   rw [iteratedFDerivWithin_const_smul_apply
     (f := tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j'] +
         tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) (hcd_ab.add hcd_ba) hUDO
           (hB hy),
     iteratedFDerivWithin_add_apply hcd_ab hcd_ba hUDO (hB hy)]
   refine le_trans (norm_smul_le (1 / 2 : ℝ)
     (iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y
       +
       iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O
         y)) ?_
   have htri : ‖iteratedFDerivWithin ℝ m'
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
         iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O
           y‖ ≤
       Cab * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ +
         Cba * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ :=
     le_trans (norm_add_le _ _) (add_le_add (hCab S y hy) (hCba S y hy))
   set N : ℝ := ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ with hN_def
   have hN_nn : 0 ≤ N := norm_nonneg _
   have hdec : N ≤ Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := hCdec i
   have hbase_nn : (0 : ℝ) ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) :=
     pow_nonneg (by have := tensor_lambda_nonneg (I := I) (M := M) i; linarith) _
   calc ‖(1 / 2 : ℝ)‖ * ‖iteratedFDerivWithin ℝ m'
          (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
           iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i'])
             O y‖
       ≤ ‖(1 / 2 : ℝ)‖ * ((Cab + Cba) * N) := by
         refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
         calc ‖iteratedFDerivWithin ℝ m'
                (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
               iteratedFDerivWithin ℝ m'
                 (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O y‖
             ≤ Cab * N + Cba * N := htri
           _ = (Cab + Cba) * N := by ring
     _ ≤ ‖(1 / 2 : ℝ)‖ * ((Cab + Cba) *
       (Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE))) := by
         refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
         exact mul_le_mul_of_nonneg_left hdec (by positivity)
     _ = (1 / 2 : ℝ) * (Cab + Cba) * Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
       (2 * kE) := by
         rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; ring
  choose Cf hCf_nn hCf using hper
  set Cmax : ℝ := (Finset.range (m + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (fun b => if hb : b ≤ m then Cf b hb else 0) with hCmax_def
  have hCmax_ge : ∀ (m' : ℕ) (h : m' ≤ m), Cf m' h ≤ Cmax := by
    intro m' h
    rw [hCmax_def]
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun b => if hb : b ≤ m then Cf b hb else 0)
      (Finset.mem_range.mpr (by omega : m' < m + 1)))
    rw [dite_eq_left h]
  refine ⟨Cmax, 2 * kE, ?_, fun m' hm' i y hy => ?_⟩
  · exact le_trans (hCf_nn 0 (Nat.zero_le m)) (hCmax_ge 0 (Nat.zero_le m))
  · refine le_trans (hCf m' hm' i y hy) ?_
    refine mul_le_mul_of_nonneg_right (hCmax_ge m' hm') ?_
    exact pow_nonneg (by have := tensor_lambda_nonneg (I := I) (M := M) i; linarith) _

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (eigenvectorSmooth tensorChartComponentRaw) in
theorem eigenChartIncrementMode_iteratedFDerivWithin_summable_majorant
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    {B : Set E} (hB_compact : IsCompact B) (hB_uniq : UniqueDiffOn ℝ B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∀ k : ℕ, ∃ v : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable v ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2) (q : ℝ × E),
        q ∈ Set.Icc (0 : ℝ) T ×ˢ B →
        ‖iteratedFDerivWithin ℝ k (eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤ v i := by
  classical
  intro k
  set O : Set E := interior (extChartAt I α).target with hO_def
  set s : Set (ℝ × E) := Set.Icc (0 : ℝ) T ×ˢ B with hs_def
  have hUD : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hT).prod hB_uniq
  obtain ⟨Csp, pSp, hCsp_nn, hCsp⟩ :=
    exists_eigenSpatialFactor_jet_le_lambda_pow (I := I) (M := M) g α i' j' k hB_compact hB
  set sW : ℕ := weylSobolevExp (E := E) + 1 with hsW_def
  set σ0 : ℝ := 2 * (pSp : ℝ) + 2 * (sW : ℝ) with hσ0_def
  have hσ0_nn : (0 : ℝ) ≤ σ0 := by rw [hσ0_def]; positivity
  have htime : ∀ a : ℕ, ∃ Cm : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cm ∧
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
        tensorSobolevWeight (I := I) (M := M) i σ0 * (iteratedDeriv a (φ i) t) ^ 2 ≤ Cm i :=
    fun a => hmodemass a σ0 hσ0_nn
  choose Cmf hCmf_summable hCmf using htime
  have hweyl : Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
      tensorSobolevWeight (I := I) (M := M) i (-(2 * (sW : ℝ)))) := by
    refine tensorEigen_summable_negpow (I := I) (M := M) g (2 * (sW : ℝ)) ?_
    rw [hsW_def]; push_cast; have := weylSobolevExp_gt_finrank (E := E)
    have h0 : (0:ℝ) ≤ (weylSobolevExp (E := E) : ℝ) := by positivity
    nlinarith [h0]
  have hbase_pos : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
      (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := fun i => by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have htime_pt : ∀ (j : ℕ) (i : TensorEigenIdx (I := I) (M := M) g 0 2) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) T →
      |iteratedDeriv j (φ i) t| ≤
        Real.sqrt (Cmf j i) * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
          (-(((pSp : ℝ)) + (sW : ℝ))) := by
    intro j i t ht
    have hmm := hCmf j i t ht
    have hw : tensorSobolevWeight (I := I) (M := M) i σ0 =
        ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (((pSp : ℝ)) + (sW : ℝ))) ^ 2 := by
      unfold tensorSobolevWeight
      rw [hσ0_def, show 2 * (pSp : ℝ) + 2 * (sW : ℝ) = ((pSp : ℝ) + (sW : ℝ)) * 2 by ring,
        Real.rpow_mul (hbase_pos i).le, Real.rpow_two]
    rw [hw] at hmm
    set W : ℝ := (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (((pSp : ℝ)) + (sW : ℝ)) with
      hW_def
    have hW_pos : 0 < W := Real.rpow_pos_of_pos (hbase_pos i) _
    have hCm_nn : 0 ≤ Cmf j i := le_trans (by positivity) hmm
    have habs : |iteratedDeriv j (φ i) t| ≤ Real.sqrt (Cmf j i) / W := by
      rw [le_div_iff₀ hW_pos]
      have h2 : (|iteratedDeriv j (φ i) t| * W) ^ 2 ≤ (Real.sqrt (Cmf j i)) ^ 2 := by
        rw [Real.sq_sqrt hCm_nn, mul_pow, sq_abs]
        nlinarith [hmm, hW_pos.le]
      have hlhs_nn : 0 ≤ |iteratedDeriv j (φ i) t| * W := by positivity
      nlinarith [Real.sqrt_nonneg (Cmf j i), h2, hlhs_nn, sq_nonneg
        (|iteratedDeriv j (φ i) t| * W - Real.sqrt (Cmf j i))]
    rw [Real.rpow_neg (hbase_pos i).le]
    rw [div_eq_mul_inv] at habs
    rwa [← hW_def]
  set Kconst : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) *
    (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ k * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ k *
    Csp with hKconst_def
  have hKconst_nn : 0 ≤ Kconst := by rw [hKconst_def]; positivity
  set wfun : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun i => tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) with hwfun_def
  have hwfun_nn : ∀ i, 0 ≤ wfun i := fun i => by
    rw [hwfun_def]; exact (tensorSobolevWeight_nonneg (I := I) (M := M) i _)
  have hwfun_sq : ∀ i, wfun i ^ 2 = tensorSobolevWeight (I := I) (M := M) i (-(2 * (sW : ℝ))) := by
    intro i
    rw [hwfun_def]
    unfold tensorSobolevWeight
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hbase_pos i).le]
    congr 1; push_cast; ring
  have hCm_nn : ∀ (a : ℕ) (i : TensorEigenIdx (I := I) (M := M) g 0 2), 0 ≤ Cmf a i := by
    intro a i
    have h := hCmf a i 0 (Set.left_mem_Icc.mpr hT.le)
    have hw := tensorSobolevWeight_pos (I := I) (M := M) i σ0
    nlinarith [sq_nonneg (iteratedDeriv a (φ i) 0), hw.le, h]
  set termf : ℕ → TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun a i => Kconst * ((∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i) with htermf_def
  have hw2_summable : Summable (fun i => wfun i ^ 2) := by simp_rw [hwfun_sq]; exact hweyl
  have hsqrt_summable : ∀ j, Summable (fun i => Real.sqrt (Cmf j i) * wfun i) := by
    intro j
    have hbound : ∀ i, Real.sqrt (Cmf j i) * wfun i ≤ (Cmf j i + wfun i ^ 2) / 2 := by
      intro i
      have h1 : Real.sqrt (Cmf j i) * wfun i ≤ (Real.sqrt (Cmf j i) ^ 2 + wfun i ^ 2) / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (Cmf j i) - wfun i), Real.sq_sqrt (hCm_nn j i)]
      rwa [Real.sq_sqrt (hCm_nn j i)] at h1
    have hnn : ∀ i, 0 ≤ Real.sqrt (Cmf j i) * wfun i :=
      fun i => mul_nonneg (Real.sqrt_nonneg _) (hwfun_nn i)
    exact Summable.of_nonneg_of_le hnn hbound (((hCmf_summable j).add hw2_summable).div_const 2)
  have htermf_summable : ∀ a, Summable (termf a) := by
    intro a
    refine Summable.mul_left Kconst ?_
    have heq : (fun i => (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i) =
        (fun i => ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) * wfun i) := by
      funext i; rw [Finset.sum_mul]
    rw [heq]
    exact summable_sum (fun j _ => hsqrt_summable j)
  refine ⟨fun i => ∑ a ∈ Finset.range (k + 1), termf a i, ?_, ?_⟩
  · exact summable_sum (fun a _ => htermf_summable a)
  · intro i q hq
    have hqt : q.1 ∈ Set.Icc (0 : ℝ) T := hq.1
    have hqB : q.2 ∈ B := hq.2
    have hbase_nn : (0 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := (hbase_pos i).le
    have hcd_fst : ContDiffOn ℝ ∞ (fun p : ℝ × E => φ i p.1) s :=
      ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
    have hcd_snd : ContDiffOn ℝ ∞
      (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) s := by
      refine (eigenSpatialFactor_contDiffOn (I := I) (M := M) g α i' j' i).comp contDiffOn_snd ?_
      intro p hp; exact hB hp.2
    have heqmode : eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i =
        (fun p : ℝ × E => φ i p.1) *
          (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) := by
      funext p; rw [eigenChartIncrementMode]; rfl
    rw [heqmode]
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (f := fun p : ℝ × E => φ i p.1)
      (g := fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2)
      hcd_fst hcd_snd hUD (x := q) hq (n := k) (by exact_mod_cast le_top)
    refine le_trans hleib ?_
    change _ ≤ ∑ a ∈ Finset.range (k + 1), termf a i
    refine Finset.sum_le_sum (fun a ha => ?_)
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    set Cφa : ℝ := (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) *
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(((pSp : ℝ)) + (sW : ℝ))) with hCφa_def
    have hCφa_nn : 0 ≤ Cφa := by
      rw [hCφa_def]
      exact mul_nonneg (Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _))
        (Real.rpow_nonneg hbase_nn _)
    have hfst_bnd := norm_iteratedFDerivWithin_compFst_le (φ i) (hφ_smooth i) hUD hT a q hq Cφa
      (fun jj hjj => by
        rw [Real.norm_eq_abs]
        refine le_trans (htime_pt jj i q.1 hqt) ?_
        rw [hCφa_def]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_nn _)
        refine Finset.single_le_sum (f := fun j => Real.sqrt (Cmf j i))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hsnd_bnd := norm_iteratedFDerivWithin_compSnd_le
      (eigenSpatialFactor (I := I) (M := M) g α i' j' i) isOpen_interior
      (eigenSpatialFactor_contDiffOn (I := I) (M := M) g α i' j' i) hB hUD (k - a) q hq
      (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)
      (fun jj hjj => hCsp jj (by omega) i q.2 hqB)
    have hfn_nn : (0:ℝ) ≤ ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ := norm_nonneg _
    have hgn_nn : (0:ℝ) ≤ ‖iteratedFDerivWithin ℝ (k - a)
        (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) s q‖ := norm_nonneg
          _
    have hchoose_nn : (0:ℝ) ≤ (k.choose a : ℝ) := by positivity
    have hF1 := hfst_bnd
    have hG1 := hsnd_bnd
    have hsp_nn : 0 ≤ Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp :=
      mul_nonneg hCsp_nn (pow_nonneg hbase_nn _)
    have hprod : ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
          ‖iteratedFDerivWithin ℝ (k - a)
            (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) s q‖ ≤
        ((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
          (((k - a).factorial : ℝ) * (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
            (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a)) := by
      refine mul_le_mul hF1 hG1 hgn_nn ?_
      positivity
    calc (k.choose a : ℝ) * ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (k - a)
              (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) s q‖
        = (k.choose a : ℝ) * (‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (k - a)
              (fun p : ℝ × E => eigenSpatialFactor (I := I) (M := M) g α i' j' i p.2) s q‖) :=
                by ring
      _ ≤ (k.choose a : ℝ) * (((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a)
        *
            (((k - a).factorial : ℝ) * (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)
              *
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a))) :=
          mul_le_mul_of_nonneg_left hprod hchoose_nn
      _ ≤ termf a i := by
          simp only [htermf_def, hCφa_def, hKconst_def, hwfun_def]
          have hcollapse : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
            (-(((pSp : ℝ)) + (sW : ℝ))) *
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp =
              tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) := by
            unfold tensorSobolevWeight
            rw [← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) pSp,
              ← Real.rpow_add (hbase_pos i)]
            congr 1; ring
          set Ssqrt : ℝ := ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) with hSs_def
          have hSs_nn : 0 ≤ Ssqrt := Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
          have hbinom : (k.choose a : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (k.choose a : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow k a
              _ = (2:ℝ) ^ k := by push_cast; ring
          have hfa : (a.factorial : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hak
          have hfka : ((k-a).factorial : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hfst_pow : (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a ≤
              (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ k :=
            pow_le_pow_right₀ (by linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ E)]) hak
          have hsnd_pow : (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a) ≤
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ k :=
            pow_le_pow_right₀ (by linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ E)]) (by omega)
          have hlhs_eq : (k.choose a : ℝ) * (((a.factorial : ℝ) *
                (Ssqrt * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                  (-(((pSp : ℝ)) + (sW : ℝ)))) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
              (((k - a).factorial : ℝ) *
                (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a))) =
              ((k.choose a : ℝ) * (a.factorial : ℝ) * ((k-a).factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a) * Csp) *
              (Ssqrt * ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                (-(((pSp : ℝ)) + (sW : ℝ))) *
                (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)) := by ring
          rw [hlhs_eq, hcollapse]
          have hrhs_eq : (2 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ k * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^
                  k * Csp *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) =
              ((2 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ k * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^
                  k * Csp) *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) := by ring
          rw [hrhs_eq]
          refine mul_le_mul ?_ (le_refl _) ?_ (by positivity)
          · have hcoef_nn : (0:ℝ) ≤ (k.choose a : ℝ) * (a.factorial : ℝ) * ((k-a).factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a) * Csp := by positivity
            have hstep : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k-a).factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (k - a) * Csp ≤
                (2:ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ k * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^
                  k * Csp := by
              have hfst_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) := by positivity
              have hsnd_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) := by positivity
              gcongr
            exact hstep
          · exact mul_nonneg hSs_nn (tensorSobolevWeight_nonneg (I := I) (M := M) i _)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/EigenChartIncrementMajorant.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/SobolevWeightSummability.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma weight_two_rpow_eq_sq (g : SmoothRiemannianMetric I M)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) (pp : ℝ) :
    tensorSobolevWeight (I := I) (M := M) i (2 * pp)
      = ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pp) ^ 2 := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  unfold tensorSobolevWeight
  rw [show (2 : ℝ) * pp = pp * 2 by ring, Real.rpow_mul hbase_pos.le, Real.rpow_two]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma abs_le_sqrt_of_weight_sq_le (g : SmoothRiemannianMetric I M)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) (pp : ℝ) {v C : ℝ}
    (h : tensorSobolevWeight (I := I) (M := M) i (2 * pp) * v ^ 2 ≤ C) :
    |v| ≤ Real.sqrt C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-pp) := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have hw := weight_two_rpow_eq_sq (I := I) (M := M) g i pp
  rw [hw] at h
  set W : ℝ := (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pp with hW_def
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hbase_pos _
  have hC_nn : 0 ≤ C := le_trans (by positivity) h
  have habs : |v| ≤ Real.sqrt C / W := by
    rw [le_div_iff₀ hW_pos]
    have h2 : (|v| * W) ^ 2 ≤ (Real.sqrt C) ^ 2 := by
      rw [Real.sq_sqrt hC_nn, mul_pow, sq_abs]
      nlinarith [h, hW_pos.le]
    have hlhs_nn : 0 ≤ |v| * W := by positivity
    nlinarith [Real.sqrt_nonneg C, h2, hlhs_nn,
      sq_nonneg (|v| * W - Real.sqrt C)]
  rw [Real.rpow_neg hbase_pos.le]
  rw [div_eq_mul_inv] at habs
  rwa [← hW_def]

omit [BoundarylessManifold I M] in
lemma summable_sqrt_mul_weight_neg (g : SmoothRiemannianMetric I M)
    (Cm : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (hCm : Summable Cm)
    (hCm_nn : ∀ i, 0 ≤ Cm i) {sW : ℝ} (hsW : ((weylSobolevExp (E := E) : ℕ) : ℝ) < sW) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
      Real.sqrt (Cm i) * tensorSobolevWeight (I := I) (M := M) i (-sW)) := by
  have hbase_pos : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
      (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := fun i => by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have hweyl : Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
      tensorSobolevWeight (I := I) (M := M) i (-(2 * sW))) := by
    refine tensorEigen_summable_negpow (I := I) (M := M) g (2 * sW) ?_
    have h0 : (0 : ℝ) ≤ ((weylSobolevExp (E := E) : ℕ) : ℝ) := by positivity
    nlinarith [h0]
  have hw_sq : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
      tensorSobolevWeight (I := I) (M := M) i (-sW) ^ 2
        = tensorSobolevWeight (I := I) (M := M) i (-(2 * sW)) := by
    intro i
    unfold tensorSobolevWeight
    rw [← Real.rpow_natCast ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-sW)) 2,
      ← Real.rpow_mul (hbase_pos i).le]
    congr 1; push_cast; ring
  have hbound : ∀ i, Real.sqrt (Cm i) * tensorSobolevWeight (I := I) (M := M) i (-sW)
      ≤ (Cm i + tensorSobolevWeight (I := I) (M := M) i (-(2 * sW))) / 2 := by
    intro i
    have h1 : Real.sqrt (Cm i) * tensorSobolevWeight (I := I) (M := M) i (-sW)
        ≤ (Real.sqrt (Cm i) ^ 2 + tensorSobolevWeight (I := I) (M := M) i (-sW) ^ 2) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (Cm i) - tensorSobolevWeight (I := I) (M := M) i (-sW)),
        Real.sq_sqrt (hCm_nn i)]
    rw [Real.sq_sqrt (hCm_nn i), hw_sq i] at h1
    exact h1
  have hnn : ∀ i, 0 ≤ Real.sqrt (Cm i) * tensorSobolevWeight (I := I) (M := M) i (-sW) :=
    fun i => mul_nonneg (Real.sqrt_nonneg _)
      (tensorSobolevWeight_nonneg (I := I) (M := M) i _)
  exact Summable.of_nonneg_of_le hnn hbound ((hCm.add hweyl).div_const 2)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/SobolevWeightSummability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/JointSmoothness.lean ======
section

open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.Sobolev.CSupTensor
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
    DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_add (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (S + T) x v w =
      ccTensorBilinSymm (I := I) g S x v w + ccTensorBilinSymm (I := I) g T x v w := by
  rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
  have hbilin : ∀ (a b : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g (S + T) x a b =
        smoothCcTensorBilinForm (I := I) g S x a b + smoothCcTensorBilinForm (I := I) g T x a
          b := by
    intro a b
    rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorBilin_apply]
    show ccTensorModel (I := I) g (S + T) x ![a, b] =
      ccTensorModel (I := I) g S x ![a, b] + ccTensorModel (I := I) g T x ![a, b]
    have hmodel : ccTensorModel (I := I) g (S + T) x =
        ccTensorModel (I := I) g S x + ccTensorModel (I := I) g T x := by
      rw [ccTensorModel, ccTensorModel, ccTensorModel]
      have hmul : (ccTensorMultilinear (I := I) g (S + T) x :
            Tensor0SBundle.Tensor0SSpace 2 I x) =
          (ccTensorMultilinear (I := I) g S x : Tensor0SBundle.Tensor0SSpace 2 I x) +
            (ccTensorMultilinear (I := I) g T x : Tensor0SBundle.Tensor0SSpace 2 I x) := by
        rw [ccTensorMultilinear_apply, ccTensorMultilinear_apply, ccTensorMultilinear_apply,
          SmoothCcTensor.toSection_add]
        exact add_apply _ _ _
      rw [hmul, Tensor0SBundle.Tensor0SSpace.toModel_add]
    rw [hmodel, add_apply]
  rw [hbilin v w, hbilin w v]; ring

omit [BoundarylessManifold I M] in
private theorem tensorL2_ext_of_tensorL2Coeff'
    (g : SmoothRiemannianMetric I M)
    {S T : TensorL2 0 2 g}
    (h : ∀ i, tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) S i =
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) T i) :
    S = T := by
  classical
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2 with hhc
  set b :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) hc with hb
  apply b.repr.injective
  ext i
  have hS : (b.repr S) i = tensorL2Coeff (I := I) (M := M) hc S i := rfl
  have hT : (b.repr T) i = tensorL2Coeff (I := I) (M := M) hc T i := rfl
  rw [hS, hT, h i]

omit [BoundarylessManifold I M] in
theorem allHs_of_weighted_summable
    (g : SmoothRiemannianMetric I M) (u : TensorL2 0 2 g)
    (hsum : ∀ σ : ℝ, 0 ≤ σ →
      Summable (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
        tensorSobolevWeight (I := I) (M := M) i σ *
          (tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i) ^ 2)) :
    ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g 0 2 σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) hσ v = u := by
  intro σ hσ
  classical
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2 with hhc
  set v : TensorHs (I := I) (M := M) g 0 2 σ :=
    { coeff := fun i => tensorL2Coeff (I := I) (M := M) hc u i
      weighted_summable := hsum σ hσ } with hv
  refine ⟨v, ?_⟩
  refine tensorL2_ext_of_tensorL2Coeff' (I := I) (M := M) g (fun i => ?_)
  rw [tensorHsToL2_tensorL2Coeff]

omit [BoundarylessManifold I M] in
private theorem ccTensorBilinSymm_finiteEigenCombo
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (finiteEigenCombo (I := I) (M := M) g F c) x v w =
      ∑ i ∈ F, c i *
        ccTensorBilinSymm (I := I) g (eigenSmooth (I := I) (M := M) g i) x v w := by
  classical
  rw [finiteEigenCombo_eq]
  induction F using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : SmoothCcTensor g 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g 0 2) := by
        rw [zero_smul]
      rw [h0, ccTensorBilinSymm_smul, zero_mul]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ccTensorBilinSymm_add,
        ccTensorBilinSymm_smul, ih]

def fibreSymmBilinForm (x : M) (T : Tensor0SBundle.TensorRSSpace 0 2 I x)
    (v w : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (
    Tensor0SBundle.Tensor0SSpace.toModel
      (T (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) ![v, w]
    + Tensor0SBundle.Tensor0SSpace.toModel
      (T (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) ![w, v])

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_eq_fibreSymmBilinForm (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g S x v w =
      fibreSymmBilinForm (I := I) x (S.toSection x) v w := by
  rw [ccTensorBilinSymm_apply, ccTensorBilin_apply, ccTensorBilin_apply]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem fibreSymmBilinForm_add (x : M) (T₁ T₂ : Tensor0SBundle.TensorRSSpace 0 2 I x)
    (v w : TangentSpace I x) :
    fibreSymmBilinForm (I := I) x (T₁ + T₂) v w =
      fibreSymmBilinForm (I := I) x T₁ v w + fibreSymmBilinForm (I := I) x T₂ v w := by
  unfold fibreSymmBilinForm
  rw [show (T₁ + T₂) (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      = T₁ (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
        + T₂ (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl,
    Tensor0SBundle.Tensor0SSpace.toModel_add, add_apply,
    add_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
theorem fibreSymmBilinForm_smul (x : M) (a : ℝ) (T : Tensor0SBundle.TensorRSSpace 0 2 I x)
    (v w : TangentSpace I x) :
    fibreSymmBilinForm (I := I) x (a • T) v w = a * fibreSymmBilinForm (I := I) x T v w := by
  unfold fibreSymmBilinForm
  rw [show (a • T) (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      = a • (T (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))) from rfl,
    Tensor0SBundle.Tensor0SSpace.toModel_smul, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
theorem fibreSymmBilinForm_sum {ι : Type*} (s : Finset ι) (x : M)
    (c : ι → ℝ) (T : ι → Tensor0SBundle.TensorRSSpace 0 2 I x)
    (v w : TangentSpace I x) :
    fibreSymmBilinForm (I := I) x (∑ i ∈ s, c i • T i) v w =
      ∑ i ∈ s, c i * fibreSymmBilinForm (I := I) x (T i) v w := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Tensor0SBundle.TensorRSSpace 0 2 I x) =
          (0 : ℝ) • (0 : Tensor0SBundle.TensorRSSpace 0 2 I x) := by rw [zero_smul]
      rw [h0, fibreSymmBilinForm_smul, zero_mul]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, fibreSymmBilinForm_add,
        fibreSymmBilinForm_smul, ih]

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (tensorChartComponentRaw) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_eq_sum_chartBasis (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (β : M) {b : M} (hb : b ∈ (chartAt H β).source)
    (v w : TangentSpace I b) :
    ccTensorBilinSymm (I := I) g S b v w =
      ∑ Q : CompIdx E 0 2,
        tensorChartComponentRaw (I := I) (M := M) g 0 2 S β Q.1 Q.2 b *
          fibreSymmBilinForm (I := I) b
            (chartBasisFiberSection (I := I) (M := M) 0 2 β Q b) v w := by
  rw [ccTensorBilinSymm_eq_fibreSymmBilinForm,
    toSection_eq_sum_chartBasisFiberSection (I := I) (M := M) g 0 2 S β hb,
    fibreSymmBilinForm_sum]

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral in
open DifferentialGeometry.Analysis.Sobolev.Chart in
omit [BoundarylessManifold I M] in
theorem spectralChartComponent_tendsto
    (g : SmoothRiemannianMetric I M) (u : TensorL2 0 2 g)
    (hcauchy : ∀ k : ℕ, CauchySeq (fun n =>
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * k)
        (spectralPartialSum (I := I) (M := M) g u n)))
    (hF_L2 : Tendsto (fun n => (spectralPartialSum (I := I) (M := M) g u n : TensorL2 0 2 g))
      atTop (𝓝 u))
    (Trep : SmoothCcTensor g 0 2) (hTrep : (Trep : TensorL2 0 2 g) = u)
    (β : M) (P : TensorCompIdx (E := E) 0 2)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    Tendsto (fun n => tensorChartComponent (I := I) (M := M) g 0 2
        (spectralPartialSum (I := I) (M := M) g u n) β P.1 P.2 y)
      atTop (𝓝 (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2 y)) := by
  classical
  set F : ℕ → SmoothCcTensor g 0 2 :=
    fun n => spectralPartialSum (I := I) (M := M) g u n with hF_def
  set S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartTargetEuclid (I := I) (M := M) β with hS_def
  set μ : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartLebesgueMeasure (I := I) (M := M) β with hμ_def
  have hμ_eq : μ = (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict S := by
    rw [hμ_def, chartLebesgueMeasure, hS_def]
  have hS_open : IsOpen S := chartTargetEuclid_isOpen (I := I) (M := M) β
  obtain ⟨uP, huP_contDiff, _huP_support, huP_tendsto⟩ :=
    exists_chartComponent_limit_smooth_compactSupport (I := I) (M := M) g 0 2 F hcauchy β
  have hmemFn : ∀ n,
      MemLp (tensorChartComponent (I := I) (M := M) g 0 2 (F n) β P.1 P.2) 2 μ :=
    fun n => tensorChartComponent_memLp (I := I) (M := M) g 0 2 (F n) β P.1 P.2
  have hmemTrep : MemLp (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2) 2 μ :=
    tensorChartComponent_memLp (I := I) (M := M) g 0 2 Trep β P.1 P.2
  have hL2cont : Tendsto (fun n => tensorL2ChartComponent (I := I) (M := M) g 0 2
        ((F n : TensorL2 0 2 g)) β P) atTop
        (𝓝 (tensorL2ChartComponent (I := I) (M := M) g 0 2 u β P)) :=
    ((continuous_tensorL2ChartComponent (I := I) (M := M) g 0 2 β P).tendsto u).comp hF_L2
  have hLp_Fn : ∀ n, tensorL2ChartComponent (I := I) (M := M) g 0 2
      ((F n : TensorL2 0 2 g)) β P = (hmemFn n).toLp _ :=
    fun n => tensorL2ChartComponent_smoothToTensorL2_eq (I := I) (M := M) g 0 2 (F n) β P
  have hLp_Trep : tensorL2ChartComponent (I := I) (M := M) g 0 2 u β P = hmemTrep.toLp _ := by
    rw [← hTrep]
    exact tensorL2ChartComponent_smoothToTensorL2_eq (I := I) (M := M) g 0 2 Trep β P
  rw [hLp_Trep] at hL2cont
  simp only [hLp_Fn] at hL2cont
  have heLp : Tendsto (fun n => eLpNorm
      (tensorChartComponent (I := I) (M := M) g 0 2 (F n) β P.1 P.2 -
        tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2) 2 μ) atTop (𝓝 0) := by
    have hed : Tendsto (fun n => edist ((hmemFn n).toLp _)
        (hmemTrep.toLp (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2)))
        atTop (𝓝 (edist (hmemTrep.toLp _) (hmemTrep.toLp _))) :=
      hL2cont.edist tendsto_const_nhds
    rw [edist_self] at hed
    refine hed.congr (fun n => ?_)
    exact Lp.edist_toLp_toLp _ _ (hmemFn n) hmemTrep
  have h_tim : TendstoInMeasure μ
      (fun n => tensorChartComponent (I := I) (M := M) g 0 2 (F n) β P.1 P.2)
      atTop (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (p := 2) (by norm_num)
      heLp
  obtain ⟨σ, hσ_mono, hσ_ae⟩ := h_tim.exists_seq_tendsto_ae
  have hae_eq : (uP P) =ᵐ[μ] tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2 := by
    filter_upwards [hσ_ae] with z hz
    have hfull : Tendsto
        (fun n => tensorChartComponent (I := I) (M := M) g 0 2 (F (σ n)) β P.1 P.2 z)
        atTop (𝓝 (uP P z)) := (huP_tendsto P z).comp hσ_mono.tendsto_atTop
    exact tendsto_nhds_unique hfull hz
  have huP_contOn : ContinuousOn (uP P) S := (huP_contDiff P).continuousOn
  have hTrep_contOn :
      ContinuousOn (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2) S :=
    (tensorChartComponent_contDiff_top (I := I) (M := M) g 0 2 Trep β P.1 P.2).continuous.continuousOn
  have hEqOn :
      Set.EqOn (uP P) (tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2) S := by
    rw [hμ_eq] at hae_eq
    exact MeasureTheory.Measure.eqOn_of_ae_eq hae_eq huP_contOn hTrep_contOn
      (by rw [hS_open.interior_eq]; exact subset_closure)
  have hlimit_y :
      tensorChartComponent (I := I) (M := M) g 0 2 Trep β P.1 P.2 y = uP P y :=
    (hEqOn hy).symm
  rw [hlimit_y]
  exact huP_tendsto P y

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral in
open DifferentialGeometry.Analysis.Sobolev.Chart in
private theorem spectralPartialSum_ccTensorBilinSymm_tendsto
    (g : SmoothRiemannianMetric I M) (u : TensorL2 0 2 g)
    (hu : ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g 0 2 σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) hσ v = u)
    (Trep : SmoothCcTensor g 0 2)
    (hTrep : (Trep : TensorL2 0 2 g) = u)
    (x : M) (v w : TangentSpace I x) :
    Filter.Tendsto
      (fun n => ccTensorBilinSymm (I := I) g
          (spectralPartialSum (I := I) (M := M) g u n) x v w)
      Filter.atTop
      (𝓝 (ccTensorBilinSymm (I := I) g Trep x v w)) := by
  classical
  set F : ℕ → SmoothCcTensor g 0 2 :=
    fun n => spectralPartialSum (I := I) (M := M) g u n with hF_def
  have hcauchy : ∀ k : ℕ, CauchySeq (fun n =>
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (2 * k) (F n)) :=
    fun k => spectralPartialSum_toHs_cauchy (I := I) (M := M) g u hu (2 * k)
  have hF_L2 : Tendsto (fun n => (F n : TensorL2 0 2 g)) atTop (𝓝 u) :=
    spectralPartialSum_toL2_tendsto (I := I) (M := M) g u
  have hsum := chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hexists : ∃ β ∈ chartAtlasPOUFinset (I := I) (M := M),
      0 < ((chartAtlasPOU I M) β : C^∞⟮I, M; ℝ⟯) x := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ β ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) β : M → ℝ) x = 0 := by
      intro β hβ
      have hle := hcon β hβ
      have hnn := (chartAtlasPOU I M).nonneg β x
      linarith
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at hsum
    exact absurd hsum (by norm_num)
  obtain ⟨β, _hβmem, hβpos⟩ := hexists
  set ρ : ℝ := ((chartAtlasPOU I M) β : C^∞⟮I, M; ℝ⟯) x with hρ_def
  have hx_source : x ∈ (chartAt H β).source := by
    have hsub := chartAtlasPOU_isSubordinate (I := I) (M := M) β
    apply hsub
    exact subset_tsupport _ (Function.mem_support.mpr (ne_of_gt hβpos))
  set yx : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (extChartAt I β x) with hyx_def
  have hyx_mem : yx ∈ chartTargetEuclid (I := I) (M := M) β :=
    toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) β hx_source
  have hround : (extChartAt I β).symm (toEuclidean.symm yx) = x := by
    rw [hyx_def, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I β).left_inv (by rw [extChartAt_source (I := I)]; exact hx_source)
  have hcomp_eq : ∀ (Z : SmoothCcTensor g 0 2) (Q : CompIdx E 0 2),
      tensorChartComponent (I := I) (M := M) g 0 2 Z β Q.1 Q.2 yx =
        ρ * tensorChartComponentRaw (I := I) (M := M) g 0 2 Z β Q.1 Q.2 x := by
    intro Z Q
    rw [tensorChartComponent_def,
      chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hyx_mem, hround]
    rfl
  have hraw_tendsto : ∀ Q : CompIdx E 0 2,
      Tendsto (fun n => tensorChartComponentRaw (I := I) (M := M) g 0 2 (F n) β Q.1 Q.2 x)
        atTop (𝓝 (tensorChartComponentRaw (I := I) (M := M) g 0 2 Trep β Q.1 Q.2 x)) := by
    intro Q
    have hct := spectralChartComponent_tendsto (I := I) (M := M) g u hcauchy hF_L2 Trep hTrep
      β Q hyx_mem
    simp only [hcomp_eq] at hct
    have hρne : ρ ≠ 0 := ne_of_gt hβpos
    have hscaled := hct.const_mul ρ⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hρne, one_mul] at hscaled
    exact hscaled
  rw [ccTensorBilinSymm_eq_sum_chartBasis (I := I) (M := M) g Trep β hx_source v w]
  have hrw : (fun n => ccTensorBilinSymm (I := I) g (F n) x v w) =
      fun n => ∑ Q : CompIdx E 0 2,
        tensorChartComponentRaw (I := I) (M := M) g 0 2 (F n) β Q.1 Q.2 x *
          fibreSymmBilinForm (I := I) x
            (chartBasisFiberSection (I := I) (M := M) 0 2 β Q x) v w := by
    funext n
    exact ccTensorBilinSymm_eq_sum_chartBasis (I := I) (M := M) g (F n) β hx_source v w
  rw [hrw]
  refine tendsto_finsetSum _ (fun Q _ => ?_)
  exact (hraw_tendsto Q).mul_const _

private theorem realizedChartGramIncrement_eigenSeries_eq
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (T_rep : ℝ → SmoothCcTensor g 0 2)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcoeff : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2),
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (T_rep t)) i = φ i t)
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (i' j' : Fin (Module.finrank ℝ E)) :
    ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target,
      ccTensorBilinSymm (I := I) g (T_rep q.1) ((extChartAt I α).symm q.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2))
        = ∑' i, eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q := by
  classical
  rintro q ⟨hqt, hqy⟩
  set t : ℝ := q.1 with ht_def
  set x : M := (extChartAt I α).symm q.2 with hx_def
  set vv : TangentSpace I x := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' x with hvv
  set ww : TangentSpace I x := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' x with hww
  set u : TensorL2 0 2 g := SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (T_rep t) with hu_def
  have hcoeff_t : ∀ i, tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) u i = φ i t :=
    fun i => hcoeff t hqt i
  have hu : ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ vH : TensorHs (I := I) (M := M) g 0 2 σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) hσ vH = u := by
    refine allHs_of_weighted_summable (I := I) (M := M) g u (fun σ hσ => ?_)
    obtain ⟨Cmaj, hCmaj_sum, hCmaj⟩ := hmodemass 0 σ hσ
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hCmaj_sum
    · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _)
    · have h := hCmaj i t hqt
      rw [iteratedDeriv_zero] at h
      rw [hcoeff_t i]
      exact h
  have hpartial : ∀ n,
      ccTensorBilinSymm (I := I) g (spectralPartialSum (I := I) (M := M) g u n) x vv ww =
        ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q := by
    intro n
    rw [spectralPartialSum, ccTensorBilinSymm_finiteEigenCombo]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hcoeff_t i, eigenChartIncrementMode]
  have hTrep_u : (T_rep t : TensorL2 0 2 g) = u := by rw [hu_def, SmoothCcTensor.toL2_apply]
  have htend_lhs : Filter.Tendsto
      (fun n => ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)
      Filter.atTop
      (𝓝 (ccTensorBilinSymm (I := I) g (T_rep t) x vv ww)) := by
    have h := spectralPartialSum_ccTensorBilinSymm_tendsto
      (I := I) (M := M) g u hu (T_rep t) hTrep_u x vv ww
    refine h.congr (fun n => (hpartial n))
  set Ω : Set E := interior (extChartAt I α).target with hΩ_def
  have hΩ_open : IsOpen Ω := isOpen_interior
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open q.2 hqy
  set Bc : Set E := Metric.closedBall q.2 (r / 2) with hBc_def
  have hBc_sub : Bc ⊆ Ω := by
    intro z hz
    rw [hBc_def, Metric.mem_closedBall] at hz
    exact hball_sub (by rw [Metric.mem_ball]; linarith)
  have hBc_compact : IsCompact Bc := isCompact_closedBall q.2 (r / 2)
  have hBc_int_ne : (interior Bc).Nonempty := by
    rw [hBc_def, interior_closedBall q.2 (by positivity : (r / 2) ≠ 0)]
    exact ⟨q.2, Metric.mem_ball_self (by positivity)⟩
  have huniqBc : UniqueDiffOn ℝ Bc :=
    uniqueDiffOn_convex (convex_closedBall q.2 (r / 2)) hBc_int_ne
  have hqBc : q.2 ∈ Bc := Metric.mem_closedBall_self (by positivity)
  have hqmemBc : q ∈ Set.Icc (0 : ℝ) T ×ˢ Bc := ⟨hqt, hqBc⟩
  obtain ⟨v0, hv0_sum, hv0_bd⟩ :=
    eigenChartIncrementMode_iteratedFDerivWithin_summable_majorant
      (I := I) (M := M) (T := T) g hT φ hφ_smooth hmodemass α i' j'
      hBc_compact huniqBc hBc_sub 0
  have hsummable : Summable (fun i =>
      eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q) := by
    refine Summable.of_norm_bounded hv0_sum (fun i => ?_)
    have hb := hv0_bd i q hqmemBc
    rwa [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      (LinearIsometryEquiv.norm_map _ _)] at hb
  have hhasSum : HasSum
      (fun i => eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)
      (∑' i, eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q) :=
    hsummable.hasSum
  have htend_tsum : Filter.Tendsto
      (fun n => ∑ i ∈ eigenIdxFinset (I := I) (M := M) g n,
          eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)
      Filter.atTop
      (𝓝 (∑' i, eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)) :=
    hhasSum.comp (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g)
  exact tendsto_nhds_unique htend_lhs htend_tsum

theorem realizedChartGramIncrement_euclidean_contDiffOn
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (T_rep : ℝ → SmoothCcTensor g 0 2)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcoeff : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2),
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (T_rep t)) i = φ i t)
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (i' j' : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        ccTensorBilinSymm (I := I) g (T_rep q.1) ((extChartAt I α).symm q.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  set Ω : Set E := interior (extChartAt I α).target with hΩ_def
  have hΩ_open : IsOpen Ω := isOpen_interior
  refine contDiffOn_of_locally_contDiffOn ?_
  rintro ⟨t₀, y₀⟩ hmem
  obtain ⟨_ht₀, hy₀⟩ := hmem
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀
  refine ⟨Set.univ ×ˢ Metric.ball y₀ (r / 2), isOpen_univ.prod Metric.isOpen_ball,
    ⟨Set.mem_univ t₀, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  set B : Set E := Metric.ball y₀ (r / 2) with hB_def
  set Bc : Set E := Metric.closedBall y₀ (r / 2) with hBc_def
  have hball_le : B ⊆ Bc := Metric.ball_subset_closedBall
  have hBc_sub : Bc ⊆ Ω := by
    intro x hx
    rw [hBc_def, Metric.mem_closedBall] at hx
    exact hball_sub (by rw [Metric.mem_ball]; linarith)
  have hB_sub : B ⊆ Ω := hball_le.trans hBc_sub
  have hBc_compact : IsCompact Bc := isCompact_closedBall y₀ (r / 2)
  have hslab_inter :
      (Set.Icc (0 : ℝ) T ×ˢ Ω) ∩ (Set.univ ×ˢ B) = Set.Icc (0 : ℝ) T ×ˢ B := by
    rw [Set.prod_inter_prod, Set.inter_univ, Set.inter_eq_right.mpr hB_sub]
  rw [hslab_inter]
  have hBc_int_ne : (interior Bc).Nonempty := by
    rw [hBc_def, interior_closedBall y₀ (by positivity : (r / 2) ≠ 0)]
    exact ⟨y₀, Metric.mem_ball_self (by positivity)⟩
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) T ×ˢ Bc) :=
    (convex_Icc (0 : ℝ) T).prod (convex_closedBall y₀ (r / 2))
  have huniqBc : UniqueDiffOn ℝ Bc :=
    uniqueDiffOn_convex (convex_closedBall y₀ (r / 2)) hBc_int_ne
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T ×ˢ Bc) :=
    (uniqueDiffOn_Icc hT).prod huniqBc
  have hmajorant :=
    eigenChartIncrementMode_iteratedFDerivWithin_summable_majorant
      (I := I) (M := M) (T := T) g hT φ hφ_smooth hmodemass α i' j' hBc_compact huniqBc hBc_sub
  classical
  set v : ℕ → TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun k => Classical.choose (hmajorant k) with hv_def
  have hv_spec : ∀ k, Summable (v k) ∧
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2) (q : ℝ × E),
        q ∈ Set.Icc (0 : ℝ) T ×ˢ Bc →
        ‖iteratedFDerivWithin ℝ k (eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i)
            (Set.Icc (0 : ℝ) T ×ˢ Bc) q‖ ≤ v k i :=
    fun k => Classical.choose_spec (hmajorant k)
  have htsum_Bc : ContDiffOn ℝ ∞
      (fun q : ℝ × E => ∑' i, eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)
      (Set.Icc (0 : ℝ) T ×ˢ Bc) := by
    refine DifferentialGeometry.Analysis.contDiffOn_tsum (v := v) (x₀ := (0, y₀))
      huniq hconv
      (fun i => (eigenChartIncrementMode_contDiffOn (I := I) (M := M) (T := T)
        g φ hφ_smooth α i' j' i).mono (Set.prod_mono (le_refl _) hBc_sub))
      (fun k _hk => (hv_spec k).1)
      (fun k i q hq _hk => (hv_spec k).2 i q hq)
      ⟨left_mem_Icc.mpr hT.le, Metric.mem_closedBall_self (by positivity)⟩
  have htsum : ContDiffOn ℝ ∞
      (fun q : ℝ × E => ∑' i, eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i q)
      (Set.Icc (0 : ℝ) T ×ˢ B) :=
    htsum_Bc.mono (Set.prod_mono (le_refl _) hball_le)
  refine htsum.congr ?_
  intro q hq
  have hq' : q ∈ Set.Icc (0 : ℝ) T ×ˢ Ω := ⟨hq.1, hB_sub hq.2⟩
  exact realizedChartGramIncrement_eigenSeries_eq (I := I) (M := M) (T := T)
    g hT T_rep φ hφ_smooth hcoeff hmodemass α i' j' q hq'

private theorem realizedChartGramIncrement_alongChart_contMDiffOn
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (T_rep : ℝ → SmoothCcTensor g 0 2)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcoeff : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2),
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (T_rep t)) i = φ i t)
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (i' j' : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M =>
        ccTensorBilinSymm (I := I) g (T_rep q.1) q.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' q.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' q.2))
      (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  set G : ℝ × E → ℝ :=
    fun q : ℝ × E =>
      ccTensorBilinSymm (I := I) g (T_rep q.1) ((extChartAt I α).symm q.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2)) with hG_def
  have hGEuclid : ContDiffOn ℝ ∞ G
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    realizedChartGramIncrement_euclidean_contDiffOn
      (I := I) (M := M) g hT T_rep φ hφ_smooth hcoeff hmodemass α i' j'
  set f : ℝ × M → ℝ × E := fun q : ℝ × M => (q.1, extChartAt I α q.2) with hf_def
  have hf_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ f
      (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).comp contMDiffOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    rw [Integral.Measure.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hx
    exact hx
  have hmaps : Set.MapsTo f
      (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    rw [Integral.Measure.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hx
    have hx' : x ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
    have hmem : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hx'
    rwa [(isOpen_extChartAt_target (I := I) α).interior_eq]
  have heq : Set.EqOn
      (fun q : ℝ × M =>
        ccTensorBilinSymm (I := I) g (T_rep q.1) q.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i' q.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j' q.2))
      (G ∘ f)
      (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    rw [Integral.Measure.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hx
    have hx' : x ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
    simp only [Function.comp, hG_def, hf_def]
    rw [(extChartAt I α).left_inv hx']
  intro q hq
  refine (ContMDiffWithinAt.congr ?_ (fun y hy => heq hy) (heq hq))
  have hGf : ContDiffWithinAt ℝ ∞ G
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) (f q) :=
    hGEuclid.contDiffWithinAt (hmaps hq)
  exact hGf.comp_contMDiffWithinAt (hf_smooth q hq) hmaps

theorem jointChartGramSmooth_of_spectralSmooth_timeSmooth
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (T_rep : ℝ → SmoothCcTensor g 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : ∀ t : ℝ, metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (T_rep t)) δ)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcoeff : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2),
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 2) (T_rep t)) i = φ i t)
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i) :
    JointChartGramSmooth (I := I) T
      (fun t : ℝ => tensorSectionRealizeMetric (I := I) g (T_rep t) hδ_lt (hδ t)) := by
  intro α i j
  have hincrement := realizedChartGramIncrement_alongChart_contMDiffOn
    (I := I) (M := M) g hT T_rep φ hφ_smooth hcoeff hmodemass α i j
  have hbg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α p.2 i j)
      (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    have hbase := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α i j
    have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => p.2)
        (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      contMDiffOn_snd
    have hmaps : Set.MapsTo (fun p : ℝ × M => p.2)
        (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
        (trivializationAt E (TangentSpace I) α).baseSet :=
      fun p hp => hp.2
    exact hbase.comp hsnd hmaps
  refine (hbg.add hincrement).congr ?_
  rintro ⟨t, x⟩ _
  change DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
      (tensorSectionRealizeMetric (I := I) g (T_rep t) hδ_lt (hδ t)) α x i j =
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j +
      ccTensorBilinSymm (I := I) g (T_rep t) x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
    tensorSectionRealizeMetric_inner]

section FiniteOrderEigenSeries

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth
  tensorChartComponentRaw tensorChartComponentRaw_add tensorChartComponentRaw_smul
  tensorChartComponentProjection tensorChartBasisElement
  toEuclidean_extChartAt_mem_chartTargetEuclid)

private local instance tensorRSModel02NormedAddCommGroup_local :
    NormedAddCommGroup (Tensor0SBundle.TensorRSModel 0 2 ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup 0 2

private local instance tensorRSModel02NormedSpace_local :
    NormedSpace ℝ (Tensor0SBundle.TensorRSModel 0 2 ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace 0 2

def eigenRawIncrementMode
    (g : SmoothRiemannianMetric I M)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (α : M) (Jdx : Fin 2 → Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) : ℝ × E → ℝ :=
  fun q : ℝ × E =>
    φ i q.1 * tensorChartComponentOnModel (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx q.2

omit [BoundarylessManifold I M] in
lemma eigenRawIncrementMode_contDiffOn_ofOrder
    (g : SmoothRiemannianMetric I M) {T : ℝ} (kk : ℕ)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ (kk : ℕ) (φ i))
    (α : M) (Jdx : Fin 2 → Fin (Module.finrank ℝ E))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    ContDiffOn ℝ (kk : ℕ) (eigenRawIncrementMode (I := I) (M := M) g φ α Jdx i)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  have htime : ContDiffOn ℝ (kk : ℕ) (fun q : ℝ × E => φ i q.1)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
  have hspace : ContDiffOn ℝ (kk : ℕ)
      (fun q : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    ((rawCompOnE_contDiffOn (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx).of_le
      (by exact_mod_cast le_top)).comp contDiffOn_snd (Set.mapsTo_snd_prod)
  exact htime.mul hspace

theorem eigenRawIncrementMode_iteratedFDerivWithin_summable_majorant_ofOrder
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (kk : ℕ)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ (kk : ℕ) (φ i))
    (hmodemass : ∀ (j : ℕ), j ≤ kk → ∀ (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv j (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (Jdx : Fin 2 → Fin (Module.finrank ℝ E))
    {B : Set E} (hB_compact : IsCompact B) (hB_uniq : UniqueDiffOn ℝ B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∀ n : ℕ, n ≤ kk →
      ∃ v : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable v ∧
        ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2) (q : ℝ × E),
          q ∈ Set.Icc (0 : ℝ) T ×ˢ B →
          ‖iteratedFDerivWithin ℝ n (eigenRawIncrementMode (I := I) (M := M) g φ α Jdx i)
              (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤ v i := by
  classical
  intro n hn
  set O : Set E := interior (extChartAt I α).target with hO_def
  set s : Set (ℝ × E) := Set.Icc (0 : ℝ) T ×ˢ B with hs_def
  have hUD : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hT).prod hB_uniq
  obtain ⟨Csp, pSp, hCsp_nn, hCsp⟩ :=
    exists_rawCompOnE_eigen_jet_le_lambda_pow (I := I) (M := M) g α Jdx n hB_compact hB
  set sW : ℕ := weylSobolevExp (E := E) + 1 with hsW_def
  have hsW_gt : ((weylSobolevExp (E := E) : ℕ) : ℝ) < (sW : ℝ) := by
    rw [hsW_def]; push_cast; linarith
  set σ0 : ℝ := 2 * ((pSp : ℝ) + (sW : ℝ)) with hσ0_def
  have hσ0_nn : (0 : ℝ) ≤ σ0 := by rw [hσ0_def]; positivity
  have htime : ∀ a : ℕ, ∃ Cm : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ,
      a ≤ kk → Summable Cm ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ0 * (iteratedDeriv a (φ i) t) ^ 2 ≤ Cm i := by
    intro a
    by_cases ha : a ≤ kk
    · obtain ⟨Cm, h1, h2⟩ := hmodemass a ha σ0 hσ0_nn
      exact ⟨Cm, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose Cmf hCmf using htime
  have hbase_pos : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
      (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := fun i => by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have hCm_nn : ∀ (a : ℕ), a ≤ kk →
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), 0 ≤ Cmf a i := by
    intro a ha i
    have h := (hCmf a ha).2 i 0 (Set.left_mem_Icc.mpr hT.le)
    have hw := tensorSobolevWeight_pos (I := I) (M := M) i σ0
    nlinarith [sq_nonneg (iteratedDeriv a (φ i) 0), hw.le, h]
  have htime_pt : ∀ (j : ℕ), j ≤ kk →
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      |iteratedDeriv j (φ i) t| ≤
        Real.sqrt (Cmf j i) *
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ))) := by
    intro j hj i t ht
    exact abs_le_sqrt_of_weight_sq_le (I := I) (M := M) g i ((pSp : ℝ) + (sW : ℝ))
      (by rw [← hσ0_def]; exact (hCmf j hj).2 i t ht)
  set Kconst : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
    (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n *
    Csp with hKconst_def
  have hKconst_nn : 0 ≤ Kconst := by rw [hKconst_def]; positivity
  set wfun : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun i => tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) with hwfun_def
  have hwfun_nn : ∀ i, 0 ≤ wfun i := fun i => by
    rw [hwfun_def]; exact (tensorSobolevWeight_nonneg (I := I) (M := M) i _)
  have hsqrt_summable : ∀ j : ℕ, j ≤ kk →
      Summable (fun i => Real.sqrt (Cmf j i) * wfun i) := by
    intro j hj
    exact summable_sqrt_mul_weight_neg (I := I) (M := M) g (Cmf j) (hCmf j hj).1
      (hCm_nn j hj) hsW_gt
  set termf : ℕ → TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun a i => Kconst * ((∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i)
    with htermf_def
  have htermf_summable : ∀ a : ℕ, a ≤ kk → Summable (termf a) := by
    intro a ha
    refine Summable.mul_left Kconst ?_
    have heq : (fun i => (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i) =
        (fun i => ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) * wfun i) := by
      funext i; rw [Finset.sum_mul]
    rw [heq]
    exact summable_sum (fun j hj => hsqrt_summable j
      (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ha))
  refine ⟨fun i => ∑ a ∈ Finset.range (n + 1), termf a i, ?_, ?_⟩
  · exact summable_sum (fun a ha => htermf_summable a
      (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hn))
  · intro i q hq
    have hqt : q.1 ∈ Set.Icc (0 : ℝ) T := hq.1
    have hqB : q.2 ∈ B := hq.2
    have hbase_nn : (0 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
      (hbase_pos i).le
    have hcd_fst : ContDiffOn ℝ (kk : ℕ) (fun p : ℝ × E => φ i p.1) s :=
      ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
    have hcd_snd : ContDiffOn ℝ (kk : ℕ)
        (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) s := by
      refine (((rawCompOnE_contDiffOn (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx).of_le
        (by exact_mod_cast le_top)).comp contDiffOn_snd ?_)
      intro p hp; exact hB hp.2
    have heqmode : eigenRawIncrementMode (I := I) (M := M) g φ α Jdx i =
        (fun p : ℝ × E => φ i p.1) *
          (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) := by
      funext p; rw [eigenRawIncrementMode]; rfl
    rw [heqmode]
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ)
      (f := fun p : ℝ × E => φ i p.1)
      (g := fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2)
      hcd_fst hcd_snd hUD (x := q) hq (n := n) (by exact_mod_cast hn)
    refine le_trans hleib ?_
    change _ ≤ ∑ a ∈ Finset.range (n + 1), termf a i
    refine Finset.sum_le_sum (fun a ha => ?_)
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hak : a ≤ kk := le_trans han hn
    set Cφa : ℝ := (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) *
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ)))
      with hCφa_def
    have hCφa_nn : 0 ≤ Cφa := by
      rw [hCφa_def]
      exact mul_nonneg (Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _))
        (Real.rpow_nonneg hbase_nn _)
    have hfst_bnd := norm_iteratedFDerivWithin_compFst_le_ofOrder
      kk (φ i) (hφ_smooth i) hUD hT a hak q hq Cφa
      (fun jj hjj => by
        rw [Real.norm_eq_abs]
        refine le_trans (htime_pt jj (le_trans hjj hak) i q.1 hqt) ?_
        rw [hCφa_def]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_nn _)
        refine Finset.single_le_sum (f := fun j => Real.sqrt (Cmf j i))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hsnd_bnd := norm_iteratedFDerivWithin_compSnd_le
      (tensorChartComponentOnModel (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx) isOpen_interior
      (rawCompOnE_contDiffOn (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx) hB hUD (n - a) q hq
      (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)
      (fun jj hjj => hCsp jj (by omega) i q.2 hqB)
    have hgn_nn : (0:ℝ) ≤ ‖iteratedFDerivWithin ℝ (n - a)
        (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) s q‖ := norm_nonneg _
    have hchoose_nn : (0:ℝ) ≤ (n.choose a : ℝ) := by positivity
    have hprod : ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
          ‖iteratedFDerivWithin ℝ (n - a)
            (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
              (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) s q‖ ≤
        ((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
          (((n - a).factorial : ℝ) *
            (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
            (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a)) := by
      refine mul_le_mul hfst_bnd hsnd_bnd hgn_nn ?_
      positivity
    calc (n.choose a : ℝ) * ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (n - a)
              (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
                (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) s q‖
        = (n.choose a : ℝ) * (‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (n - a)
              (fun p : ℝ × E => tensorChartComponentOnModel (I := I) (M := M) g
                (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx p.2) s q‖) := by ring
      _ ≤ (n.choose a : ℝ) *
            (((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
            (((n - a).factorial : ℝ) *
              (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a))) :=
          mul_le_mul_of_nonneg_left hprod hchoose_nn
      _ ≤ termf a i := by
          simp only [htermf_def, hCφa_def, hKconst_def, hwfun_def]
          have hcollapse :
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ))) *
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp =
              tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) := by
            unfold tensorSobolevWeight
            rw [← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) pSp,
              ← Real.rpow_add (hbase_pos i)]
            congr 1; ring
          set Ssqrt : ℝ := ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) with hSs_def
          have hSs_nn : 0 ≤ Ssqrt := Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
          have hbinom : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
            calc (n.choose a : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
                  exact_mod_cast Nat.choose_le_two_pow n a
              _ = (2:ℝ) ^ n := by push_cast; ring
          have hfa : (a.factorial : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le han
          have hfka : ((n-a).factorial : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hfst_pow : (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a ≤
              (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n :=
            pow_le_pow_right₀
              (by linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ E)]) han
          have hsnd_pow : (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a) ≤
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n :=
            pow_le_pow_right₀
              (by linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ E)]) (by omega)
          have hlhs_eq : (n.choose a : ℝ) * (((a.factorial : ℝ) *
                (Ssqrt *
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    (-((pSp : ℝ) + (sW : ℝ)))) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
              (((n - a).factorial : ℝ) *
                (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a))) =
              ((n.choose a : ℝ) * (a.factorial : ℝ) * ((n-a).factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a) * Csp) *
              (Ssqrt *
                ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    (-((pSp : ℝ) + (sW : ℝ))) *
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)) := by ring
          rw [hlhs_eq, hcollapse]
          have hrhs_eq : (2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n * Csp *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) =
              ((2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n * Csp) *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) := by ring
          rw [hrhs_eq]
          refine mul_le_mul ?_ (le_refl _) ?_ (by positivity)
          · have hfst_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) := by positivity
            have hsnd_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) := by positivity
            gcongr
          · exact mul_nonneg hSs_nn (tensorSobolevWeight_nonneg (I := I) (M := M) i _)

lemma exists_rawComponentRaw_eigen_pointwise_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
        |tensorChartComponentRaw (I := I) (M := M) g 0 2
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![] Jdx x| ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  have hx' : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]; exact hx
  set y : E := extChartAt I α x with hy_def
  have hy_int : y ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact (extChartAt I α).map_source hx'
  obtain ⟨C, p, hC_nn, hC⟩ := exists_rawCompOnE_eigen_jet_le_lambda_pow (I := I) (M := M)
    g α Jdx 0 isCompact_singleton (Set.singleton_subset_iff.mpr hy_int)
  refine ⟨C, p, hC_nn, fun i => ?_⟩
  have h0 := hC 0 le_rfl i y (Set.mem_singleton y)
  rw [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.norm_map] at h0
  have heq : tensorChartComponentOnModel (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx y =
      tensorChartComponentRaw (I := I) (M := M) g 0 2
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![] Jdx
        ((extChartAt I α).symm y) := rfl
  have hxy : (extChartAt I α).symm y = x := (extChartAt I α).left_inv hx'
  rw [heq, hxy, Real.norm_eq_abs] at h0
  exact h0

omit [BoundarylessManifold I M] in
lemma tensorChartComponentRaw_finiteEigenCombo
    (g : SmoothRiemannianMetric I M)
    (F : Finset (TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (α : M)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (x : M) :
    tensorChartComponentRaw (I := I) (M := M) g 0 2
        (finiteEigenCombo (I := I) (M := M) g F c) α Idx Jdx x =
      ∑ i ∈ F, c i * tensorChartComponentRaw (I := I) (M := M) g 0 2
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Idx Jdx x := by
  classical
  rw [finiteEigenCombo_eq]
  induction F using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : SmoothCcTensor g 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g 0 2) := by
        rw [zero_smul]
      rw [h0, tensorChartComponentRaw_smul (I := I) (M := M)]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        tensorChartComponentRaw_add (I := I) (M := M),
        tensorChartComponentRaw_smul (I := I) (M := M), ih]
      simp [smul_eq_mul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma pdIter_rawCompOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (L : List E) :
    ContDiffOn ℝ ∞
      (DifferentialGeometry.Analysis.iteratedDirDeriv L
        (tensorChartComponentOnModel (I := I) (M := M) g S α Jdx))
      (interior (extChartAt I α).target) :=
  DifferentialGeometry.Analysis.pdIter_contDiffOn isOpen_interior
    (rawCompOnE_contDiffOn (I := I) (M := M) g S α Jdx) L

lemma exists_pdIter_rawCompOnE_eigen_jet_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ) (L : List E)
    {B : Set E} (hB_compact : IsCompact B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ (m' : ℕ), m' ≤ m → ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m'
            (DifferentialGeometry.Analysis.iteratedDirDeriv L
              (tensorChartComponentOnModel (I := I) (M := M) g
              (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx))
            (interior (extChartAt I α).target) y‖ ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  obtain ⟨C, p, hC_nn, hC⟩ := exists_rawCompOnE_eigen_jet_le_lambda_pow (I := I) (M := M)
    g α Jdx (m + L.length) hB_compact hB
  set Cnorm : ℝ := (L.map (fun v => ‖v‖)).prod with hCnorm_def
  have hCnorm_nn : 0 ≤ Cnorm := List.prod_nonneg (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨w, _, hw⟩ := ha
    rw [← hw]; exact norm_nonneg w)
  refine ⟨Cnorm * C, p, by positivity, fun m' hm' i y hy => ?_⟩
  have h1 := DifferentialGeometry.Analysis.norm_iteratedFDerivWithin_pdIter_le
    isOpen_interior (rawCompOnE_contDiffOn (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx) L (hB hy) m'
  have h2 := hC (m' + L.length) (by omega) i y hy
  calc ‖iteratedFDerivWithin ℝ m'
        (DifferentialGeometry.Analysis.iteratedDirDeriv L
          (tensorChartComponentOnModel (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx))
        (interior (extChartAt I α).target) y‖
      ≤ Cnorm * ‖iteratedFDerivWithin ℝ (m' + L.length)
          (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
          (interior (extChartAt I α).target) y‖ := h1
    _ ≤ Cnorm * (C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p) :=
        mul_le_mul_of_nonneg_left h2 hCnorm_nn
    _ = Cnorm * C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by ring

omit [BoundarylessManifold I M] in
theorem eigenTimeSpatialProductMode_iteratedFDerivWithin_summable_majorant_ofOrder
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (kk : ℕ)
    (φ : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ (kk : ℕ) (φ i))
    (hmodemass : ∀ (j : ℕ), j ≤ kk → ∀ (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv j (φ i) t) ^ 2 ≤ Cmaj i)
    (ψ : TensorEigenIdx (I := I) (M := M) g 0 2 → E → ℝ)
    {O : Set E} (hO_open : IsOpen O)
    (hψ_smooth : ∀ i, ContDiffOn ℝ ∞ (ψ i) O)
    {B : Set E} (hB_uniq : UniqueDiffOn ℝ B) (hBO : B ⊆ O)
    (Csp : ℝ) (pSp : ℕ) (hCsp_nn : 0 ≤ Csp)
    (hCsp : ∀ (n : ℕ), n ≤ kk → ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2),
      ∀ y ∈ B, ‖iteratedFDerivWithin ℝ n (ψ i) O y‖ ≤
        Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) :
    ∀ n : ℕ, n ≤ kk →
      ∃ v : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable v ∧
        ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2) (q : ℝ × E),
          q ∈ Set.Icc (0 : ℝ) T ×ˢ B →
          ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E => φ i p.1 * ψ i p.2)
              (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤ v i := by
  classical
  intro n hn
  set s : Set (ℝ × E) := Set.Icc (0 : ℝ) T ×ˢ B with hs_def
  have hUD : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hT).prod hB_uniq
  set sW : ℕ := weylSobolevExp (E := E) + 1 with hsW_def
  have hsW_gt : ((weylSobolevExp (E := E) : ℕ) : ℝ) < (sW : ℝ) := by
    rw [hsW_def]; push_cast; linarith
  set σ0 : ℝ := 2 * ((pSp : ℝ) + (sW : ℝ)) with hσ0_def
  have hσ0_nn : (0 : ℝ) ≤ σ0 := by rw [hσ0_def]; positivity
  have htime : ∀ a : ℕ, ∃ Cm : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ,
      a ≤ kk → Summable Cm ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ0 * (iteratedDeriv a (φ i) t) ^ 2 ≤ Cm i := by
    intro a
    by_cases ha : a ≤ kk
    · obtain ⟨Cm, h1, h2⟩ := hmodemass a ha σ0 hσ0_nn
      exact ⟨Cm, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose Cmf hCmf using htime
  have hbase_pos : ∀ i : TensorEigenIdx (I := I) (M := M) g 0 2,
      (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := fun i => by
    have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
  have hCm_nn : ∀ (a : ℕ), a ≤ kk →
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), 0 ≤ Cmf a i := by
    intro a ha i
    have h := (hCmf a ha).2 i 0 (Set.left_mem_Icc.mpr hT.le)
    have hw := tensorSobolevWeight_pos (I := I) (M := M) i σ0
    nlinarith [sq_nonneg (iteratedDeriv a (φ i) 0), hw.le, h]
  have htime_pt : ∀ (j : ℕ), j ≤ kk →
      ∀ (i : TensorEigenIdx (I := I) (M := M) g 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      |iteratedDeriv j (φ i) t| ≤
        Real.sqrt (Cmf j i) *
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ))) := by
    intro j hj i t ht
    exact abs_le_sqrt_of_weight_sq_le (I := I) (M := M) g i ((pSp : ℝ) + (sW : ℝ))
      (by rw [← hσ0_def]; exact (hCmf j hj).2 i t ht)
  set Kconst : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
    (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n * (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n *
    Csp with hKconst_def
  have hKconst_nn : 0 ≤ Kconst := by rw [hKconst_def]; positivity
  set wfun : TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun i => tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) with hwfun_def
  have hwfun_nn : ∀ i, 0 ≤ wfun i := fun i => by
    rw [hwfun_def]; exact (tensorSobolevWeight_nonneg (I := I) (M := M) i _)
  have hsqrt_summable : ∀ j : ℕ, j ≤ kk →
      Summable (fun i => Real.sqrt (Cmf j i) * wfun i) := by
    intro j hj
    exact summable_sqrt_mul_weight_neg (I := I) (M := M) g (Cmf j) (hCmf j hj).1
      (hCm_nn j hj) hsW_gt
  set termf : ℕ → TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun a i => Kconst * ((∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i)
    with htermf_def
  have htermf_summable : ∀ a : ℕ, a ≤ kk → Summable (termf a) := by
    intro a ha
    refine Summable.mul_left Kconst ?_
    have heq : (fun i => (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i) =
        (fun i => ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) * wfun i) := by
      funext i; rw [Finset.sum_mul]
    rw [heq]
    exact summable_sum (fun j hj => hsqrt_summable j
      (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ha))
  refine ⟨fun i => ∑ a ∈ Finset.range (n + 1), termf a i, ?_, ?_⟩
  · exact summable_sum (fun a ha => htermf_summable a
      (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hn))
  · intro i q hq
    have hqt : q.1 ∈ Set.Icc (0 : ℝ) T := hq.1
    have hqB : q.2 ∈ B := hq.2
    have hbase_nn : (0 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
      (hbase_pos i).le
    have hcd_fst : ContDiffOn ℝ (kk : ℕ) (fun p : ℝ × E => φ i p.1) s :=
      ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
    have hcd_snd : ContDiffOn ℝ (kk : ℕ) (fun p : ℝ × E => ψ i p.2) s := by
      refine ((hψ_smooth i).of_le (by exact_mod_cast le_top)).comp contDiffOn_snd ?_
      intro p hp; exact hBO hp.2
    have heqmode : (fun p : ℝ × E => φ i p.1 * ψ i p.2) =
        (fun p : ℝ × E => φ i p.1) * (fun p : ℝ × E => ψ i p.2) := rfl
    rw [heqmode]
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ)
      (f := fun p : ℝ × E => φ i p.1)
      (g := fun p : ℝ × E => ψ i p.2)
      hcd_fst hcd_snd hUD (x := q) hq (n := n) (by exact_mod_cast hn)
    refine le_trans hleib ?_
    change _ ≤ ∑ a ∈ Finset.range (n + 1), termf a i
    refine Finset.sum_le_sum (fun a ha => ?_)
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hak : a ≤ kk := le_trans han hn
    set Cφa : ℝ := (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) *
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ)))
      with hCφa_def
    have hCφa_nn : 0 ≤ Cφa := by
      rw [hCφa_def]
      exact mul_nonneg (Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _))
        (Real.rpow_nonneg hbase_nn _)
    have hfst_bnd := norm_iteratedFDerivWithin_compFst_le_ofOrder
      kk (φ i) (hφ_smooth i) hUD hT a hak q hq Cφa
      (fun jj hjj => by
        rw [Real.norm_eq_abs]
        refine le_trans (htime_pt jj (le_trans hjj hak) i q.1 hqt) ?_
        rw [hCφa_def]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_nn _)
        refine Finset.single_le_sum (f := fun j => Real.sqrt (Cmf j i))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hsnd_bnd := norm_iteratedFDerivWithin_compSnd_le
      (ψ i) hO_open (hψ_smooth i) hBO hUD (n - a) q hq
      (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)
      (fun jj hjj => hCsp jj (by omega) i q.2 hqB)
    have hgn_nn : (0:ℝ) ≤ ‖iteratedFDerivWithin ℝ (n - a)
        (fun p : ℝ × E => ψ i p.2) s q‖ := norm_nonneg _
    have hchoose_nn : (0:ℝ) ≤ (n.choose a : ℝ) := by positivity
    have hprod : ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
          ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × E => ψ i p.2) s q‖ ≤
        ((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
          (((n - a).factorial : ℝ) *
            (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
            (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a)) := by
      refine mul_le_mul hfst_bnd hsnd_bnd hgn_nn ?_
      positivity
    calc (n.choose a : ℝ) * ‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × E => ψ i p.2) s q‖
        = (n.choose a : ℝ) * (‖iteratedFDerivWithin ℝ a (fun p : ℝ × E => φ i p.1) s q‖ *
            ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × E => ψ i p.2) s q‖) := by ring
      _ ≤ (n.choose a : ℝ) *
            (((a.factorial : ℝ) * Cφa * (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
            (((n - a).factorial : ℝ) *
              (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a))) :=
          mul_le_mul_of_nonneg_left hprod hchoose_nn
      _ ≤ termf a i := by
          simp only [htermf_def, hCφa_def, hKconst_def, hwfun_def]
          have hcollapse :
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((pSp : ℝ) + (sW : ℝ))) *
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp =
              tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ)) := by
            unfold tensorSobolevWeight
            rw [← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) pSp,
              ← Real.rpow_add (hbase_pos i)]
            congr 1; ring
          set Ssqrt : ℝ := ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) with hSs_def
          have hSs_nn : 0 ≤ Ssqrt := Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
          have hbinom : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
            calc (n.choose a : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
                  exact_mod_cast Nat.choose_le_two_pow n a
              _ = (2:ℝ) ^ n := by push_cast; ring
          have hfa : (a.factorial : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le han
          have hfka : ((n-a).factorial : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hfst_pow : (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a ≤
              (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n :=
            pow_le_pow_right₀
              (by linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ E)]) han
          have hsnd_pow : (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a) ≤
              (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n :=
            pow_le_pow_right₀
              (by linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ E)]) (by omega)
          have hlhs_eq : (n.choose a : ℝ) * (((a.factorial : ℝ) *
                (Ssqrt *
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    (-((pSp : ℝ) + (sW : ℝ)))) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a) *
              (((n - a).factorial : ℝ) *
                (Csp * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp) *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a))) =
              ((n.choose a : ℝ) * (a.factorial : ℝ) * ((n-a).factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ a *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ (n - a) * Csp) *
              (Ssqrt *
                ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    (-((pSp : ℝ) + (sW : ℝ))) *
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ pSp)) := by ring
          rw [hlhs_eq, hcollapse]
          have hrhs_eq : (2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n * Csp *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) =
              ((2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
                (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) ^ n *
                (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) ^ n * Csp) *
              (Ssqrt * tensorSobolevWeight (I := I) (M := M) i (-(sW : ℝ))) := by ring
          rw [hrhs_eq]
          refine mul_le_mul ?_ (le_refl _) ?_ (by positivity)
          · have hfst_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.fst ℝ ℝ E‖ + 1) := by positivity
            have hsnd_nn : (0:ℝ) ≤ (‖ContinuousLinearMap.snd ℝ ℝ E‖ + 1) := by positivity
            gcongr
          · exact mul_nonneg hSs_nn (tensorSobolevWeight_nonneg (I := I) (M := M) i _)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma chartGramOnE_realize_eq_add_half_rawCompOnE
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g S) δ)
    (α : M) (a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
        (tensorSectionRealizeMetric (I := I) g S hδ_lt hδ) α a b y =
      DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g α a b y +
        (1 / 2 : ℝ) * (tensorChartComponentOnModel (I := I) (M := M) g S α ![a, b] y +
          tensorChartComponentOnModel (I := I) (M := M) g S α ![b, a] y) := by
  classical
  have hy_t : y ∈ (extChartAt I α).target := interior_subset hy
  have hp_source : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    have := (extChartAt I α).map_target hy_t
    rwa [extChartAt_source] at this
  rw [DifferentialGeometry.Geometry.Operator.chartGramOnE_def,
    DifferentialGeometry.Geometry.Operator.chartGramOnE_def,
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, tensorSectionRealizeMetric_inner]
  have hhalf := ccTensorBilinSymm_eq_half_rawComponent (I := I) (M := M) g S α a b hp_source
  rw [hhalf]
  rfl

end FiniteOrderEigenSeries

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/SpectralEigenSeriesJointGram/JointSmoothness.lean ======
