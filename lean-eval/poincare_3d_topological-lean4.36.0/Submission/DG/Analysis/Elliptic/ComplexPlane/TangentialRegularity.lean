-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Smoothness/Closure.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HalfDiskRegularity.lean, DifferentialGeometry/Analysis/Schauder/Holder/Extension.lean, DifferentialGeometry/Analysis/Schauder/Holder/DerivativeExtension.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/DerivativeRecovery.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/TangentialRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Submission.DG.Analysis.Elliptic.ComplexPlane.BoundaryRegularity
import Submission.DG.Analysis.Elliptic.ComplexPlane.Gradient
import Submission.DG.Analysis.Schauder.Holder.CompactRegularity
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.Cauchy
import Submission.DG.Analysis.InnerProductSpace.Laplacian
import Submission.DG.Analysis.Schauder.Holder.Multilinear
import Submission.DG.Analysis.Schauder.Holder.Basic
import Submission.DG.Analysis.Schauder.Holder.HigherOrderComposition
import Submission.DG.Analysis.Complex.BoundaryTrace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Smoothness/Closure.lean ======
section


noncomputable section
open Set Filter Metric
open scoped Topology ContDiff

theorem HasFTaylorSeriesUpToOn.closure_of_continuousOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} {s : Set E}
    (hp : HasFTaylorSeriesUpToOn n f p s) (hs : Convex ℝ s) (ho : IsOpen s)
    (hf : ContinuousOn f (closure s))
    (hc : ∀ k : ℕ, k ≤ n → ContinuousOn (fun x => p x k) (closure s)) :
    HasFTaylorSeriesUpToOn n f p (closure s) := by
  refine ⟨?_, ?_, hc⟩
  · exact (show EqOn (fun x => (p x 0).curry0) f s from hp.zero_eq).of_subset_closure
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
        (hc 0 (by simp))) hf subset_closure Subset.rfl
  · intro k hk x hx
    have hk1 : ((k + 1 : ℕ) : ℕ∞ω) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hk
    have hd (y : E) (hy : y ∈ s) :
        HasFDerivAt (fun z => p z k) (p y (k + 1)).curryLeft y :=
      (hp.fderivWithin k hk y hy).hasFDerivAt (ho.mem_nhds hy)
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hs ho
      (fun y hy => (hc k hk.le y hy).mono subset_closure)
    have ht : Tendsto (fun y => (p y (k + 1)).curryLeft) (𝓝[s] x)
        (𝓝 ((p x (k + 1)).curryLeft)) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).continuous.tendsto _ |>.comp
        ((hc (k + 1) hk1 x hx).mono subset_closure)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm

namespace DifferentialGeometry.Analysis

theorem contDiffOn_closure_of_continuousOn_jets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} {s : Set E}
    (hs : Convex ℝ s) (ho : IsOpen s) (hf : ContDiffOn ℝ n f s)
    (hfc : ContinuousOn f (closure s))
    (hc : ∀ k : ℕ, k ≤ n → ContinuousOn (fun x => p x k) (closure s))
    (he : ∀ k : ℕ, k ≤ n → EqOn (fun x => p x k) (iteratedFDeriv ℝ k f) s) :
    ContDiffOn ℝ n f (closure s) ∧
      ∀ k : ℕ, k ≤ n → EqOn (fun x => p x k) (iteratedFDerivWithin ℝ k f (closure s)) (closure s) := by
  have hp : HasFTaylorSeriesUpToOn n f p s := by
    apply (hf.ftaylorSeriesWithin ho.uniqueDiffOn).congr_series
    intro k hk x hx
    rw [he k (by exact_mod_cast hk) hx]
    exact iteratedFDerivWithin_of_isOpen k ho hx
  have hpc := hp.closure_of_continuousOn hs ho hfc (fun k hk => hc k (by exact_mod_cast hk))
  refine ⟨hpc.contDiffOn, ?_⟩
  have hUD : UniqueDiffOn ℝ (closure s) := by
    rcases eq_empty_or_nonempty s with rfl | hne
    · simp [UniqueDiffOn]
    · apply uniqueDiffOn_convex hs.closure
      apply hne.mono
      simpa only [ho.interior_eq] using
        (interior_mono subset_closure : interior s ⊆ interior (closure s))
  intro k hk x hx
  exact hpc.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hUD hx

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Smoothness/Closure.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HalfDiskRegularity.lean ======
section


noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.Analysis

private theorem exists_holderOnWith_smul_of_compactSupport_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q U : Set E} (hQU : IsCompact (Q ∩ U))
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ U) {f : E → F} {K α : ℝ≥0}
    (hf : HolderOnWith K α f (Q ∩ U)) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => χ x • f x) Q := by
  obtain ⟨M, A, hM, hA⟩ := Schauder.exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport hχ hcχ hα1
  obtain ⟨N, hN⟩ := Schauder.exists_norm_bound_of_continuousOn_isCompact
    hQU (hf.continuousOn hα)
  refine ⟨M * K + N * A, HolderWith.restrict_iff.mp ?_⟩
  apply Schauder.holderWith_smul_of_eq_zero_outside χ f (hA.holderOnWith Q).holderWith
    hf.holderWith (fun x _ _ => hM x) (fun x hQ hU => hN x ⟨hQ, hU⟩)
  intro x _ hx
  exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hsχ hs))

private theorem holderOnWith_apply_clm
    {E F V : Type*} [PseudoEMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : Set E} {f : E → V →L[ℝ] F} {K α : ℝ≥0}
    (hf : HolderOnWith K α f Q) (v : V) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => f x v) Q := by
  have h := (ContinuousLinearMap.apply ℝ F v).lipschitzWith.holderWith.comp_holderOnWith hf
  refine ⟨‖ContinuousLinearMap.apply ℝ F v‖₊ * K, ?_⟩
  intro x hx y hy
  simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! h x hx y hy

private theorem exists_holderOnWith_cutoff_laplacian_field
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q U : Set ℂ} (hQU : IsCompact (Q ∩ U))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 3 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ U) {f g : ℂ → F} {D : ℂ → ℂ →L[ℝ] F}
    {Kf Kg KD α : ℝ≥0}
    (hf : HolderOnWith Kf α f (Q ∩ U))
    (hg : HolderOnWith Kg α g (Q ∩ U))
    (hD : HolderOnWith KD α D (Q ∩ U))
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fun z => χ z • g z +
        (2 : ℝ) • ((fderiv ℝ χ z 1) • (D z 1) +
          (fderiv ℝ χ z Complex.I) • (D z Complex.I)) +
        Laplacian.laplacian χ z • f z) Q := by
  have hdχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hddχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hdχ.fderiv_right (by norm_num)
  have hχL : ContDiff ℝ 1 (Laplacian.laplacian χ) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((hddχ.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hddχ.clm_apply contDiff_const).clm_apply contDiff_const)
  obtain ⟨A, hA⟩ := exists_holderOnWith_smul_of_compactSupport_subset hQU
    (hχ.of_le (by norm_num)) hcχ hsχ hg hα hα1
  obtain ⟨B, hB⟩ := exists_holderOnWith_smul_of_compactSupport_subset hQU hχL
    (hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset χ))
    ((tsupport_laplacian_subset χ).trans hsχ) hf hα hα1
  have heval (v : ℂ) : ∃ C : ℝ≥0, HolderOnWith C α
      (fun z => fderiv ℝ χ z v • D z v) Q := by
    obtain ⟨C, hC⟩ := holderOnWith_apply_clm hD v
    exact exists_holderOnWith_smul_of_compactSupport_subset hQU
      ((hdχ.clm_apply contDiff_const).of_le (by norm_num))
      (hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ v))
      ((tsupport_fderiv_apply_subset ℝ v).trans hsχ) hC hα hα1
  obtain ⟨C, hC⟩ := heval 1
  obtain ⟨D, hD⟩ := heval Complex.I
  refine ⟨A + (C + D) * ‖(2 : ℝ)‖₊ + B, HolderWith.restrict_iff.mp ?_⟩
  exact (hA.holderWith.add ((hC.holderWith.add hD.holderWith).smul (2 : ℝ))).add hB.holderWith

private theorem laplacian_smul_complex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : ℂ → ℝ} {f : ℂ → F} {z : ℂ}
    (hχ : ContDiffAt ℝ 2 χ z) (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian (fun w => χ w • f w) z = χ z • Laplacian.laplacian f z +
      (2 : ℝ) • ((fderiv ℝ χ z 1) • (fderiv ℝ f z 1) +
        (fderiv ℝ χ z Complex.I) • (fderiv ℝ f z Complex.I)) +
      Laplacian.laplacian χ z • f z := by
  rw [hχ.laplacian_fun_smul hf]
  have he : gradient χ z =
      (fderiv ℝ χ z 1) • (1 : ℂ) + (fderiv ℝ χ z Complex.I) • Complex.I := by
    apply Complex.ext <;> simp [gradient_complex_re, gradient_complex_im, Complex.real_smul]
  rw [he, map_add, map_smul, map_smul]

private theorem halfDisk_cutoff_of_holder_laplacian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hfg : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → Laplacian.laplacian f z = g z)
    {K KD α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hD : HolderOnWith KD α (fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ∃ G : ℂ → F,
      ContDiffOn ℝ 1 (fun z => ballCutoff 0 r ((r + R) / 2) z • f z) {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ 2 (fun z => ballCutoff 0 r ((r + R) / 2) z • f z) {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → Laplacian.laplacian
        (fun w => ballCutoff 0 r ((r + R) / 2) w • f w) z = G z) ∧
      ∃ C : ℝ≥0, HolderOnWith C α G {z : ℂ | 0 ≤ z.im} := by
  let S : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let Q : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let χ : ℂ → ℝ := ballCutoff 0 r ((r + R) / 2)
  have hχ : ContDiff ℝ 3 χ := (ballCutoff_contDiff _ _ _).of_le
    (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hcχ : HasCompactSupport χ := ballCutoff_hasCompactSupport hr.le (by linarith)
  have hsχ {z : ℂ} (hz : z ∈ tsupport χ) : ‖z‖ ≤ (r + R) / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using
      ballCutoff_tsupport_subset_closedBall hr.le (by linarith : r < (r + R) / 2) hz
  have hsχR {z : ℂ} (hz : z ∈ tsupport χ) : ‖z‖ < R := (hsχ hz).trans_lt (by linarith)
  have hSeq : S = closedBall (0 : ℂ) R ∩ Q := by
    ext z
    simp only [S, Q, mem_inter_iff, mem_ofPred_eq, mem_closedBall, dist_zero_right]
  have hSc : IsCompact S := by
    rw [hSeq]
    exact (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSconv : Convex ℝ S := by
    rw [hSeq]
    exact (convex_closedBall (0 : ℂ) R).inter (convex_halfSpace_im_ge 0)
  have hSopen : IsOpen {z : ℂ | ‖z‖ < R ∧ 0 < z.im} :=
    (isOpen_lt continuous_norm (continuous_const (y := R))).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSn {z : ℂ} (hz : ‖z‖ < R) (hi : 0 < z.im) : S ∈ 𝓝 z :=
    mem_of_superset (hSopen.mem_nhds ⟨hz, hi⟩) (fun w hw => ⟨hw.1.le, hw.2.le⟩)
  have hSnw {z : ℂ} (hz : ‖z‖ < R) : S ∈ 𝓝[Q] z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hz), self_mem_nhdsWithin] with w hw hi
    exact ⟨hw.le, hi⟩
  let v : ℂ → F := fun z => χ z • f z
  have hvzero {z : ℂ} (hz : z ∉ tsupport χ) : v =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    change χ w • f w = 0
    rw [hw, Pi.zero_apply, zero_smul]
  have hv1 : ContDiffOn ℝ 1 v Q := by
    intro z hz
    by_cases hs : z ∈ tsupport χ
    · exact ((hχ.of_le (by norm_num)).contDiffAt.contDiffWithinAt).smul
        ((hf z ⟨(hsχR hs).le, hz⟩).mono_of_mem_nhdsWithin (hSnw (hsχR hs)))
    · exact (contDiffAt_const.congr_of_eventuallyEq (hvzero hs)).contDiffWithinAt
  have hv2 : ContDiffOn ℝ 2 v {z : ℂ | 0 < z.im} := by
    intro z hz
    by_cases hs : z ∈ tsupport χ
    · exact (((hχ.of_le (by norm_num)).contDiffAt).smul
        ((hf2 z ⟨hsχR hs, hz⟩).contDiffAt (hSopen.mem_nhds ⟨hsχR hs, hz⟩))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hvzero hs)).contDiffWithinAt
  let G : ℂ → F := fun z => χ z • g z +
    (2 : ℝ) • ((fderiv ℝ χ z 1) • (fderivWithin ℝ f S z 1) +
      (fderiv ℝ χ z Complex.I) • (fderivWithin ℝ f S z Complex.I)) +
    Laplacian.laplacian χ z • f z
  have hvG (z : ℂ) (hz : 0 < z.im) : Laplacian.laplacian v z = G z := by
    by_cases hs : z ∈ tsupport χ
    · have hfd := (hf2 z ⟨hsχR hs, hz⟩).contDiffAt (hSopen.mem_nhds ⟨hsχR hs, hz⟩)
      dsimp only [v, G]
      rw [laplacian_smul_complex ((hχ.of_le (by norm_num)).contDiffAt) hfd,
        hfg z (hsχR hs) hz, fderivWithin_of_mem_nhds (hSn (hsχR hs) hz)]
    · have ha : χ z = 0 := image_eq_zero_of_notMem_tsupport hs
      have hd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hs
      have hL : Laplacian.laplacian χ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hs (tsupport_laplacian_subset χ h))
      rw [(laplacian_congr_nhds (hvzero hs)).eq_of_nhds]
      simp only [G, ha, hd, hL, _root_.zero_apply, zero_smul,
        add_zero, smul_zero]
      change Laplacian.laplacian (fun _ : ℂ => (0 : F)) z = 0
      simp only [laplacian_const, Pi.zero_apply]
  have hKQ : Q ∩ closedBall (0 : ℂ) R = S := by
    ext z
    simp only [Q, S, mem_inter_iff, mem_ofPred_eq, mem_closedBall, dist_zero_right, and_comm]
  obtain ⟨A, hA⟩ := Schauder.exists_holderWith_restrict_of_contDiffOn_isCompact hSc hSconv hf hα1.le
  have hfH : HolderOnWith A α f S := HolderWith.restrict_iff.mp hA
  obtain ⟨B, hB⟩ := exists_holderOnWith_cutoff_laplacian_field
    (Q := Q) (U := closedBall (0 : ℂ) R) (by simpa only [hKQ] using hSc)
    hχ hcχ (fun z hz => by simpa only [mem_closedBall, dist_zero_right] using (hsχR hz).le)
    (by simpa only [hKQ] using hfH) (by simpa only [hKQ] using hg)
    (by simpa only [hKQ] using hD) hα hα1.le
  exact ⟨G, hv1, hv2, hvG, B, hB⟩

theorem exists_contDiff_two_extension_halfDisk_of_dirichlet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hzero : ∀ x : ℝ, ‖(x : ℂ)‖ ≤ R → f (x : ℂ) = 0)
    (hfg : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → Laplacian.laplacian f z = g z)
    {K KD α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hD : HolderOnWith KD α (fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ∃ u : ℂ → F, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨G, hv1, hv2, hvG, B, hB⟩ :=
    halfDisk_cutoff_of_holder_laplacian hr hrR hf hf2 hfg hα hα1 hg hD
  let χ : ℂ → ℝ := ballCutoff 0 r ((r + R) / 2)
  let v : ℂ → F := fun z => χ z • f z
  have hcχ : HasCompactSupport χ := ballCutoff_hasCompactSupport hr.le (by linarith)
  have hvc : HasCompactSupport v := hcχ.smul_right
  have hsχR {z : ℂ} (hz : z ∈ tsupport χ) : ‖z‖ < R := by
    have hh := ballCutoff_tsupport_subset_closedBall hr.le (by linarith : r < (r + R) / 2) hz
    simp only [mem_closedBall, dist_zero_right] at hh
    linarith
  have hv0 (x : ℝ) : v (x : ℂ) = 0 := by
    change χ (x : ℂ) • f (x : ℂ) = 0
    by_cases hs : (x : ℂ) ∈ tsupport χ
    · rw [hzero x (hsχR hs).le, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  obtain ⟨u, huc, hu2, huH, heq⟩ := exists_contDiff_two_extension_of_holder_laplacian
    hvc hv1 hv2 hv0 hvG hα hα1 hB
  refine ⟨u, huc, hu2, huH, ?_⟩
  intro z hz
  rw [heq hz.2]
  change χ z • f z = f z
  rw [show χ z = 1 from ballCutoff_eq_one_of_mem_closedBall hr.le (by linarith)
    (by simpa only [mem_closedBall, dist_zero_right] using hz.1), one_smul]

private theorem upper_unique_diff : UniqueDiffOn ℝ {z : ℂ | 0 ≤ z.im} := by
  apply uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
  refine ⟨Complex.I, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds
    (by simp : (0 : ℝ) < Complex.I.im)) (fun z hz => (show 0 < z.im from hz).le)

private theorem fderivWithin_normal_ballCutoff_smul_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hN : ∀ x : ℝ, ‖(x : ℂ)‖ ≤ R →
      fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I = 0)
    (x : ℝ) :
    fderivWithin ℝ (fun z => ballCutoff 0 r ((r + R) / 2) z • f z)
      {z : ℂ | 0 ≤ z.im} (x : ℂ) Complex.I = 0 := by
  let S : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let Q : Set ℂ := {z : ℂ | 0 ≤ z.im}
  let χ : ℂ → ℝ := ballCutoff 0 r ((r + R) / 2)
  by_cases hs : (x : ℂ) ∈ tsupport χ
  · have hxr : ‖(x : ℂ)‖ < R := by
      have hh := ballCutoff_tsupport_subset_closedBall hr.le (by linarith : r < (r + R) / 2) hs
      simp only [mem_closedBall, dist_zero_right] at hh
      linarith
    have hSnw : S ∈ 𝓝[Q] (x : ℂ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hxr), self_mem_nhdsWithin] with w hw hi
      exact ⟨hw.le, hi⟩
    have hfd : HasFDerivWithinAt f (fderivWithin ℝ f S (x : ℂ)) Q (x : ℂ) :=
      ((hf.differentiableOn (by norm_num) (x : ℂ) ⟨hxr.le, by simp⟩).hasFDerivWithinAt).mono_of_mem_nhdsWithin hSnw
    have hχd := hasFDerivAt_ballCutoff (0 : ℂ) r ((r + R) / 2) (x : ℂ)
    have hh := hχd.hasFDerivWithinAt.smul hfd
    change fderivWithin ℝ (ballCutoff (0 : ℂ) r ((r + R) / 2) • f) Q (x : ℂ) Complex.I = 0
    rw [hh.fderivWithin (upper_unique_diff _ (by simp))]
    have hn : ballCutoffFDeriv (0 : ℂ) r ((r + R) / 2) (x : ℂ) Complex.I = 0 := by
      simp [ballCutoffFDeriv, ballCutoffArgumentFDeriv_apply, Complex.inner]
    have hnf : fderivWithin ℝ f S (x : ℂ) Complex.I = 0 := hN x hxr.le
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, hn, hnf, smul_zero, zero_smul, add_zero]
  · have he : (fun z => χ z • f z) =ᶠ[𝓝 (x : ℂ)] (fun _ => (0 : F)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with z hz
      rw [hz, Pi.zero_apply, zero_smul]
    rw [he.fderivWithin_eq_of_nhds (𝕜 := ℝ)]
    simp

theorem exists_contDiff_two_extension_halfDisk_of_neumann
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℂ → F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hN : ∀ x : ℝ, ‖(x : ℂ)‖ ≤ R →
      fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I = 0)
    (hfg : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → Laplacian.laplacian f z = g z)
    {K KD α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hg : HolderOnWith K α g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hD : HolderOnWith KD α (fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ∃ u : ℂ → F, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨G, hv1, hv2, hvG, B, hB⟩ :=
    halfDisk_cutoff_of_holder_laplacian hr hrR hf hf2 hfg hα hα1 hg hD
  let χ : ℂ → ℝ := ballCutoff 0 r ((r + R) / 2)
  let v : ℂ → F := fun z => χ z • f z
  have hcχ : HasCompactSupport χ := ballCutoff_hasCompactSupport hr.le (by linarith)
  have hvc : HasCompactSupport v := hcχ.smul_right
  obtain ⟨C, hC2, hCH⟩ := exists_holder_iteratedFDeriv_two_evenReflection hvc hv1 hv2
    (fderivWithin_normal_ballCutoff_smul_eq_zero hr hrR hf hN) hvG hα hα1 hB
  refine ⟨evenReflection v, hasCompactSupport_evenReflection hvc, hC2, ⟨C, hCH⟩, ?_⟩
  intro z hz
  rw [evenReflection_of_im_nonneg v hz.2]
  change χ z • f z = f z
  rw [show χ z = 1 from ballCutoff_eq_one_of_mem_closedBall hr.le (by linarith)
    (by simpa only [mem_closedBall, dist_zero_right] using hz.1), one_smul]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HalfDiskRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/Extension.lean ======
section


noncomputable section
open Set Filter
open scoped Topology NNReal

theorem HolderOnWith.closure
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {s : Set X} {f : X → Y} {K α : ℝ≥0}
    (hf : HolderOnWith K α f s) (hc : ContinuousOn f (_root_.closure s)) :
    HolderOnWith K α f (_root_.closure s) := by
  have := ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := K))
  have := @ENNReal.continuous_rpow_const (α : ℝ)
  refine fun x hx y hy => le_on_closure
    (fun y hy => le_on_closure (fun x hx => hf x hx y hy) ?_ ?_ hx) ?_ ?_ hy
  · exact (continuous_id.edist continuous_const).comp_continuousOn hc
  · exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp (continuous_id.edist continuous_const))).continuousOn
  · exact (continuous_const.edist continuous_id).comp_continuousOn hc
  · exact ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id))).continuousOn

private theorem continuousOn_extendFrom_of_uniformContinuousOn
    {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y]
    {s : Set X} {f : X → Y} (hf : UniformContinuousOn f s) :
    ContinuousOn (_root_.extendFrom s f) (_root_.closure s) := by
  apply continuousOn_extendFrom Subset.rfl
  intro x hx
  have hn : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact CompleteSpace.complete ((cauchy_nhds.mono' hn nhdsWithin_le_nhds).map_of_le hf
    inf_le_right)

theorem HolderOnWith.extendFrom
    {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
    {s : Set X} {f : X → Y} {K α : ℝ≥0}
    (hf : HolderOnWith K α f s) (hα : 0 < α) :
    HolderOnWith K α (_root_.extendFrom s f) (_root_.closure s) ∧ EqOn (_root_.extendFrom s f) f s := by
  have he := extendFrom_extends (hf.continuousOn hα)
  refine ⟨?_, he⟩
  apply HolderOnWith.closure (hc :=
    continuousOn_extendFrom_of_uniformContinuousOn (hf.uniformContinuousOn hα))
  intro x hx y hy
  simpa only [he x hx, he y hy] using hf x hx y hy
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/Extension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/DerivativeExtension.lean ======
section


noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Analysis

theorem contDiffOn_succ_closure_of_holderOnWith_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : Convex ℝ s) (ho : IsOpen s) {f : E → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f s) (hfc : ContDiffOn ℝ n f (closure s))
    {K α : ℝ≥0} (hα : 0 < α) (hD : HolderOnWith K α (iteratedFDeriv ℝ (n + 1) f) s) :
    ContDiffOn ℝ (n + 1) f (closure s) ∧
      HolderOnWith K α (iteratedFDerivWithin ℝ (n + 1) f (closure s)) (closure s) := by
  have hUD : UniqueDiffOn ℝ (closure s) := by
    rcases eq_empty_or_nonempty s with rfl | hne
    · simp [UniqueDiffOn]
    · apply uniqueDiffOn_convex hs.closure
      apply hne.mono
      simpa only [ho.interior_eq] using
        (interior_mono subset_closure : interior s ⊆ interior (closure s))
  let p : E → FormalMultilinearSeries ℝ E F := fun x k =>
    extendFrom s (iteratedFDeriv ℝ k f) x
  have he (k : ℕ) (hk : k ≤ n + 1) : EqOn (fun x => p x k) (iteratedFDeriv ℝ k f) s := by
    apply extendFrom_extends
    have hc : ContinuousOn (iteratedFDerivWithin ℝ k f s) s :=
      hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) ho.uniqueDiffOn
    apply hc.congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen k ho hx).symm
  have htop : HolderOnWith K α (fun x => p x (n + 1)) (closure s) := (hD.extendFrom hα).1
  have hc (k : ℕ) (hk : k ≤ n + 1) : ContinuousOn (fun x => p x k) (closure s) := by
    by_cases hkn : k = n + 1
    · subst k
      exact htop.continuousOn hα
    have hle : k ≤ n := by omega
    have hcanon := hfc.continuousOn_iteratedFDerivWithin (m := k)
      (by exact_mod_cast hle) hUD
    apply hcanon.congr
    intro x hx
    apply extendFrom_eq hx
    apply ((hcanon x hx).mono subset_closure).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact iteratedFDerivWithin_eq_iteratedFDeriv hUD
      ((hf y hy).contDiffAt (ho.mem_nhds hy) |>.of_le (by exact_mod_cast hk)) (subset_closure hy)
  obtain ⟨hnew, heq⟩ := contDiffOn_closure_of_continuousOn_jets (n := (n + 1 : ℕ)) hs ho
    hf hfc.continuousOn (fun k hk => hc k (by exact_mod_cast hk))
    (fun k hk => he k (by exact_mod_cast hk))
  refine ⟨hnew, ?_⟩
  intro x hx y hy
  rw [← heq (n + 1) le_rfl hx, ← heq (n + 1) le_rfl hy]
  exact htop x hx y hy

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/DerivativeExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/DerivativeRecovery.lean ======
section


noncomputable section
open Set Filter
open scoped ContDiff Topology NNReal
namespace DifferentialGeometry.Analysis.Elliptic

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_two_iteratedFDeriv_apply
    {f : E → F} {x : E} (n : ℕ) (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ n f) x ![a, b] v =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b v)) := by
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
  have heq : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x) := by
    change fderiv ℝ (e ∘ fderiv ℝ (iteratedFDeriv ℝ n f)) x = _
    exact LinearIsometryEquiv.comp_fderiv
      (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] F) (F := E [×(n + 1)]→L[ℝ] F)
      (G := E) e (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x := x)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_succ_apply_left, heq]
  rfl

private theorem iteratedFDeriv_two_apply_const
    {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ (n + 2) f x)
    (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ 2 (fun y => iteratedFDeriv ℝ n f y v) x ![a, b] =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b v)) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F v
  have hT : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have h := congrArg (fun A => A ![a, b]) (L.iteratedFDeriv_comp_left hT le_rfl)
  exact h.trans (iteratedFDeriv_two_iteratedFDeriv_apply n a b v)

private theorem laplacian_jet_recurrence
    {s : Set ℂ} (hs : IsOpen s) {f h : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2) f s) (hΔ : EqOn (Laplacian.laplacian f) h s)
    {x : ℂ} (hx : x ∈ s) (v : Fin n → ℂ) :
    iteratedFDeriv ℝ n h x v =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons 1 (Fin.cons 1 v)) +
        iteratedFDeriv ℝ (n + 2) f x (Fin.cons Complex.I (Fin.cons Complex.I v)) := by
  have he : Laplacian.laplacian f =ᶠ[𝓝 x] h := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hΔ hy
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds,
    ← ((hf x hx).contDiffAt (hs.mem_nhds hx)).laplacian_iteratedFDeriv,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [add_apply]
  rw [iteratedFDeriv_two_iteratedFDeriv_apply, iteratedFDeriv_two_iteratedFDeriv_apply]

private theorem exists_perm_of_bool_count_eq
    {N : ℕ} (v w : Fin N → Bool)
    (hc : (Finset.univ.filter fun i => v i = true).card =
      (Finset.univ.filter fun i => w i = true).card) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, w (σ i) = v i := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    (Finset.univ.filter fun i => v i = true) (Finset.univ.filter fun i => w i = true) hc
  refine ⟨σ, ?_⟩
  intro i
  have hm : w (σ i) = true ↔ v i = true := by
    have hmem := congrArg (fun t : Finset (Fin N) => σ i ∈ t) hσ
    simpa only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply] using Iff.of_eq hmem.symm
  cases hv : v i <;> cases hw : w (σ i) <;> simp_all

private def normalCount {N : ℕ} (v : Fin N → Bool) : ℕ := ∑ i, if v i then 1 else 0

private def normalTuple (N j : ℕ) : Fin N → Bool := fun i => decide (i.val < j)

private def complexDirection (b : Bool) : ℂ := if b then Complex.I else 1

private theorem normalCount_le {N : ℕ} (v : Fin N → Bool) : normalCount v ≤ N := by
  calc
    _ ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _ = N := by simp

private theorem normalCount_cons {N : ℕ} (b : Bool) (v : Fin N → Bool) :
    normalCount (Fin.cons b v) = (if b then 1 else 0) + normalCount v := by
  unfold normalCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem normalCount_normalTuple {N j : ℕ} (hj : j ≤ N) :
    normalCount (normalTuple N j) = j := by
  induction N generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    simp [normalCount]
  | succ N ih =>
    cases j with
    | zero => simp [normalCount, normalTuple]
    | succ j =>
      have ht : normalTuple (N + 1) (j + 1) = Fin.cons true (normalTuple N j) := by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [normalTuple]
      rw [ht, normalCount_cons, ih (by omega)]
      simp [add_comm]

private theorem iteratedFDeriv_eq_of_normalCount_eq
    {f : ℂ → F} {x : ℂ} {N : ℕ} (hf : ContDiffAt ℝ N f x)
    {v w : Fin N → Bool} (hc : normalCount v = normalCount w) :
    iteratedFDeriv ℝ N f x (fun i => complexDirection (v i)) =
      iteratedFDeriv ℝ N f x (fun i => complexDirection (w i)) := by
  have hcard : (Finset.univ.filter fun i => v i = true).card =
      (Finset.univ.filter fun i => w i = true).card := by
    simpa only [normalCount, Finset.card_filter, Bool.cond_eq_ite] using hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_bool_count_eq v w hcard
  have he := congrArg (fun A => A (fun i => complexDirection (w i))) (hf.iteratedFDeriv_perm σ)
  simpa only [ContinuousMultilinearMap.domDomCongr_apply, hσ] using he

private theorem exists_holder_eval
    {X H : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {s : Set X} {A : X → H [×N]→L[ℝ] F} {K α : ℝ≥0}
    (hA : HolderOnWith K α A s) (v : Fin N → H) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => A x v) s := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => H) F v
  refine ⟨‖L‖₊ * K, ?_⟩
  have hh := L.lipschitzWith.holderWith.comp_holderOnWith hA
  simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! hh

private theorem holder_sub
    {X H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H]
    {s : Set X} {a b : X → H} {K L α : ℝ≥0}
    (ha : HolderOnWith K α a s) (hb : HolderOnWith L α b s) :
    HolderOnWith (K + L) α (fun x => a x - b x) s := by
  exact HolderWith.restrict_iff.mp
    (DifferentialGeometry.Analysis.Schauder.holderWith_sub ha.holderWith hb.holderWith)

private theorem exists_holderOnWith_normalTuple
    {s : Set ℂ} (hs : IsOpen s) {f h : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2) f s) (hΔ : EqOn (Laplacian.laplacian f) h s)
    {K L α : ℝ≥0} (hH : HolderOnWith K α (iteratedFDeriv ℝ n h) s)
    (hV : HolderOnWith L α
      (iteratedFDeriv ℝ 2 (fun z => iteratedFDeriv ℝ n f z (fun _ => (1 : ℂ)))) s) :
    ∀ j ≤ n + 2, ∃ C : ℝ≥0, HolderOnWith C α
      (fun z => iteratedFDeriv ℝ (n + 2) f z
        (fun i => complexDirection (normalTuple (n + 2) j i))) s := by
  have hfa (x : ℂ) (hx : x ∈ s) : ContDiffAt ℝ (n + 2 : ℕ) f x := by
    simpa using (hf x hx).contDiffAt (hs.mem_nhds hx)
  have hbase (a b : Bool) : ∃ C : ℝ≥0, HolderOnWith C α
      (fun z => iteratedFDeriv ℝ (n + 2) f z
        (fun i => complexDirection ((Fin.cons a (Fin.cons b (fun _ : Fin n => false)) : Fin (n + 2) → Bool) i))) s := by
    obtain ⟨C, hC⟩ := exists_holder_eval hV ![complexDirection a, complexDirection b]
    have he (z : ℂ) (hz : z ∈ s) :
        iteratedFDeriv ℝ 2 (fun z => iteratedFDeriv ℝ n f z (fun _ => (1 : ℂ))) z
          ![complexDirection a, complexDirection b] =
        iteratedFDeriv ℝ (n + 2) f z
          (fun i => complexDirection ((Fin.cons a (Fin.cons b (fun _ : Fin n => false)) : Fin (n + 2) → Bool) i)) := by
      rw [iteratedFDeriv_two_apply_const (hfa z hz)]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> rfl
    refine ⟨C, ?_⟩
    intro x hx y hy
    dsimp only
    rw [← he x hx, ← he y hy]
    exact hC x hx y hy
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj2 : j ≤ 2
    · let a : Bool := decide (0 < j)
      let b : Bool := decide (1 < j)
      obtain ⟨C, hC⟩ := hbase a b
      have hc : normalCount (normalTuple (n + 2) j) =
          normalCount (Fin.cons a (Fin.cons b (fun _ : Fin n => false))) := by
        rw [normalCount_normalTuple hj, normalCount_cons, normalCount_cons]
        simp [a, b, normalCount]
        split_ifs <;> omega
      refine ⟨C, ?_⟩
      intro x hx y hy
      dsimp only
      rw [iteratedFDeriv_eq_of_normalCount_eq (hfa x hx) hc,
        iteratedFDeriv_eq_of_normalCount_eq (hfa y hy) hc]
      exact hC x hx y hy
    · have hj3 : 3 ≤ j := by omega
      have hjn : j - 2 ≤ n := by omega
      let t := normalTuple n (j - 2)
      have hct : normalCount t = j - 2 := normalCount_normalTuple hjn
      have hc1 : normalCount (Fin.cons false (Fin.cons false t)) =
          normalCount (normalTuple (n + 2) (j - 2)) := by
        rw [normalCount_cons, normalCount_cons, hct, normalCount_normalTuple (by omega)]
        simp
      have hcI : normalCount (normalTuple (n + 2) j) =
          normalCount (Fin.cons true (Fin.cons true t)) := by
        rw [normalCount_normalTuple hj, normalCount_cons, normalCount_cons, hct]
        simp only [↓reduceIte]
        omega
      obtain ⟨A, hA⟩ := ih (j - 2) (by omega) (by omega)
      obtain ⟨B, hB⟩ := exists_holder_eval hH (fun i => complexDirection (t i))
      have hlow : HolderOnWith A α
          (fun z => iteratedFDeriv ℝ (n + 2) f z
            (Fin.cons 1 (Fin.cons 1 (fun i => complexDirection (t i))))) s := by
        intro x hx y hy
        dsimp only
        have hc (z : ℂ) (hz : z ∈ s) :=
          iteratedFDeriv_eq_of_normalCount_eq (hfa z hz) hc1
        have hdir : (fun i => complexDirection ((Fin.cons false (Fin.cons false t) : Fin (n + 2) → Bool) i)) =
            Fin.cons 1 (Fin.cons 1 (fun i => complexDirection (t i))) := by
          ext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> rfl
        rw [← hdir, hc x hx, hc y hy]
        exact hA x hx y hy
      have hrec (z : ℂ) (hz : z ∈ s) :
          iteratedFDeriv ℝ (n + 2) f z
            (fun i => complexDirection (normalTuple (n + 2) j i)) =
          iteratedFDeriv ℝ n h z (fun i => complexDirection (t i)) -
            iteratedFDeriv ℝ (n + 2) f z
              (Fin.cons 1 (Fin.cons 1 (fun i => complexDirection (t i)))) := by
        rw [iteratedFDeriv_eq_of_normalCount_eq (hfa z hz) hcI]
        have hh := laplacian_jet_recurrence hs hf hΔ hz (fun i => complexDirection (t i))
        rw [hh]
        have hdir : (fun i => complexDirection ((Fin.cons true (Fin.cons true t) : Fin (n + 2) → Bool) i)) =
            Fin.cons Complex.I (Fin.cons Complex.I (fun i => complexDirection (t i))) := by
          ext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> rfl
        rw [hdir]
        abel
      refine ⟨B + A, ?_⟩
      intro x hx y hy
      dsimp only
      rw [hrec x hx, hrec y hy]
      exact holder_sub hB hlow x hx y hy

theorem exists_holderOnWith_iteratedFDeriv_of_laplacian_tangent
    {s : Set ℂ} (hs : IsOpen s) {f h : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2) f s) (hΔ : EqOn (Laplacian.laplacian f) h s)
    {K L α : ℝ≥0} (hH : HolderOnWith K α (iteratedFDeriv ℝ n h) s)
    (hV : HolderOnWith L α
      (iteratedFDeriv ℝ 2 (fun z => iteratedFDeriv ℝ n f z (fun _ => (1 : ℂ)))) s) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ (n + 2) f) s := by
  apply DifferentialGeometry.Analysis.Schauder.exists_holderOnWith_continuousMultilinearMap_of_basis
    Complex.basisOneI
  intro v
  let w : Fin (n + 2) → Bool := fun i => decide (v i = 1)
  obtain ⟨C, hC⟩ := exists_holderOnWith_normalTuple hs hf hΔ hH hV (normalCount w) (normalCount_le w)
  have he (z : ℂ) (hz : z ∈ s) :
      iteratedFDeriv ℝ (n + 2) f z (fun i => Complex.basisOneI (v i)) =
        iteratedFDeriv ℝ (n + 2) f z
          (fun i => complexDirection (normalTuple (n + 2) (normalCount w) i)) := by
    have hw : (fun i => Complex.basisOneI (v i)) = fun i => complexDirection (w i) := by
      ext i
      generalize hv : v i = t
      fin_cases t <;> simp [w, complexDirection, hv, Complex.basisOneI]
    rw [hw]
    apply iteratedFDeriv_eq_of_normalCount_eq (by simpa using (hf z hz).contDiffAt (hs.mem_nhds hz))
    exact (normalCount_normalTuple (normalCount_le w)).symm
  refine ⟨C, ?_⟩
  intro x hx y hy
  dsimp only
  rw [he x hx, he y hy]
  exact hC x hx y hy

end DifferentialGeometry.Analysis.Elliptic
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/DerivativeRecovery.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/TangentialRegularity.lean ======
section


noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Analysis

private theorem exists_holderOnWith_fderivWithin_iteratedFDerivWithin_apply
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : UniqueDiffOn 𝕜 s) {f : E → F} {n : ℕ}
    (hf : ContDiffOn 𝕜 (n + 1) f s) {K α : ℝ≥0}
    (hD : HolderOnWith K α (iteratedFDerivWithin 𝕜 (n + 1) f s) s)
    (v : Fin n → E) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (fderivWithin 𝕜 (fun x => iteratedFDerivWithin 𝕜 n f s x v) s) s := by
  let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F
  let L : (E [×(n + 1)]→L[𝕜] F) →L[𝕜] (E →L[𝕜] F) :=
    (ContinuousLinearMap.compL 𝕜 E (E [×n]→L[𝕜] F) F
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n => E) F v)).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap
  have he (x : E) (hx : x ∈ s) :
      fderivWithin 𝕜 (fun y => iteratedFDerivWithin 𝕜 n f s y v) s x =
        L (iteratedFDerivWithin 𝕜 (n + 1) f s x) := by
    have hC : ContDiffWithinAt 𝕜 1 (iteratedFDerivWithin 𝕜 n f s) s x :=
      (hf x hx).iteratedFDerivWithin_right hs (by norm_cast; omega) hx
    rw [fderivWithin_continuousMultilinear_apply_const (hs x hx)
      (hC.differentiableWithinAt (by norm_num))]
    rfl
  have h := L.lipschitzWith.holderWith.comp_holderOnWith hD
  refine ⟨‖L‖₊ * K, ?_⟩
  intro x hx y hy
  rw [he x hx, he y hy]
  simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! h x hx y hy

private theorem halfDisk_geometry {R : ℝ} (hR : 0 < R) :
    Convex ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} ∧
      UniqueDiffOn ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} ∧
      closure {z : ℂ | ‖z‖ < R ∧ 0 < z.im} = {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  have hKeq : K = closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp [K]
  have hc : Convex ℝ K := by
    rw [hKeq]
    exact (convex_closedBall (0 : ℂ) R).inter (convex_halfSpace_im_ge 0)
  have hclosed : IsClosed K := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hi : interior K = {z : ℂ | ‖z‖ < R ∧ 0 < z.im} := by
    rw [hKeq, interior_inter, interior_closedBall _ hR.ne', Complex.interior_setOfPred_le_im]
    ext z
    simp
  have hne : (interior K).Nonempty := by
    rw [hi]
    refine ⟨((R / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R / 2), Complex.mul_I_im,
      Complex.ofReal_re]
    constructor <;> linarith
  refine ⟨hc, uniqueDiffOn_convex hc hne, ?_⟩
  rw [← hi, hc.closure_interior_eq_closure_of_nonempty_interior hne, hclosed.closure_eq]

private theorem contDiffOn_iteratedFDerivWithin_apply
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : UniqueDiffOn 𝕜 s) {f : E → F} {n k : ℕ}
    (hf : ContDiffOn 𝕜 (n + k) f s) (v : Fin n → E) :
    ContDiffOn 𝕜 k (fun x => iteratedFDerivWithin 𝕜 n f s x v) s := by
  apply (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n => E) F v).contDiff.comp_contDiffOn
  intro x hx
  exact (hf x hx).iteratedFDerivWithin_right hs (by norm_cast; omega) hx

private theorem iteratedFDerivWithin_tangent_eq_zero_on_halfDisk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) {f : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hzero : ∀ r : ℝ, |r| ≤ R → f (r : ℂ) = 0) :
    ∀ r : ℝ, |r| ≤ R →
      iteratedFDerivWithin ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (r : ℂ)
        (fun _ : Fin n => (1 : ℂ)) = 0 := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S := K ∩ ball (0 : ℂ) R
  have hKD : UniqueDiffOn ℝ K := (halfDisk_geometry hR).2.1
  have hSD : UniqueDiffOn ℝ S := hKD.inter isOpen_ball
  have hSeq : S = ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp only [S, K, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨_, hi⟩, hn⟩
      exact ⟨hn, hi⟩
    · rintro ⟨hn, hi⟩
      exact ⟨⟨hn.le, hi⟩, hn⟩
  have htrace (r : ℝ) (hr : |r| < R) :
      iteratedFDerivWithin ℝ n f K (r : ℂ) (fun _ : Fin n => (1 : ℂ)) = 0 := by
    have hrS : (r : ℂ) ∈ S := by
      rw [hSeq]
      simpa using hr
    rw [← iteratedFDerivWithin_subset (s := S) inter_subset_left hSD hKD hf hrS, hSeq]
    apply iteratedFDerivWithin_tangent_eq_zero_of_real_trace isOpen_ball
      (by rw [← hSeq]; exact hf.mono inter_subset_left)
    · intro t ht
      apply hzero t
      simpa using (le_of_lt (show ‖(t : ℂ)‖ < R by simpa using ht))
    · simpa using hr
  have hJ : ContinuousOn
      (fun r : ℝ => iteratedFDerivWithin ℝ n f K (r : ℂ) (fun _ : Fin n => (1 : ℂ)))
      (Icc (-R) R) := by
    have hA := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) F
      (fun _ => (1 : ℂ))).continuous.comp_continuousOn
        (hf.continuousOn_iteratedFDerivWithin le_rfl hKD)
    apply hA.comp Complex.continuous_ofReal.continuousOn
    intro r hr
    have ha : |r| ≤ R := abs_le.mpr hr
    simpa [K] using ha
  have hEq : EqOn
      (fun r : ℝ => iteratedFDerivWithin ℝ n f K (r : ℂ) (fun _ : Fin n => (1 : ℂ)))
      (fun _ => 0) (Ioo (-R) R) := by
    intro r hr
    exact htrace r (abs_lt.mpr hr)
  have hcl : closure (Ioo (-R) R) = Icc (-R) R := closure_Ioo (by linarith)
  have he := hEq.of_subset_closure hJ continuousOn_const
    Ioo_subset_Icc_self (by rw [hcl])
  intro r hr
  exact he (abs_le.mp hr)

private theorem fderivWithin_tangent_eq_zero_on_halfDisk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) {f : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hzero : ∀ r : ℝ, |r| ≤ R →
      fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (r : ℂ) Complex.I = 0) :
    ∀ r : ℝ, |r| ≤ R → fderivWithin ℝ
      (fun z => iteratedFDerivWithin ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} z
        (fun _ : Fin n => (1 : ℂ))) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (r : ℂ) Complex.I = 0 := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  obtain ⟨_, hKD, hcl⟩ := halfDisk_geometry hR
  change closure S = K at hcl
  have hcl' : K ⊆ closure (interior K) := by
    have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := R))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
    have hSI : S ⊆ interior K := interior_maximal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) hSO
    have hh := closure_mono hSI
    rw [hcl] at hh
    exact hh
  have hg : ContDiffOn ℝ n
      (fun z => fderivWithin ℝ f K z Complex.I) K :=
    (hf.fderivWithin hKD (by simp)).clm_apply contDiffOn_const
  intro r hr
  have hrK : (r : ℂ) ∈ K := by simpa [K] using hr
  have hC : ContDiffWithinAt ℝ 1 (iteratedFDerivWithin ℝ n f K) K (r : ℂ) :=
    (hf _ hrK).iteratedFDerivWithin_right hKD (by norm_cast; omega) hrK
  rw [fderivWithin_continuousMultilinear_apply_const_apply (hKD _ hrK)
    (hC.differentiableWithinAt (by simp))]
  rw [fderivWithin_iteratedFDerivWithin_apply_eq hKD hcl' n hf Complex.I _ hrK]
  exact iteratedFDerivWithin_tangent_eq_zero_on_halfDisk hR hg hzero r hr

private theorem laplacian_iteratedFDerivWithin_apply_on_open
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s K : Set E} (hs : IsOpen s) (hK : UniqueDiffOn ℝ K) (hsK : s ⊆ K)
    {f g : E → F} {n : ℕ} (hf : ContDiffOn ℝ (n + 2) f s)
    (hfg : EqOn (Laplacian.laplacian f) g s) (v : Fin n → E) :
    ContDiffOn ℝ 2 (fun x => iteratedFDerivWithin ℝ n f K x v) s ∧
      EqOn (Laplacian.laplacian (fun x => iteratedFDerivWithin ℝ n f K x v))
        (fun x => iteratedFDeriv ℝ n g x v) s := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F v
  have hnear (x : E) (hx : x ∈ s) :
      (fun y => iteratedFDerivWithin ℝ n f K y v) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y v) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hK
      ((hf y hy).contDiffAt (hs.mem_nhds hy) |>.of_le (by norm_cast; omega)) (hsK hy)]
  have hiter (x : E) (hx : x ∈ s) : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    ((hf x hx).contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega)
  constructor
  · intro x hx
    exact ((A.contDiff.contDiffAt.comp x (hiter x hx)).congr_of_eventuallyEq
      (hnear x hx)).contDiffWithinAt
  · intro x hx
    rw [(InnerProductSpace.laplacian_congr_nhds (hnear x hx)).eq_of_nhds]
    change Laplacian.laplacian (A ∘ iteratedFDeriv ℝ n f) x = _
    rw [(hiter x hx).laplacian_CLM_comp_left (l := A)]
    change A (Laplacian.laplacian (iteratedFDeriv ℝ n f) x) = _
    rw [((hf x hx).contDiffAt (hs.mem_nhds hx)).laplacian_iteratedFDeriv]
    have hg : Laplacian.laplacian f =ᶠ[𝓝 x] g := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact hfg hy
    rw [(hg.iteratedFDeriv ℝ n).eq_of_nhds]
    rfl

private theorem halfDisk_tangential_data
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) {f g : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    {Kf Kg α : ℝ≥0}
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
    let v := fun z => iteratedFDerivWithin ℝ n f K z (fun _ => (1 : ℂ))
    let q := fun z => iteratedFDerivWithin ℝ n g K z (fun _ => (1 : ℂ))
    ContDiffOn ℝ 1 v K ∧
      ContDiffOn ℝ 2 v {z : ℂ | ‖z‖ < R ∧ 0 < z.im} ∧
      EqOn (Laplacian.laplacian v) q {z : ℂ | ‖z‖ < R ∧ 0 < z.im} ∧
      (∃ C : ℝ≥0, HolderOnWith C α q K) ∧
      ∃ C : ℝ≥0, HolderOnWith C α (fderivWithin ℝ v K) K := by
  dsimp only
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  have hK : UniqueDiffOn ℝ K := (halfDisk_geometry hR).2.1
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := R))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSK : S ⊆ K := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨hv2, hvΔ⟩ := laplacian_iteratedFDerivWithin_apply_on_open hSO hK hSK hfi hfg
    (fun _ => (1 : ℂ))
  refine ⟨contDiffOn_iteratedFDerivWithin_apply hK (by simpa using hf) _, hv2, ?_, ?_,
    exists_holderOnWith_fderivWithin_iteratedFDerivWithin_apply hK hf hDf _⟩
  · intro z hz
    rw [hvΔ hz]
    change iteratedFDeriv ℝ n g z (fun _ => (1 : ℂ)) =
      iteratedFDerivWithin ℝ n g K z (fun _ => (1 : ℂ))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hK
      (hg.contDiffAt (mem_of_superset (hSO.mem_nhds hz) hSK)) (hSK hz)]
  · let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) F (fun _ => (1 : ℂ))
    have hh := A.lipschitzWith.holderWith.comp_holderOnWith hDg
    refine ⟨‖A‖₊ * Kg, ?_⟩
    intro x hx y hy
    simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! hh x hx y hy

theorem exists_contDiff_two_extension_halfDisk_of_tangent_dirichlet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f g : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hzero : ∀ x : ℝ, |x| ≤ R → f (x : ℂ) = 0)
    {Kf Kg α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ∃ u : ℂ → F, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u (fun z => iteratedFDerivWithin ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} z
        (fun _ => (1 : ℂ))) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨hv1, hv2, hvq, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    halfDisk_tangential_data (hr.trans hrR) hf hfi hg hfg hDf hDg
  apply exists_contDiff_two_extension_halfDisk_of_dirichlet hr hrR hv1 hv2 ?_
    (fun z hz hi => hvq ⟨hz, hi⟩) hα hα1 hC hD
  intro x hx
  exact iteratedFDerivWithin_tangent_eq_zero_on_halfDisk (hr.trans hrR) (hf.of_le (by simp)) hzero x (by simpa using hx)

theorem exists_contDiff_two_extension_halfDisk_of_tangent_neumann
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f g : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hzero : ∀ x : ℝ, |x| ≤ R → fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I = 0)
    {Kf Kg α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ∃ u : ℂ → F, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u (fun z => iteratedFDerivWithin ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} z
        (fun _ => (1 : ℂ))) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨hv1, hv2, hvq, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    halfDisk_tangential_data (hr.trans hrR) hf hfi hg hfg hDf hDg
  apply exists_contDiff_two_extension_halfDisk_of_neumann hr hrR hv1 hv2 ?_
    (fun z hz hi => hvq ⟨hz, hi⟩) hα hα1 hC hD
  intro x hx
  exact fderivWithin_tangent_eq_zero_on_halfDisk (hr.trans hrR) hf hzero x (by simpa using hx)

private theorem contDiffOn_succ_halfDisk_of_tangent_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r R : ℝ} (hrR : r < R) {f g u : ℂ → F} {n : ℕ}
    (hKD : UniqueDiffOn ℝ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hcl : closure {z : ℂ | ‖z‖ < r ∧ 0 < z.im} = {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im})
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    {Kg L α : ℝ≥0} (hα : 0 < α)
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hu : HolderWith L α (iteratedFDeriv ℝ 2 u))
    (hue : EqOn u (fun z => iteratedFDerivWithin ℝ n f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} z
      (fun _ => (1 : ℂ))) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 2) f
        {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < r ∧ 0 < z.im}
  let T : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := r))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hSi : S ⊆ {z : ℂ | ‖z‖ < R ∧ 0 < z.im} := fun z hz => ⟨hz.1.trans hrR, hz.2⟩
  have hSK : S ⊆ K := fun z hz => ⟨(hz.1.trans hrR).le, hz.2.le⟩
  have hST : S ⊆ T := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hTK : T ⊆ K := fun z hz => ⟨hz.1.trans hrR.le, hz.2⟩
  change UniqueDiffOn ℝ K at hKD
  change closure S = T at hcl
  have hSC : Convex ℝ S := by
    have he : S = ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} := by
      ext z
      simp [S]
    rw [he]
    exact (convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)
  have hG : HolderOnWith Kg α (iteratedFDeriv ℝ n g) S := by
    intro x hx y hy
    have hj (z : ℂ) (hz : z ∈ S) :
        iteratedFDerivWithin ℝ n g K z = iteratedFDeriv ℝ n g z :=
      iteratedFDerivWithin_eq_iteratedFDeriv hKD
        (hg.contDiffAt (mem_of_superset (hSO.mem_nhds hz) hSK)) (hSK hz)
    rw [← hj x hx, ← hj y hy]
    exact hDg x (hSK hx) y (hSK hy)
  have hV : HolderOnWith L α
      (iteratedFDeriv ℝ 2 (fun z => iteratedFDeriv ℝ n f z (fun _ => (1 : ℂ)))) S := by
    have he (z : ℂ) (hz : z ∈ S) :
        u =ᶠ[𝓝 z] (fun w => iteratedFDeriv ℝ n f w (fun _ => (1 : ℂ))) := by
      filter_upwards [hSO.mem_nhds hz] with w hw
      rw [hue (hST hw)]
      change iteratedFDerivWithin ℝ n f K w (fun _ => (1 : ℂ)) = _
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hKD
        (((hfi w (hSi hw)).contDiffAt
          (mem_of_superset (hSO.mem_nhds hw) hSi)).of_le (by norm_cast; omega)) (hSK hw)]
    intro x hx y hy
    rw [← ((he x hx).iteratedFDeriv ℝ 2).eq_of_nhds,
      ← ((he y hy).iteratedFDeriv ℝ 2).eq_of_nhds]
    exact hu x y
  obtain ⟨C, hC⟩ := Elliptic.exists_holderOnWith_iteratedFDeriv_of_laplacian_tangent
    hSO (hfi.mono hSi) (hfg.mono hSi) hG hV
  have hfc : ContDiffOn ℝ (n + 1) f (closure S) := by
    rw [hcl]
    exact hf.mono hTK
  obtain ⟨hnew, hnewD⟩ := contDiffOn_succ_closure_of_holderOnWith_iteratedFDeriv
    (n := n + 1) hSC hSO ((hfi.mono hSi).of_le (by norm_cast)) hfc hα
    (by simpa [Nat.add_assoc] using hC)
  rw [hcl] at hnew hnewD
  exact ⟨hnew.of_le (by norm_cast), C, by simpa [Nat.add_assoc] using hnewD⟩


theorem contDiffOn_succ_halfDisk_of_dirichlet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f g : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hzero : ∀ x : ℝ, |x| ≤ R → f (x : ℂ) = 0)
    {Kf Kg α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 2) f
        {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨u, _, _, ⟨L, hL⟩, hue⟩ :=
    exists_contDiff_two_extension_halfDisk_of_tangent_dirichlet hr hrR hf hfi hg hfg hzero
      hα hα1 hDf hDg
  exact contDiffOn_succ_halfDisk_of_tangent_extension hrR
    (halfDisk_geometry (hr.trans hrR)).2.1 (halfDisk_geometry hr).2.2
    hf hfi hg hfg hα hDg hL hue

theorem contDiffOn_succ_halfDisk_of_neumann
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f g : ℂ → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hzero : ∀ x : ℝ, |x| ≤ R → fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I = 0)
    {Kf Kg α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 2) f
        {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨u, _, _, ⟨L, hL⟩, hue⟩ :=
    exists_contDiff_two_extension_halfDisk_of_tangent_neumann hr hrR hf hfi hg hfg hzero
      hα hα1 hDf hDg
  exact contDiffOn_succ_halfDisk_of_tangent_extension hrR
    (halfDisk_geometry (hr.trans hrR)).2.1 (halfDisk_geometry hr).2.2
    hf hfi hg hfg hα hDg hL hue

private theorem exists_holderOnWith_iteratedFDerivWithin_clm_comp
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {s : Set E} (hs : UniqueDiffOn 𝕜 s) {f : E → F} {n : ℕ}
    (hf : ContDiffOn 𝕜 n f s) {K α : ℝ≥0}
    (hD : HolderOnWith K α (iteratedFDerivWithin 𝕜 n f s) s) (L : F →L[𝕜] G) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin 𝕜 n (L ∘ f) s) s := by
  let A := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => E) F G L
  have h := A.lipschitzWith.holderWith.comp_holderOnWith hD
  refine ⟨‖A‖₊ * K, ?_⟩
  intro x hx y hy
  rw [L.iteratedFDerivWithin_comp_left (hf x hx) hs hx le_rfl,
    L.iteratedFDerivWithin_comp_left (hf y hy) hs hy le_rfl]
  simpa only [Function.comp_def, one_mul, NNReal.coe_one, NNReal.rpow_one] using! h x hx y hy

theorem contDiffOn_succ_halfDisk_of_mixed_linear_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P Q : E →L[ℝ] E) (hPQ : P + Q = ContinuousLinearMap.id ℝ E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f g : ℂ → E} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hg : ContDiffOn ℝ n g {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfg : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hdir : ∀ x : ℝ, |x| ≤ R → P (f (x : ℂ)) = 0)
    (hneu : ∀ x : ℝ, |x| ≤ R →
      Q (fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I) = 0)
    {Kf Kg α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith Kf α (iteratedFDerivWithin ℝ (n + 1) f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hDg : HolderOnWith Kg α (iteratedFDerivWithin ℝ n g
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 2) f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 2) f
        {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  let T : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  have hKD : UniqueDiffOn ℝ K := (halfDisk_geometry (hr.trans hrR)).2.1
  have hTD : UniqueDiffOn ℝ T := (halfDisk_geometry hr).2.1
  have hSO : IsOpen S := (isOpen_lt continuous_norm (continuous_const (y := R))).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
  have hPDE (L : E →L[ℝ] E) : EqOn (Laplacian.laplacian (L ∘ f)) (L ∘ g) S := by
    intro z hz
    rw [((hfi z hz).contDiffAt (hSO.mem_nhds hz) |>.of_le
      (by norm_cast; omega)).laplacian_CLM_comp_left]
    exact congrArg L (hfg hz)
  obtain ⟨AP, hAP⟩ := exists_holderOnWith_iteratedFDerivWithin_clm_comp hKD hf hDf P
  obtain ⟨BP, hBP⟩ := exists_holderOnWith_iteratedFDerivWithin_clm_comp hKD hg hDg P
  obtain ⟨AQ, hAQ⟩ := exists_holderOnWith_iteratedFDerivWithin_clm_comp hKD hf hDf Q
  obtain ⟨BQ, hBQ⟩ := exists_holderOnWith_iteratedFDerivWithin_clm_comp hKD hg hDg Q
  obtain ⟨hP, CP, hDP⟩ := contDiffOn_succ_halfDisk_of_dirichlet
    hr hrR (hf.continuousLinearMap_comp P) (hfi.continuousLinearMap_comp P)
    (hg.continuousLinearMap_comp P) (hPDE P) hdir hα hα1 hAP hBP
  have hQnormal : ∀ x : ℝ, |x| ≤ R → fderivWithin ℝ (Q ∘ f) K (x : ℂ) Complex.I = 0 := by
    intro x hx
    have hxK : (x : ℂ) ∈ K := by simpa [K] using hx
    have hd : DifferentiableWithinAt ℝ f K (x : ℂ) := (hf _ hxK).differentiableWithinAt (by simp)
    have he := (Q.hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin (hKD _ hxK)
    rw [he]
    exact hneu x hx
  obtain ⟨hQ, CQ, hDQ⟩ := contDiffOn_succ_halfDisk_of_neumann
    hr hrR (hf.continuousLinearMap_comp Q) (hfi.continuousLinearMap_comp Q)
    (hg.continuousLinearMap_comp Q) (hPDE Q) hQnormal hα hα1 hAQ hBQ
  have heq : (P ∘ f) + (Q ∘ f) = f := by
    funext x
    exact congrArg (fun L : E →L[ℝ] E => L (f x)) hPQ
  refine ⟨?_, CP + CQ, ?_⟩
  · rw [← heq]
    exact hP.add hQ
  have hsum := hDP.holderWith.add hDQ.holderWith
  intro x hx y hy
  rw [← heq, iteratedFDerivWithin_add_apply (hP x hx) (hQ x hx) hTD hx,
    iteratedFDerivWithin_add_apply (hP y hy) (hQ y hy) hTD hy]
  exact hsum ⟨x, hx⟩ ⟨y, hy⟩


private theorem firstJet_forcing_data
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s t : Set E} (hs : IsCompact s) (hc : Convex ℝ s) (hsD : UniqueDiffOn ℝ s)
    (hst : s ⊆ t) {u : E → F} {n : ℕ}
    (hu : ContDiffOn ℝ (n + 1) u s) (hut : ContDiffOn ℝ 1 u t)
    {K α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hjet : HolderOnWith K α (iteratedFDerivWithin ℝ (n + 1) u s) s)
    {Ω : Set (E × F × (E →L[ℝ] F))} (hΩ : IsOpen Ω)
    (huΩ : MapsTo (fun x => (x, u x, fderivWithin ℝ u t x)) t Ω)
    {A : (E × F × (E →L[ℝ] F)) → G} (hA : ContDiffOn ℝ (n + 1) A Ω) :
    let g := fun x => A (x, u x, fderivWithin ℝ u s x)
    ContDiffOn ℝ n g s ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ n g s) s := by
  have hmap : MapsTo (fun x => (x, u x, fderivWithin ℝ u s x)) s Ω := by
    intro x hx
    change (x, u x, fderivWithin ℝ u s x) ∈ Ω
    rw [fderivWithin_subset hst (hsD x hx)
      ((hut x (hst hx)).differentiableWithinAt (by norm_num))]
    exact huΩ (hst hx)
  refine ⟨?_, Schauder.exists_holderOnWith_iteratedFDerivWithin_firstJet_comp
    hs hc hsD hu hα hα1 hjet hΩ hmap hA⟩
  apply (hA.of_le (by simp)).comp _ hmap
  exact contDiffOn_id.prodMk ((hu.of_le (by simp)).prodMk (hu.fderivWithin hsD le_rfl))


theorem contDiffOn_halfDisk_of_semilinear_mixed_boundary
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P Q : F →L[ℝ] F) (hPQ : P + Q = ContinuousLinearMap.id ℝ F)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → F}
    (hf : ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hfi : ContDiffOn ℝ ∞ f {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    {K α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hDf : HolderOnWith K α (iteratedFDerivWithin ℝ 1 f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    {Ω : Set (ℂ × F × (ℂ →L[ℝ] F))} (hΩ : IsOpen Ω)
    (hfΩ : MapsTo (fun x => (x, f x, fderivWithin ℝ f
      {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} x)) {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Ω)
    {A : (ℂ × F × (ℂ →L[ℝ] F)) → F} (hA : ContDiffOn ℝ ∞ A Ω)
    (hfg : EqOn (Laplacian.laplacian f) (fun z => A (z, f z, fderiv ℝ f z))
      {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (hdir : ∀ x : ℝ, |x| ≤ R → P (f (x : ℂ)) = 0)
    (hneu : ∀ x : ℝ, |x| ≤ R →
      Q (fderivWithin ℝ f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} (x : ℂ) Complex.I) = 0) :
    ContDiffOn ℝ ∞ f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} ∧
      ∀ n : ℕ, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 1) f
        {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  let T : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  have hTD : UniqueDiffOn ℝ T := (halfDisk_geometry (hr.trans hrR)).2.1
  have hreg (n : ℕ) : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ContDiffOn ℝ (n + 1) f {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (n + 1) f
          {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
    induction n with
    | zero =>
      intro ρ hρ hρR
      have hsub : {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} ⊆ T :=
        fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩
      have hρD := (halfDisk_geometry hρ).2.1
      refine ⟨by simpa using hf.mono hsub, K, ?_⟩
      intro x hx y hy
      change edist (iteratedFDerivWithin ℝ 1 f _ x) (iteratedFDerivWithin ℝ 1 f _ y) ≤ _
      rw [iteratedFDerivWithin_subset hsub hρD hTD hf hx,
        iteratedFDerivWithin_subset hsub hρD hTD hf hy]
      exact hDf x (hsub hx) y (hsub hy)
    | succ n ih =>
      intro ρ hρ hρR
      let σ : ℝ := (ρ + R) / 2
      have hρσ : ρ < σ := by dsimp [σ]; linarith
      have hσR : σ < R := by dsimp [σ]; linarith
      have hσ : 0 < σ := hρ.trans hρσ
      obtain ⟨hfσ, C, hC⟩ := ih σ hσ hσR
      let S : Set ℂ := {z | ‖z‖ ≤ σ ∧ 0 ≤ z.im}
      have hsub : S ⊆ T := fun z hz => ⟨hz.1.trans hσR.le, hz.2⟩
      have hSC : Convex ℝ S := (halfDisk_geometry hσ).1
      have hSD : UniqueDiffOn ℝ S := (halfDisk_geometry hσ).2.1
      have hSK : IsCompact S := by
        apply (isCompact_closedBall (0 : ℂ) σ).of_isClosed_subset
          ((isClosed_le continuous_norm continuous_const).inter
            (isClosed_le continuous_const Complex.continuous_im))
        intro z hz
        simpa using hz.1
      let g := fun z => A (z, f z, fderivWithin ℝ f S z)
      obtain ⟨hg, D, hD⟩ := firstJet_forcing_data hSK hSC hSD hsub hfσ hf
        hα hα1.le hC hΩ hfΩ (hA.of_le (by norm_cast; exact le_top))
      have hSO : IsOpen {z : ℂ | ‖z‖ < σ ∧ 0 < z.im} :=
        (isOpen_lt continuous_norm (continuous_const (y := σ))).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)
      have hSi : {z : ℂ | ‖z‖ < σ ∧ 0 < z.im} ⊆
          {z : ℂ | ‖z‖ < R ∧ 0 < z.im} := fun z hz => ⟨hz.1.trans hσR, hz.2⟩
      have hIS : {z : ℂ | ‖z‖ < σ ∧ 0 < z.im} ⊆ S :=
        fun z hz => ⟨hz.1.le, hz.2.le⟩
      have hΔ : EqOn (Laplacian.laplacian f) g {z : ℂ | ‖z‖ < σ ∧ 0 < z.im} := by
        intro z hz
        dsimp only [g]
        rw [hfg (hSi hz), fderivWithin_eq_fderiv (hSD z (hIS hz))
          ((hfi z (hSi hz)).contDiffAt (mem_of_superset (hSO.mem_nhds hz) hSi)
            |>.differentiableAt (by simp))]
      have hN : ∀ x : ℝ, |x| ≤ σ → Q (fderivWithin ℝ f S (x : ℂ) Complex.I) = 0 := by
        intro x hx
        have hxS : (x : ℂ) ∈ S := by simpa [S] using hx
        rw [fderivWithin_subset hsub (hSD _ hxS)
          ((hf _ (hsub hxS)).differentiableWithinAt (by norm_num))]
        exact hneu x (hx.trans hσR.le)
      obtain ⟨hn, Dn, hDn⟩ := contDiffOn_succ_halfDisk_of_mixed_linear_boundary P Q hPQ hρ hρσ hfσ
        (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (contDiffOn_infty.mp hfi (n + 2)).mono hSi) hg hΔ
        (fun x hx => hdir x (hx.trans hσR.le)) hN hα hα1 hC hD
      refine ⟨hn.of_le (by norm_cast), Dn, ?_⟩
      simpa [Nat.add_assoc] using hDn
  refine ⟨contDiffOn_infty.mpr (fun n => (hreg n r hr hrR).1.of_le (by simp)),
    fun n => (hreg n r hr hrR).2⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/TangentialRegularity.lean ======
