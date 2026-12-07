-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/LipschitzApproximation.lean, DifferentialGeometry/Geometry/Metric/Approximation/LocalLipschitz.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Lipschitz
import Submission.DG.Analysis.Calculus.LipschitzConvolution
import Submission.DG.Geometry.Metric.EuclideanChart
import Submission.DG.Geometry.Metric.ChartLipschitz.DistanceComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/LipschitzApproximation.lean ======
section


open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem LipschitzOnWith.exists_contDiff_lipschitz_approx
    {f : E → ℝ} {s : Set E} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith C g ∧
      ∀ x ∈ s, dist (g x) (f x) < ε := by
  obtain ⟨F, hF, hEq⟩ := hf.extend_real
  obtain ⟨g, hg, hgL, hlim⟩ := hF.exists_contDiff_lipschitz_tendstoUniformly
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hlim ε hε).exists
  refine ⟨g n, hg n, hgL n, ?_⟩
  intro x hx
  rw [hEq hx]
  exact (dist_comm (g n x) (F x)).trans_lt (hn x)
end
-- ====== end DifferentialGeometry/Analysis/Calculus/LipschitzApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Approximation/LocalLipschitz.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem norm_mvfderiv_model_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : F → ℝ} {C : ℝ≥0} (hq : LipschitzWith C q) (z : F)
    (v : TangentSpace 𝓘(ℝ, F) z) :
    |mvfderiv (I := 𝓘(ℝ, F)) q z v| ≤ (C : ℝ) * ‖(v : F)‖ := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change |fderiv ℝ q z (v : F)| ≤ (C : ℝ) * ‖(v : F)‖
  calc
    _ ≤ ‖fderiv ℝ q z‖ * ‖(v : F)‖ := by
      exact (fderiv ℝ q z).le_opNorm (v : F)
    _ ≤ (C : ℝ) * ‖(v : F)‖ :=
      mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg _)


theorem exists_contMDiffOn_approx_of_riemannian_lipschitz [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) (p : M) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ ∀ ε : ℝ, 0 < ε →
      ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U ∧
        (∀ x ∈ U, |u x - f x| < ε) ∧
        ∀ x ∈ U, ∀ v : TangentSpace I x,
          |mvfderiv (I := I) u x v| ≤ 2 * Real.sqrt (g.inner x v v) := by
  let K : ℝ≥0 := 4 / 3
  have hK : (1 : ℝ) < K := by norm_num [K]
  obtain ⟨U₀, hp₀, hsrc, hdist⟩ := exists_open_riemannianEDistOf_comparison g p hK
  have hforward := eventually_norm_mfderiv_metricChartEuclideanEquiv_extChartAt_le g p hK
  obtain ⟨V, hV, hopenV, hpV⟩ := mem_nhds_iff.mp hforward
  let U : TopologicalSpace.Opens M := ⟨(U₀ : Set M) ∩ V, U₀.isOpen.inter hopenV⟩
  let A := metricChartEuclideanEquiv g p
  let φ := extChartAt I p
  let Φ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => A (φ x)
  let Ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := fun z => φ.symm (A.symm z)
  have hinv (x : M) (hx : x ∈ U) : Ψ (Φ x) = x := by
    dsimp only [Ψ, Φ]
    rw [A.symm_apply_apply]
    exact φ.left_inv (by simpa only [φ, extChartAt_source] using hsrc hx.1)
  have hΦsmooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Φ U := by
    exact A.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono (fun _ hx => hsrc hx.1))
  have hlip : LipschitzOnWith K (f ∘ Ψ) (Φ '' (U : Set M)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hinv x hx, hinv y hy]
    calc
      edist (f x) (f y) ≤ riemannianEDistOf g x y := hf x y
      _ ≤ (K : ℝ≥0∞) * edist (Φ x) (Φ y) := by
        rw [show edist (Φ x) (Φ y) = _ from edist_metricChartEuclideanEquiv g p x y]
        simpa only [ENNReal.ofReal_coe_nnreal] using (hdist x hx.1 y hy.1).2
  refine ⟨U, ⟨hp₀, hpV⟩, ?_⟩
  intro ε hε
  obtain ⟨q, hq, hqLip, hqapprox⟩ := hlip.exists_contDiff_lipschitz_approx hε
  refine ⟨q ∘ Φ, hq.contMDiff.comp_contMDiffOn hΦsmooth, ?_, ?_⟩
  · intro x hx
    have h := hqapprox (Φ x) ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, hinv x hx, Real.dist_eq] using h
  · intro x hx v
    have hPhiDiff := (hΦsmooth x hx).contMDiffAt (U.isOpen.mem_nhds hx)
    rw [mvfderiv_comp_apply x
      (hq.contMDiff.mdifferentiableAt (by simp)) (hPhiDiff.mdifferentiableAt (by simp))]
    have hbound := norm_mvfderiv_model_le hqLip (Φ x)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v)
    have hfwd := (hV hx.2).2 v
    change ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v‖ ≤
      (K : ℝ) * Real.sqrt (g.inner x v v) at hfwd
    refine hbound.trans ((mul_le_mul_of_nonneg_left hfwd K.coe_nonneg).trans ?_)
    calc
      (K : ℝ) * ((K : ℝ) * Real.sqrt (g.inner x v v)) =
          (16 / 9 : ℝ) * Real.sqrt (g.inner x v v) := by norm_num [K]; ring
      _ ≤ 2 * Real.sqrt (g.inner x v v) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end DifferentialGeometry.Geometry.Metric

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Approximation/LocalLipschitz.lean ======
