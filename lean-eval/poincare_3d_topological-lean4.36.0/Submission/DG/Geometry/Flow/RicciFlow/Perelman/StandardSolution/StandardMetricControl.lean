-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShorterMetricTimeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardMetricControl.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialMetricTimeBounds
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Self
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointMixedBounds
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShorterMetricTimeBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem zero_norm_bound (g gRef : SmoothRiemannianMetric I M) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (he : MetricUniformEquivalentOn univ gRef g Λ) (x : M) :
    metricCovDerivNorm 0 g gRef x ≤ Real.sqrt (Λ ^ 2) * Real.sqrt (Module.finrank ℝ E) := by
  classical
  have hsymm := metricUniformEquivalentOn_symm he
  have hc := sqrt_normSq0S_le_of_metric_equiv (g := g) (h := gRef) x 2 hΛ
    (fun v => hsymm.2 x (mem_univ x) v) (metricTensor0S g x)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  have hinv : MetricInverseInBasis g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have hh := metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa only [identityInvMetric, diagonalInvMetric] using hh i j
  have hcard := normSq0S_metricTensor0S_eq_card g basis
    (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hinv
  rw [Fintype.card_fin, show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at hcard
  have hz : metricCovDerivNorm 0 g gRef x = Real.sqrt (normSq0S gRef x 2 (metricTensor0S g x)) := by
    change Real.sqrt (normSq0S gRef x 2 (metricTensorField g x)) = _
    have heq : metricTensorField g x = metricTensor0S g x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [heq]
  rw [hz]
  simpa only [hcard] using hc

private theorem time_constant_mono (C B s T A : ℝ) (hsT : s ≤ T) :
    metricCovOrderEvolutionConstant C B s A ≤ metricCovOrderEvolutionConstant C B T A := by
  unfold metricCovOrderEvolutionConstant metricCovOrderEvolutionAlpha metricCovOrderEvolutionBeta
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hsT (by positivity)
  · positivity

private theorem exists_shorter_spatial_bounds (T Λ : ℝ) (hΛ : 1 ≤ Λ)
    (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)) →
        ∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N := by
  classical
  let Good := fun (D : RealTimeInterval) (θ : ℝ) (S : SolutionOn (I := I) (M := M) D) =>
    IsSolutionOn S ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Icc 0 θ,
        MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) ∧
      ∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)
  have hb : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, Good D θ S →
        ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N = 0
      · subst N
        exact ⟨Real.sqrt (Λ ^ 2) * Real.sqrt (Module.finrank ℝ E), by positivity,
          fun D θ _ _ _ S hS t ht x => zero_norm_bound _ _ Λ hΛ (hS.2.2.1 t ht) x⟩
      · let Cg := fun r => if hr : r < N then (ih r hr).choose else 0
        have hCg (r : ℕ) (hr : r < N) : 0 ≤ Cg r ∧
            ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
            ∀ S : SolutionOn (I := I) (M := M) D, Good D θ S →
              ∀ t ∈ Icc 0 θ, ∀ x : M,
                metricCovDerivNorm r (S.base.metric t) (S.base.metric 0) x ≤ Cg r := by
          simpa only [Cg, dite_eq_left hr] using (ih r hr).choose_spec
        let cf := ricTowerCoeffs (Module.finrank ℝ E) N Λ Cg (κ N)
        refine ⟨metricCovOrderEvolutionConstant cf.slope cf.offset T 0, Real.sqrt_nonneg _, ?_⟩
        intro D θ hθ hθT hreg S hS t ht x
        obtain ⟨hSol, hgram, hequiv, hShi⟩ := hS
        have hh := metricCovOrderBound_stage_closed S hSol θ hθ hreg hgram (S.base.metric 0)
          univ isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ hequiv Cg
          (fun r _ hr s hs y _ => (hCg r hr).2 D θ hθ hθT hreg S ⟨hSol, hgram, hequiv, hShi⟩ s hs y)
          (κ N) (hκ N) (hShi N) 0 le_rfl (by
            intro y _
            obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
            rw [covNorm_self_succ (S.base.metric 0) r y]) t ht x (mem_univ x)
        exact hh.trans (time_constant_mono cf.slope cf.offset θ T 0 hθT)
  choose C hC hbound using hb
  exact ⟨C, hC, fun D θ hθ hθT hreg S hS hgram hequiv hShi N t ht x =>
    hbound N D θ hθ hθT hreg S ⟨hS, hgram, hequiv, hShi⟩ t ht x⟩

omit [CompleteSpace E] [I.Boundaryless] in
private theorem reference_ricci_zero_bound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (gRef : SmoothRiemannianMetric I M)
    (t Λ κ : ℝ) (hΛ : 1 ≤ Λ)
    (he : MetricUniformEquivalentOn univ gRef (S.base.metric t) Λ)
    (x : M)
    (hRic : Real.sqrt (normSq0S (S.base.metric t) x 2
      (ricCovTower (S.base.metric t) (S.base.metric t) 0 x)) ≤ κ) :
    Real.sqrt (normSq0S gRef x 2
      (nablaRicReal (fun _ s => S.base.metric s) gRef 0 0 t x)) ≤ Λ * κ := by
  have hh := sqrt_normSq0S_le_of_metric_equiv (g := S.base.metric t) (h := gRef) x 2 hΛ
    (fun v => (metricUniformEquivalentOn_symm he).2 x (mem_univ x) v)
    (nablaRicReal (fun _ s => S.base.metric s) gRef 0 0 t x)
  rw [Real.sqrt_sq (le_trans (by norm_num : (0 : ℝ) ≤ 1) hΛ)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hRic (le_trans (by norm_num) hΛ))

private theorem reference_metric_interior_evolution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (gRef : SmoothRiemannianMetric I M) (a : ℕ) {s : ℝ} (hs : s ∈ D.regular)
    (x : M) (v : Fin (a + 2) → TangentSpace I x) :
    HasDerivAt (fun r => metricCovDeriv (S.base.metric r) gRef a x v)
      (((-2 : ℝ) • nablaRicReal (fun _ t => S.base.metric t) gRef a 0 s x) v) s := by
  have hwin : ∀ _i : ℕ, Icc s s ⊆ D.regular := by
    intro _ r hr
    have he : r = s := le_antisymm hr.2 hr.1
    exact he ▸ hs
  exact hevComp_of_solutions (I := I) (N := a) (gRef := gRef)
    (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl) hwin
    (fun _ => solutionTowerSwap_regularity gRef S hS a (fun {t} ht => D.regular_isOpen.mem_nhds ht))
    0 x s ⟨le_rfl, le_rfl⟩ v

theorem exists_uniform_shorter_initial_metric_time_bounds
    (T Λ : ℝ) (hΛ : 1 ≤ Λ) (κ : ℕ → ℝ) (hκ : ∀ N, 0 ≤ κ N) :
    ∃ C L : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ (D : RealTimeInterval) (θ : ℝ), 0 ≤ θ → θ ≤ T → Ioo 0 θ ⊆ D.regular →
      ∀ S : SolutionOn (I := I) (M := M) D, IsSolutionOn S →
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
        (∀ t ∈ Icc 0 θ,
          MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ) →
        (∀ N : ℕ, MovingShiBoundOn univ 0 θ (fun _ t => S.base.metric t) N (κ N)) →
        (∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricCovDerivNorm N (S.base.metric t) (S.base.metric 0) x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ, ∀ x : M,
          metricDerivNorm N (S.base.metric s) (S.base.metric t) (S.base.metric 0) x ≤ L N * |s - t| := by
  obtain ⟨C, hC, hCbound⟩ := exists_shorter_spatial_bounds (I := I) (M := M) T Λ hΛ κ hκ
  let cf := fun N => ricTowerCoeffs (Module.finrank ℝ E) N Λ C (κ N)
  let L := fun N => if N = 0 then 2 * Λ * κ 0 else 2 * ((cf N).slope * C N + (cf N).offset)
  have hL (N : ℕ) : 0 ≤ L N := by
    by_cases hN : N = 0
    · simp only [L, ite_eq_left hN]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) hΛ)) (hκ 0)
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      simp only [L, ite_eq_right hN]
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc.1 (hC N)) hc.2)
  refine ⟨C, L, hC, hL, ?_⟩
  intro D θ hθ hθT hreg S hS hgram hequiv hShi
  have hnorm := hCbound D θ hθ hθT hreg S hS hgram hequiv hShi
  refine ⟨hnorm, ?_⟩
  intro N s hs t ht x
  let Ev := fun r (y : M) => (-2 : ℝ) •
    nablaRicReal (fun _ u => S.base.metric u) (S.base.metric 0) N 0 r y
  have hev : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 θ, ∀ v : Fin (N + 2) → TangentSpace I y,
      HasDerivAt (fun u => metricCovDeriv (S.base.metric u) (S.base.metric 0) N y v) (Ev r y v) r :=
    fun y _ r hr v => reference_metric_interior_evolution S hS (S.base.metric 0) N (hreg hr) y v
  have hEv : ∀ y ∈ (univ : Set M), ∀ r ∈ Ioo 0 θ,
      Real.sqrt (normSq0S (S.base.metric 0) y (N + 2) (Ev r y)) ≤ L N := by
    intro y _ r hr
    have hrc : r ∈ Icc 0 θ := Ioo_subset_Icc_self hr
    dsimp only [Ev]
    rw [sqrt_normSq0S_smul, show |(-2 : ℝ)| = 2 by norm_num]
    by_cases hN : N = 0
    · subst N
      simp only [L, ite_eq_left rfl]
      have hh := reference_ricci_zero_bound S (S.base.metric 0) r Λ (κ 0) hΛ (hequiv r hrc) y
        (hShi 0 0 le_rfl 0 r hrc y (mem_univ y))
      nlinarith
    · have hc := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ C (κ N) hΛ (hκ N)
      have hh := ric_bound_field_on (I := I) (gSeq := fun _ u => S.base.metric u)
        (gRef := S.base.metric 0) isOpen_univ N (Nat.one_le_iff_ne_zero.mpr hN) Λ hΛ
        (fun _ => hequiv) C (fun a _ _ _ u hu z _ => hnorm a u hu z) (κ N) (hκ N) (hShi N)
        0 r hrc y (mem_univ y)
      have hh' := hh.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hnorm N r hrc y) hc.1) le_rfl)
      simp only [L, ite_eq_right hN]
      exact mul_le_mul_of_nonneg_left hh' (by norm_num)
  exact metricDerivNorm_le_of_closed_evolution S.base.metric 0 θ hgram (S.base.metric 0)
    N Ev univ (L N) (hL N) hev hEv s hs t ht x (mem_univ x)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShorterMetricTimeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardMetricControl.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem initial_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓡 3) (M := E3) D) (τ α K : ℝ) (hτ : 0 ≤ τ)
    (hτα : τ ≤ α) (hK : 0 ≤ K)
    (hpde : ∀ t ∈ Icc 0 τ, ∀ (x : E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun r => (S.base.metric r).inner x v w)
        (-2 * ricciTensor (S.base.metric t) x v w) (Ici 0) t)
    (hRm : ∀ t ∈ Icc 0 τ, ∀ x : E3,
      normSq0S (S.base.metric t) x 4 (nablaKRm04Field S t 0 x) ≤ K ^ 2) :
    ∀ t ∈ Icc 0 τ, MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t)
      (Real.exp (18 * K * α)) := by
  have hα : 0 ≤ α := hτ.trans hτα
  let Λ := Real.exp (18 * K * α)
  have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have hric (t : ℝ) (ht : t ∈ Icc 0 τ) (x : E3) (v : TangentSpace (𝓡 3) x) :
      |ricciTensor (S.base.metric t) x v v| ≤ (9 * K) * (S.base.metric t).inner x v v := by
    have hh := ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hRm t ht x)
    simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
      Real.sqrt_sq (hK), show (3 : ℝ) ^ 2 = 9 by norm_num] using hh
  have hequiv (t : ℝ) (ht : t ∈ Icc 0 τ) :
      MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t) Λ := by
    refine ⟨hΛ, ?_⟩
    intro x _ v
    have hh := metricEquiv_Icc S.base.metric
      (fun s hs y u w => (hpde s hs y u w).mono Icc_subset_Ici_self) hric t ht x v
    simp only [sub_zero, show (2 : ℝ) * (9 * K) = 18 * K by ring] at hh
    have hscale : 18 * K * t ≤ 18 * K * α :=
      mul_le_mul_of_nonneg_left (ht.2.trans hτα) (by positivity)
    have hn : 0 ≤ (S.base.metric 0).inner x v v := by
      by_cases hv : v = 0
      · simp only [hv, map_zero, le_refl]
      · exact ((S.base.metric 0).pos x v hv).le
    constructor
    · have he : Λ⁻¹ ≤ Real.exp (-(18 * K * t)) := by
        rw [show Λ⁻¹ = Real.exp (-(18 * K * α)) from (Real.exp_neg _).symm]
        exact Real.exp_le_exp.mpr (neg_le_neg hscale)
      exact (mul_le_mul_of_nonneg_right he hn).trans hh.1
    · exact hh.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hscale) hn)
  exact hequiv

theorem standard_metric_bounds_on_shorter_windows
    (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : PartialStandardSolution, ∀ θ : ℝ, 0 ≤ θ → θ ≤ T →
        ENNReal.ofReal θ < S.lifetime →
        (∀ t ∈ Icc 0 θ, ∀ x : E3,
          Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K) →
        (∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn univ
          DifferentialGeometry.PDE.RicciFlow.StandardCap.metric (S.metric t) Λ) ∧
        (∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : E3,
          metricCovDerivNorm N (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ, ∀ x : E3,
          metricDerivNorm N (S.metric s) (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤
            L N * |s - t| := by
  obtain ⟨A, _, hA⟩ := standard_initial_curvature_derivative_bounds
  let V := fun N => completeCurvatureEndpointBound (Module.finrank ℝ E3) N T K A
  let κ := fun N => Real.sqrt (∑ k ∈ Finset.range (N + 1),
    (3 : ℝ) ^ ((2 + k) + 2) * (V N) ^ 2)
  have hκ (N : ℕ) : 0 ≤ κ N := Real.sqrt_nonneg _
  let Λ := Real.exp (18 * K * T)
  have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
  obtain ⟨C, L, hC, hL, hmetric⟩ := exists_uniform_shorter_initial_metric_time_bounds
    (I := 𝓡 3) (M := E3) T Λ hΛ κ hκ
  refine ⟨Λ, hΛ, C, L, hC, hL, ?_⟩
  intro S θ hθ hθα hθl hRm
  have hslab : Icc 0 θ ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos θ hθ).mpr hθl
  have hreg : Ioo 0 θ ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    intro s hs
    exact (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos s).mpr
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hθl⟩
  have hgram := chartGram_contMDiffOn_of_cartesian S.metric (Icc 0 θ)
    (S.smooth.mono (prod_mono hslab subset_rfl))
  have he := initial_comparison S.toSolutionOn θ T K hθ hθα hK
    (fun t ht => S.equation t (hslab ht))
    (fun t ht x => (Real.sqrt_le_iff.mp (hRm t ht x)).2)
  have hjet (N k : ℕ) (hk : k ≤ N) (t : ℝ) (ht : t ∈ Icc 0 θ) (x : E3) :
      Real.sqrt (nablaKRm04NormSqIntrinsic S.toSolutionOn k t x) ≤ V N := by
    have hh := curvature_endpoint_bound_complete_terminal θ hθ N K hK A
      (lifetimeInterval S.lifetime S.lifetime_pos) S.toSolutionOn S.isSolutionOn
      (S.complete 0 (hslab ⟨le_rfl, hθ⟩)) hslab hreg hgram
      (hRm) (fun j _ y => hA S j y) k hk t ht x
    exact hh.trans (completeCurvatureEndpointBound_mono_time _ N θ T K A hK hθ hθα)
  have hShi (N : ℕ) : MovingShiBoundOn univ 0 θ (fun _ t => S.metric t) N (κ N) := by
    intro k hk _i t ht x _
    apply Real.sqrt_le_sqrt
    have hRm := (Real.sqrt_le_iff.mp (hjet N k hk t ht x)).2
    have hh := ricTower_normSq_le S.toSolutionOn t k x
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left hRm (by positivity))).trans
    have hsum : (3 : ℝ) ^ ((2 + k) + 2) * (V N) ^ 2 ≤
        ∑ j ∈ Finset.range (N + 1), (3 : ℝ) ^ ((2 + j) + 2) * (V N) ^ 2 :=
      Finset.single_le_sum (s := Finset.range (N + 1)) (a := k)
        (f := fun j : ℕ => (3 : ℝ) ^ ((2 + j) + 2) * (V N) ^ 2) (fun j _ => mul_nonneg (by positivity) (sq_nonneg (V N)))
        (Finset.mem_range.mpr (by omega))
    exact hsum
  have hm := hmetric (lifetimeInterval S.lifetime S.lifetime_pos) θ hθ hθα hreg
    S.toSolutionOn S.isSolutionOn hgram he hShi
  have hecap : ∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn univ
      DifferentialGeometry.PDE.RicciFlow.StandardCap.metric (S.metric t) Λ := by
    simpa only [PartialStandardSolution.toSolutionOn_metric, S.initial] using he
  refine ⟨hecap, ?_⟩
  simpa only [PartialStandardSolution.toSolutionOn_metric, S.initial] using hm

theorem standard_uniform_fixed_cap_metric_bounds :
    ∃ α : ℝ, 0 < α ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : PartialStandardSolution, ∀ θ : ℝ, 0 ≤ θ → θ ≤ α →
        ENNReal.ofReal θ < S.lifetime →
        (∀ t ∈ Icc 0 θ, MetricUniformEquivalentOn univ
          DifferentialGeometry.PDE.RicciFlow.StandardCap.metric (S.metric t) Λ) ∧
        (∀ N : ℕ, ∀ t ∈ Icc 0 θ, ∀ x : E3,
          metricCovDerivNorm N (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ, ∀ x : E3,
          metricDerivNorm N (S.metric s) (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤
            L N * |s - t| := by
  obtain ⟨α, hα, K, hK, hcurv⟩ := standard_uniform_initial_curvature_control
  obtain ⟨Λ, hΛ, C, L, hC, hL, hb⟩ :=
    standard_metric_bounds_on_shorter_windows α K hα.le hK.le
  exact ⟨α, hα, Λ, hΛ, C, L, hC, hL, fun S θ hθ hθα hθl =>
    hb S θ hθ hθα hθl (hcurv S θ hθ hθα hθl)⟩

theorem standard_metric_bounds_before_endpoint
    (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ C L : ℕ → ℝ,
      (∀ N, 0 ≤ C N) ∧ (∀ N, 0 ≤ L N) ∧
      ∀ S : PartialStandardSolution, ENNReal.ofReal T ≤ S.lifetime →
        (∀ t ∈ Ico 0 T, ∀ x : E3,
          Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K) →
        (∀ t ∈ Ico 0 T, MetricUniformEquivalentOn univ
          DifferentialGeometry.PDE.RicciFlow.StandardCap.metric (S.metric t) Λ) ∧
        (∀ N : ℕ, ∀ t ∈ Ico 0 T, ∀ x : E3,
          metricCovDerivNorm N (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤ C N) ∧
        ∀ N : ℕ, ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x : E3,
          metricDerivNorm N (S.metric s) (S.metric t) DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x ≤
            L N * |s - t| := by
  obtain ⟨Λ, hΛ, C, L, hC, hL, hb⟩ := standard_metric_bounds_on_shorter_windows T K hT hK
  refine ⟨Λ, hΛ, C, L, hC, hL, ?_⟩
  intro S hTS hRm
  have hw (θ : ℝ) (hθ : θ ∈ Ico 0 T) := hb S θ hθ.1 hθ.2.le
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hθ.1).mpr hθ.2 |>.trans_le hTS)
    (fun t ht => hRm t ⟨ht.1, ht.2.trans_lt hθ.2⟩)
  refine ⟨fun t ht => (hw t ht).1 t ⟨ht.1, le_rfl⟩,
    fun N t ht x => (hw t ht).2.1 N t ⟨ht.1, le_rfl⟩ x, ?_⟩
  intro N s hs t ht x
  exact (hw (max s t) ⟨hs.1.trans (le_max_left _ _), max_lt hs.2 ht.2⟩).2.2 N
    s ⟨hs.1, le_max_left _ _⟩ t ⟨ht.1, le_max_right _ _⟩ x
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardMetricControl.lean ======
