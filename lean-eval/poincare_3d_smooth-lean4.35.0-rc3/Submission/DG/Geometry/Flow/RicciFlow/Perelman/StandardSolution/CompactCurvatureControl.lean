-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/ScalarODEComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactCurvatureControl.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointCurvatureBounds
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/ScalarODEComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

theorem scalar_ode_upper_bound_compact
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (T : ℝ) (hT : 0 ≤ T)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ) (v F : ℝ → ℝ)
    (hF : ContDiff ℝ 1 F)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun r => u r x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift G T X u t x ≤ F (u t x))
    (hode : ∀ t ∈ Icc 0 T, 0 < t → HasDerivWithinAt v (F (v t)) (Icc 0 T) t)
    (hinit : ∀ x : M, u 0 x ≤ v 0) :
    ∀ t ∈ Icc 0 T, ∀ x : M, u t x ≤ v t := by
  by_cases hp : 0 < T
  · let Q := fun a : ℝ => -F (-a)
    have hQ : ContDiff ℝ 1 Q := (hF.comp contDiff_id.neg).neg
    have hs := scalarWeakMaximumPrincipleValueSet_isCompact T
      (fun t x => -u t x) (fun t => -v t) hu.neg hv.neg
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
      hQ.locallyLipschitz.locallyLipschitzOn
    have hw (t : ℝ) (ht : t ∈ Icc 0 T) (htp : 0 < t) :
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (-(K : ℝ) * t) * (-u t x - -v t)) :=
      contMDiff_const.mul ((hspace t ht htp).neg.sub contMDiff_const)
    have hz (t : ℝ) (ht : t ∈ Icc 0 T) (htp : 0 < t) :
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => -u t x - -v t) :=
      (hspace t ht htp).neg.sub contMDiff_const
    apply scalar_weak_maximum_principle_ode_compare_subsolution G T hT X u v (fun a _ => F a) K
    · have he : Continuous (fun p : ℝ × M => Real.exp (-(K : ℝ) * p.1)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_fst)
      exact he.continuousOn.mul (hu.neg.sub (hv.neg.comp continuous_fst.continuousOn (fun _ h => h.1)))
    · exact fun t ht htpos x => (hw t ht htpos).mdifferentiableAt (by simp)
    · exact fun t ht htpos x => gradientFun_mdiffAt (G.metric t) (hw t ht htpos) x
    · exact fun t ht htpos x => (htime t ht htpos x).neg
    · exact fun t ht htpos => (hode t ht htpos).differentiableWithinAt.neg
    · exact fun t ht htpos x => (hspace t ht htpos).neg.mdifferentiableAt (by simp)
    · exact fun t ht htpos x => (hz t ht htpos).mdifferentiableAt (by simp)
    · exact fun t ht htpos x => gradientFun_mdiffAt (G.metric t) (hz t ht htpos) x
    · intro t ht htpos x
      rw [parabolic_neg G T X u t x (htime t ht htpos x)
        (fun y => (hspace t ht htpos).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (G.metric t) (hspace t ht htpos) x)]
      simpa only [neg_neg] using neg_le_neg (hheat t ht htpos x)
    · intro t ht htpos
      have hh := (hode t ht htpos).neg.derivWithin ((uniqueDiffOn_Icc hp) t ht)
      simp only [neg_neg]
      convert hh using 1
    · exact hinit
    · exact fun _ _ => hK
  · have hz : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa only [ht0] using hinit x

theorem scalar_quadratic_reaction_bound_compact
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (T : ℝ) (hT : 0 ≤ T)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) (hsmall : c * (A + 1) * T ≤ 1 / 2)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun r => u r x) (Icc 0 T) t)
    (hspace : ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      parabolicOperatorWithDrift G T X u t x ≤ c * (u t x + 1) ^ 2)
    (hinit : ∀ x : M, u 0 x ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x : M, u t x ≤ 2 * A + 1 := by
  let v := fun t : ℝ => (A + 1) / (1 - c * (A + 1) * t) - 1
  have hden (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < 1 - c * (A + 1) * t := by
    have hh := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc (by linarith : 0 ≤ A + 1))
    linarith
  have hv : ContinuousOn v (Icc 0 T) :=
    (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun t ht => (hden t ht).ne')).sub continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt v (c * (v t + 1) ^ 2) (Icc 0 T) t := by
    have hlinear : HasDerivAt (fun r : ℝ => 1 - c * (A + 1) * r) (-(c * (A + 1))) t := by
      have hh := (hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_id t).const_mul (c * (A + 1)))
      simp only [zero_sub, mul_one] at hh
      convert hh using 1
      all_goals rfl
    have hh := ((hasDerivAt_const t (A + 1)).div hlinear (hden t ht).ne').sub_const 1
    have he : (0 * (1 - c * (A + 1) * t) - (A + 1) * -(c * (A + 1))) /
        (1 - c * (A + 1) * t) ^ 2 = c * (v t + 1) ^ 2 := by
      dsimp only [v]
      rw [sub_add_cancel, div_pow]
      ring
    rw [he] at hh
    exact hh.hasDerivWithinAt
  have hb := scalar_ode_upper_bound_compact G T hT X u v (fun z => c * (z + 1) ^ 2)
    (contDiff_const.mul ((contDiff_id.add contDiff_const).pow 2)) hu hv htime hspace hheat
    (fun t ht _ => hd t ht) (by simpa only [v, mul_zero, sub_zero, div_one, add_sub_cancel_right] using hinit)
  intro t ht x
  apply (hb t ht x).trans
  have hs : c * (A + 1) * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc (by linarith : 0 ≤ A + 1))).trans hsmall
  have hvb : (A + 1) / (1 - c * (A + 1) * t) ≤ 2 * (A + 1) := by
    apply (div_le_iff₀ (hden t ht)).mpr
    nlinarith
  dsimp only [v]
  linarith
end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/ScalarODEComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactCurvatureControl.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

def compactCurvatureControlTime (n : ℕ) (K : ℝ) : ℝ :=
  1 / (2 * (rmTowerCost n 0 + 1) * (K ^ 2 + 1))

theorem compactCurvatureControlTime_pos (n : ℕ) (K : ℝ) :
    0 < compactCurvatureControlTime n K := by
  have hc := rmTowerCost_nonneg n 0
  unfold compactCurvatureControlTime
  positivity

theorem compactCurvatureControlTime_reaction_bound (n : ℕ) (K T : ℝ)
    (hT : T ≤ compactCurvatureControlTime n K) :
    rmTowerCost n 0 * (K ^ 2 + 1) * T ≤ 1 / 2 := by
  have hc := rmTowerCost_nonneg n 0
  apply (mul_le_mul_of_nonneg_left hT (mul_nonneg hc (by positivity))).trans
  unfold compactCurvatureControlTime
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (rmTowerCost n 0 + 1) * (K ^ 2 + 1))).mpr
  nlinarith [sq_nonneg K]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

private theorem curvature_bound_regular (T : ℝ) (hT : 0 < T) (K : ℝ)
    (hsmall : rmTowerCost (Module.finrank ℝ E) 0 * (K ^ 2 + 1) * T ≤ 1 / 2)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hreg : ∀ t ∈ Icc 0 T, 0 < t → t ∈ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hinit : ∀ x : M, Real.sqrt (normSq0S (S.base.metric 0) x 4 (metricRm04 (S.base.metric 0) x)) ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤
        Real.sqrt (2 * K ^ 2 + 1) := by
  let u := nablaKRm04NormSqIntrinsic S 0
  let c := rmTowerCost (Module.finrank ℝ E) 0
  have hc : 0 ≤ c := rmTowerCost_nonneg _ _
  have hg := hgram
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ) := by
    have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
      (uniqueDiffOn_Icc hT) hg 0).continuousOn
    apply hh.congr
    intro p _
    dsimp only [u]
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm_eq_iterCov]
    rfl
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) (hp : 0 < t) (x : M) :
      DifferentiableWithinAt ℝ (fun r => u r x) (Icc 0 T) t := by
    obtain ⟨d, hd, _⟩ := towerHeatBoundOn_of_solution S hS 0 ⟨t, hreg t ht hp⟩ x
    exact (hd.mono hslab).differentiableWithinAt
  have hheat (t : ℝ) (ht : t ∈ Icc 0 T) (hp : 0 < t) (x : M) :
      parabolicOperatorWithDrift (flowG S) T (fun _ _ => 0) u t x ≤ c * (u t x + 1) ^ 2 := by
    obtain ⟨d, hd, hle⟩ := towerHeatBoundOn_of_solution S hS 0 ⟨t, hreg t ht hp⟩ x
    have hderiv := (hd.mono hslab).derivWithin ((uniqueDiffOn_Icc hT) t ht)
    rw [parabolicOperatorWithDrift_eq, hderiv, heatOperatorWithDrift_zero_drift]
    change d - nablaKNormLap S 0 t x ≤ _
    have hnonneg : 0 ≤ u t x := nablaKRm04NormSqIntrinsic_nonneg S 0 t x
    have hs := Real.sq_sqrt hnonneg
    have hroot : Real.sqrt (u t x) ≤ u t x + 1 := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith [sq_nonneg (u t x)]
    have hr : towerReactionSum (nablaKRm04NormSqIntrinsic S) c 0 t x =
        c * u t x * Real.sqrt (u t x) := by
      simp only [towerReactionSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_zero]
      change c * Real.sqrt (u t x) * Real.sqrt (u t x) * Real.sqrt (u t x) = _
      calc
        _ = c * (Real.sqrt (u t x)) ^ 2 * Real.sqrt (u t x) := by ring
        _ = _ := by rw [hs]
    change d ≤ nablaKNormLap S 0 t x +
      (-2 * nablaKRm04NormSqIntrinsic S 1 t x + towerReactionSum (nablaKRm04NormSqIntrinsic S) c 0 t x) at hle
    rw [hr] at hle
    have hm := mul_le_mul_of_nonneg_left hroot (mul_nonneg hc hnonneg)
    have hnext := nablaKRm04NormSqIntrinsic_nonneg S 1 t x
    nlinarith [mul_nonneg hc (show 0 ≤ u t x + 1 by linarith)]
  have hb := DifferentialGeometry.Analysis.scalar_quadratic_reaction_bound_compact (flowG S) T hT.le (fun _ _ => 0) u c (K ^ 2)
    hc (sq_nonneg K) hsmall hu htime (fun t _ _ => nablaKNorm_smooth S t 0) hheat ?_
  · intro t ht x
    have hh := Real.sqrt_le_sqrt (hb t ht x)
    simp only [u, nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero] at hh
    convert hh using 1
    all_goals rfl
  · intro x
    have hh := (Real.sqrt_le_iff.mp (hinit x)).2
    simp only [u, nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero]
    convert hh using 1
    all_goals rfl

theorem curvature_bound_from_initial_compact (T : ℝ) (hT : 0 ≤ T) (K : ℝ)
    (hcontrol : T ≤ compactCurvatureControlTime (Module.finrank ℝ E) K)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hinit : ∀ x : M, Real.sqrt (normSq0S (S.base.metric 0) x 4 (metricRm04 (S.base.metric 0) x)) ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤
        Real.sqrt (2 * K ^ 2 + 1) := by
  by_cases hp : 0 < T
  · intro t ht x
    have hb : ∀ r ∈ Ico 0 T,
        Real.sqrt (normSq0S (S.base.metric r) x 4 (metricRm04 (S.base.metric r) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) := by
      intro r hr
      let τ := (r + T) / 2
      have hτ : 0 < τ := by dsimp only [τ]; linarith [hr.1]
      have hτT : τ < T := by dsimp only [τ]; linarith [hr.2]
      have hrτ : r ≤ τ := by dsimp only [τ]; linarith [hr.2]
      have hsub : Icc 0 τ ⊆ Icc 0 T := fun q hq => ⟨hq.1, hq.2.trans hτT.le⟩
      exact curvature_bound_regular τ hτ K
        (compactCurvatureControlTime_reaction_bound _ K τ (hτT.le.trans hcontrol)) D S hS
        (hsub.trans hslab) (fun q hq hqp => hregular ⟨hqp, hq.2.trans_lt hτT⟩)
        (fun x₀ i j => (hgram x₀ i j).mono (prod_mono hsub subset_rfl)) hinit r ⟨hr.1, hrτ⟩ x
    have hc : ContinuousOn (fun r =>
        Real.sqrt (normSq0S (S.base.metric r) x 4 (metricRm04 (S.base.metric r) x))) (Icc 0 T) := by
      have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
        (uniqueDiffOn_Icc hp) hgram 0).continuousOn.sqrt
      have hmap : Continuous (fun r : ℝ => (r, x)) := continuous_id.prodMk continuous_const
      have he := hh.comp hmap.continuousOn (fun r hr => ⟨hr, mem_univ x⟩)
      convert he using 1
      all_goals rfl
    have hcl : closure (Ico 0 T) = Icc 0 T := closure_Ico hp.ne
    rw [← hcl] at hc
    exact le_on_closure hb hc continuousOn_const (by rw [hcl]; exact ht)
  · have hz : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have hh : |K| ≤ Real.sqrt (2 * K ^ 2 + 1) := by
      simpa only [Real.sqrt_sq_eq_abs] using
        Real.sqrt_le_sqrt (show K ^ 2 ≤ 2 * K ^ 2 + 1 by nlinarith [sq_nonneg K])
    exact (hinit x).trans ((le_abs_self K).trans hh)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactCurvatureControl.lean ======
