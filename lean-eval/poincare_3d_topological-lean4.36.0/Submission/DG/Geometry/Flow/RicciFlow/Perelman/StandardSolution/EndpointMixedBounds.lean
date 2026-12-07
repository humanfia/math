-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/TimeJet/CompleteEndpointTower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ExpressionBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointTimeExpressions.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteCurvatureBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TerminalSpatialBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointMixedBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Analysis.Elliptic.Barrier.SupportComparison
import Submission.DG.Analysis.Parabolic.Energy.CutoffEnergy
import Submission.DG.Analysis.Calculus.TimeJet.EndpointTower
import Submission.DG.Analysis.Parabolic.Bernstein.Cutoff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TimeExpression
import Submission.DG.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Scaling
import Submission.DG.Geometry.Connection.MetricTrace.NormBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureBounds
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointCurvatureBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/TimeJet/CompleteEndpointTower.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis

def completeEndpointTowerBound (c K T : ℝ) (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => K ^ 2
  | n + 1 =>
    let L := completeEndpointTowerBound c K T A n
    let a := ((n + 2 : ℕ) : ℝ) * c * (K + L)
    let b := ((n + 1 : ℕ) : ℝ) * c * (K + L) * (L + 1)
    L + Real.exp (a * T) *
      (A (n + 1) ^ 2 + 18 * A n ^ 2 + (a + 18 * b + 90 * L) * T)

theorem completeEndpointTowerBound_nonneg (c K T : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ completeEndpointTowerBound c K T A n := by
  induction n with
  | zero => exact sq_nonneg K
  | succ n ih =>
    simp only [completeEndpointTowerBound]
    positivity

theorem completeEndpointTowerBound_congr_initial (c K T : ℝ) (A B : ℕ → ℝ) (N : ℕ)
    (hAB : ∀ k ≤ N, A k = B k) :
    completeEndpointTowerBound c K T A N = completeEndpointTowerBound c K T B N := by
  have hh : ∀ n, n ≤ N → completeEndpointTowerBound c K T A n = completeEndpointTowerBound c K T B n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [completeEndpointTowerBound, ih (by omega), hAB (n + 1) hn, hAB n (by omega)]
  exact hh N le_rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradient_product_local (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (x : M)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y)
    (hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y)
    (hgf : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) g f)) x)
    (hgh : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) g h)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g (fun y => f y * h y))) x := by
  have hr := mdifferentiableAt_add_section
    (hf.self_of_nhds.smul_section hgh) (hh.self_of_nhds.smul_section hgf)
  apply hr.congr_of_eventuallyEq
  filter_upwards [hf, hh] with y hfy hhy
  exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I))) (gradientFun_mul g hfy hhy)

private theorem pair_regular (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T ε t : ℝ) (χ : ℝ → M → ℝ) (x : M) (F : ParabolicCutoffLowerSupportAt G T ε χ t x)
    (u v : ℝ → M → ℝ)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hv_time : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y)
    (hu_grad : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) (G.metric t) (u t))) x)
    (hv_grad : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (gradientFun (I := I) (G.metric t) (v t))) x) :
    DifferentiableWithinAt ℝ (fun s => F.phi s x ^ 2 * u s x + 18 * (F.phi s x * v s x)) (Icc 0 T) t ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => F.phi t z ^ 2 * u t z + 18 * (F.phi t z * v t z)) y) ∧
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) (G.metric t) (fun z => F.phi t z ^ 2 * u t z + 18 * (F.phi t z * v t z)))) x := by
  let φ := F.phi
  let q := fun s y => φ s y * φ s y
  let U := fun s y => q s y * u s y
  let V := fun s y => φ s y * v s y
  have hqtime := F.time_diff.mul F.time_diff
  have hqspace := F.space_diff_nhds.mono fun y hy => hy.mul hy
  have hqgrad := gradient_product_local (G.metric t) (φ t) (φ t) x
    F.space_diff_nhds F.space_diff_nhds F.grad_diff F.grad_diff
  have hUtime := hqtime.mul hu_time
  have hVtime := F.time_diff.mul hv_time
  have hUspace := hqspace.and hu_space |>.mono fun y hy => hy.1.mul hy.2
  have hVspace := F.space_diff_nhds.and hv_space |>.mono fun y hy => hy.1.mul hy.2
  have hUgrad := gradient_product_local (G.metric t) (q t) (u t) x hqspace hu_space hqgrad hu_grad
  have hVgrad := gradient_product_local (G.metric t) (φ t) (v t) x F.space_diff_nhds hv_space F.grad_diff hv_grad
  have h18space := hVspace.mono fun y hy => (mdifferentiableAt_const (c := (18 : ℝ))).mul hy
  have h18grad : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) (G.metric t) (fun y => 18 * V t y))) x := by
    apply (hVgrad.smul_const_section (a := (18 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hVspace] with y hy
    exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I))) (gradientFun_const_smul (G.metric t) 18 hy)
  have hsumspace := hUspace.and h18space |>.mono fun y hy => hy.1.add hy.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [pow_two]
    exact hUtime.add (hVtime.const_mul 18)
  · simp only [pow_two]
    exact hsumspace
  · have hr := mdifferentiableAt_add_section hUgrad h18grad
    apply hr.congr_of_eventuallyEq
    filter_upwards [hUspace, h18space] with y huy h18y
    apply congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I)))
    simp only [pow_two]
    exact gradientFun_add (G.metric t) huy h18y

variable [I.Boundaryless]

theorem endpoint_tower_bound_complete
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (T : ℝ) (hT : 0 < T)
    (w : ℕ → ℝ → M → ℝ) (N : ℕ) (c K : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hwnonneg : ∀ k ≤ N + 1, ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w k t x)
    (hwzero : ∀ t ∈ Icc 0 T, ∀ x, w 0 t x ≤ K ^ 2)
    (hcont : ∀ k ≤ N, ContinuousOn (fun p : ℝ × M => w k p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => w k s x) (Icc 0 T) t)
    (hspace : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (w k t))
    (hinit : ∀ k ≤ N, ∀ x, w k 0 x ≤ A k ^ 2)
    (hheat : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      parabolicOperatorWithDrift G T (fun _ _ => 0) (w k) t x ≤
        -2 * w (k + 1) t x + towerReactionSum w c k t x)
    (hgrad : ∀ k ≤ N, ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      (G.metric t).inner x (gradientFun (I := I) (G.metric t) (w k t) x)
        (gradientFun (I := I) (G.metric t) (w k t) x) ≤ 4 * w k t x * w (k + 1) t x)
    (hcut : ∀ O : M, Nonempty (ParabolicBarrierCutoffSequence G T O)) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x, w k t x ≤ completeEndpointTowerBound c K T A N := by
  have hlevels : ∀ n, n ≤ N → ∀ k ≤ n, ∀ t ∈ Icc 0 T, ∀ x,
      w k t x ≤ completeEndpointTowerBound c K T A n := by
    intro n
    induction n with
    | zero =>
      intro _ k hk t ht x
      have he : k = 0 := by omega
      subst k
      exact hwzero t ht x
    | succ n ih =>
      intro hn
      let L := completeEndpointTowerBound c K T A n
      let a := ((n + 2 : ℕ) : ℝ) * c * (K + L)
      let b := ((n + 1 : ℕ) : ℝ) * c * (K + L) * (L + 1)
      let B := a + 18 * b + 90 * L
      let Q := A (n + 1) ^ 2 + 18 * A n ^ 2
      have hL : 0 ≤ L := completeEndpointTowerBound_nonneg c K T A hc hK hT.le n
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      have hb : 0 ≤ b := by dsimp only [b]; positivity
      have hB : 0 ≤ B := by dsimp only [B]; positivity
      have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
      have hlower := ih (by omega : n ≤ N)
      have hsp (j : ℕ) (hj : j ≤ N) (s : ℝ) (hs : s ∈ Icc 0 T) (hp : 0 < s) (x : M) :
          ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (w j s) y :=
        Eventually.of_forall fun y => (hspace j hj s hs hp).mdifferentiable (by simp) y
      have hPu (s : ℝ) (hs : s ∈ Icc 0 T) (hp : 0 < s) (x : M) :
          parabolicOperatorWithDrift G T (fun _ _ => 0) (w (n + 1)) s x ≤
            -2 * w (n + 2) s x + a * (w (n + 1) s x + 1) := by
        have hr := endpoint_tower_reaction_le (fun j => w j s x) c K L (n + 1)
          hc hK hL (fun j hj => hwnonneg j (by omega) s hs x)
          (hwzero s hs x) (fun j hj => hlower j (by omega) s hs x)
        change towerReactionSum w c (n + 1) s x ≤ a * (w (n + 1) s x + 1) at hr
        exact (hheat (n + 1) hn s hs hp x).trans (add_le_add le_rfl hr)
      have hPv (s : ℝ) (hs : s ∈ Icc 0 T) (hp : 0 < s) (x : M) :
          parabolicOperatorWithDrift G T (fun _ _ => 0) (w n) s x ≤
            -2 * w (n + 1) s x + b := by
        have hr := endpoint_tower_reaction_le (fun j => w j s x) c K L n
          hc hK hL (fun j hj => hwnonneg j (by omega) s hs x)
          (hwzero s hs x) (fun j hj => hlower j (by omega) s hs x)
        change towerReactionSum w c n s x ≤ _ at hr
        have hco : 0 ≤ ((n + 1 : ℕ) : ℝ) * c * (K + L) := by positivity
        have hh := mul_le_mul_of_nonneg_left (add_le_add (hlower n le_rfl s hs x) (le_refl (1 : ℝ))) hco
        exact (hheat n (by omega) s hs hp x).trans (add_le_add le_rfl (hr.trans hh))
      have hnew (t : ℝ) (ht : t ∈ Icc 0 T) (O : M) :
          w (n + 1) t O ≤ Real.exp (a * T) * (Q + B * T) := by
        obtain ⟨cut⟩ := hcut O
        obtain ⟨m, hε, hchi⟩ :=
          ((cut.err_tendsto.eventually_lt_const zero_lt_one).and (cut.center_exhausts t ht)).exists
        let Ecut := fun s y => cut.chi m s y ^ 2 * w (n + 1) s y + 18 * (cut.chi m s y * w n s y)
        have hEc : ContinuousOn (fun p : ℝ × M => Ecut p.1 p.2) (Icc 0 T ×ˢ cut.support m) :=
          (((cut.joint_cont m).pow 2).mul ((hcont (n + 1) hn).mono (prod_mono subset_rfl (subset_univ _)))).add
            (continuousOn_const.mul ((cut.joint_cont m).mul ((hcont n (by omega)).mono (prod_mono subset_rfl (subset_univ _)))))
        have hE0 (x : M) : Ecut 0 x ≤ Q := by
          have hx := cut.range m 0 x ⟨le_rfl, hT.le⟩
          have hsq : cut.chi m 0 x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2]
          have htop := (mul_le_mul_of_nonneg_right hsq (hwnonneg (n + 1) (by omega) 0 ⟨le_rfl, hT.le⟩ x)).trans
            (by simpa only [one_mul] using hinit (n + 1) hn x)
          have hlow := (mul_le_mul_of_nonneg_right hx.2 (hwnonneg n (by omega) 0 ⟨le_rfl, hT.le⟩ x)).trans
            (by simpa only [one_mul] using hinit n (by omega) x)
          dsimp only [Ecut, Q]
          linarith only [htop, hlow]
        have hbound := scalar_linear_reaction_bound_support G T hT (fun _ _ => 0) Ecut
          (cut.support m) (cut.support_compact m) a B Q ha hB hQ hEc
          (fun s hs x hx => by simp only [Ecut, cut.support_zero m s hs x hx, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, le_refl])
          hE0 (fun s hs hp x hpos => by
            have hcpos : 0 < cut.chi m s x := by
              by_contra hnpos
              have hc0 : cut.chi m s x = 0 := le_antisymm (le_of_not_gt hnpos) (cut.range m s x hs).1
              simp only [Ecut, hc0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, lt_self_iff_false] at hpos
            let F := cut.lowerSupport m s hs hp x hcpos
            let v := fun r y => F.phi r y ^ 2 * w (n + 1) r y + 18 * (F.phi r y * w n r y)
            have hgU := gradientFun_mdiffAt (G.metric s) (hspace (n + 1) hn s hs hp) x
            have hgV := gradientFun_mdiffAt (G.metric s) (hspace n (by omega) s hs hp) x
            have hr := pair_regular G T (cut.err m) s (cut.chi m) x F (w (n + 1)) (w n)
              (htime (n + 1) hn s hs hp x) (htime n (by omega) s hs hp x)
              (hsp (n + 1) hn s hs hp x) (hsp n (by omega) s hs hp x) hgU hgV
            refine ⟨v, ?_, ?_, hr.1, hr.2.1, hr.2.2, ?_⟩
            · simp only [v, Ecut, F.eq_at]
            · filter_upwards [F.lower_nhds, self_mem_nhdsWithin] with q hq hsl
              have hqs : q.1 ∈ Icc 0 T := hsl.1
              have hh1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.1 hq.2 2)
                (hwnonneg (n + 1) (by omega) q.1 hqs q.2)
              have hh0 := mul_le_mul_of_nonneg_right hq.2 (hwnonneg n (by omega) q.1 hqs q.2)
              dsimp only [v, Ecut]
              linarith only [hh1, hh0]
            · exact parabolic_cutoff_pair_le G T (cut.err m) s (cut.chi m) x F
                ((uniqueDiffOn_Icc hT) s hs) (cut.err_nonneg m) hε.le (cut.range m s x hs)
                (w (n + 1)) (w n) (w (n + 2) s x) a b L
                (hwnonneg (n + 1) (by omega) s hs x) (hwnonneg n (by omega) s hs x)
                (hwnonneg (n + 2) (by omega) s hs x) (hlower n le_rfl s hs x) ha hb
                (htime (n + 1) hn s hs hp x) (htime n (by omega) s hs hp x)
                (hsp (n + 1) hn s hs hp x) (hsp n (by omega) s hs hp x) hgU hgV
                (hgrad (n + 1) hn s hs hp x) (hgrad n (by omega) s hs hp x) (hPu s hs hp x) (hPv s hs hp x))
        have hh := hbound t ht O
        have hlo : w (n + 1) t O ≤ Real.exp (a * t) * (Q + B * t) := by
          simp only [Ecut, hchi, one_pow, one_mul] at hh
          linarith only [hh, hwnonneg n (by omega) t ht O]
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)
        have htB : Q + B * t ≤ Q + B * T := add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hB)
        exact hlo.trans (mul_le_mul he htB (add_nonneg hQ (mul_nonneg hB ht.1)) (Real.exp_pos _).le)
      intro k hk t ht x
      change w k t x ≤ L + Real.exp (a * T) * (Q + B * T)
      by_cases hkn : k ≤ n
      · have hlarge : 0 ≤ Real.exp (a * T) * (Q + B * T) := by positivity
        exact (hlower k hkn t ht x).trans (le_add_of_nonneg_right hlarge)
      · have he : k = n + 1 := by omega
        subst k
        exact (hnew t ht x).trans (le_add_of_nonneg_left hL)
  exact hlevels N le_rfl
end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/TimeJet/CompleteEndpointTower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ExpressionBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

def CurvatureExpression.maxOrder : {s : ℕ} → CurvatureExpression s → ℕ
  | _, .curvature k => k
  | _, .zero _ => 0
  | _, .add A B => max A.maxOrder B.maxOrder
  | _, .smul _ A => A.maxOrder
  | _, .product A B => max A.maxOrder B.maxOrder
  | _, .perm _ A => A.maxOrder
  | _, .trace A => A.maxOrder

def CurvatureExpression.normBound (d : ℕ) (C : ℝ) : {s : ℕ} → CurvatureExpression s → ℝ
  | _, .curvature _ => C
  | _, .zero _ => 0
  | _, .add A B => A.normBound d C + B.normBound d C
  | _, .smul c A => |c| * A.normBound d C
  | _, .product A B => A.normBound d C * B.normBound d C
  | _, .perm _ A => A.normBound d C
  | s, .trace A => Real.sqrt ((d : ℝ) ^ (s + 2)) * A.normBound d C

theorem CurvatureExpression.normBound_nonneg (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {s : ℕ} (A : CurvatureExpression s) : 0 ≤ A.normBound d C := by
  induction A with
  | curvature k => exact hC
  | zero s => exact le_rfl
  | add A B ihA ihB => exact add_nonneg ihA ihB
  | smul c A ih => exact mul_nonneg (abs_nonneg c) ih
  | product A B ihA ihB => exact mul_nonneg ihA ihB
  | perm e A ih => exact ih
  | trace A ih => exact mul_nonneg (Real.sqrt_nonneg _) ih

theorem CurvatureExpression.maxOrder_spatialDerivative_le {s : ℕ} (A : CurvatureExpression s) :
    A.spatialDerivative.maxOrder ≤ A.maxOrder + 1 := by
  induction A with
  | curvature k => exact le_rfl
  | zero s => exact Nat.zero_le _
  | add A B ihA ihB => simp only [spatialDerivative, maxOrder]; omega
  | smul c A ih => exact ih
  | product A B ihA ihB => simp only [spatialDerivative, maxOrder]; omega
  | perm e A ih => exact ih
  | trace A ih => exact ih

private theorem order_sumFin_le {s : ℕ} (n : ℕ) (A : Fin n → CurvatureExpression s)
    (N : ℕ) (hA : ∀ q, (A q).maxOrder ≤ N) : (CurvatureExpression.sumFin n A).maxOrder ≤ N := by
  induction n with
  | zero => exact Nat.zero_le N
  | succ n ih => exact max_le (hA 0) (ih (fun q => A q.succ) (fun q => hA q.succ))

private theorem order_gamma_le (k : ℕ) : (CurvatureExpression.gamma k).maxOrder ≤ k + 1 := by
  simp only [CurvatureExpression.gamma, CurvatureExpression.maxOrder]
  refine max_le (max_le ?_ ?_) ?_
  all_goals
    apply order_sumFin_le
    intro q
    change max 1 k ≤ k + 1
    omega

private theorem order_comm_le (k : ℕ) : (CurvatureExpression.comm k).maxOrder ≤ k + 1 := by
  simp only [CurvatureExpression.comm, CurvatureExpression.maxOrder]
  refine max_le (max_le ?_ ?_) ?_
  · apply order_sumFin_le
    intro q
    change max 1 k ≤ k + 1
    omega
  · apply order_sumFin_le
    intro q
    change max 0 (k + 1) ≤ k + 1
    omega
  · apply order_sumFin_le
    intro q
    split <;> change max (k + 1) 0 ≤ k + 1 <;> omega

theorem CurvatureExpression.maxOrder_residual_le (k : ℕ) : (residual k).maxOrder ≤ k := by
  induction k with
  | zero => change 0 ≤ 0; exact le_rfl
  | succ k ih =>
      have hs := maxOrder_spatialDerivative_le (residual k)
      have hc := order_comm_le k
      have hg := order_gamma_le k
      simp only [residual, maxOrder]
      omega

private theorem order_action_le {s : ℕ} (A : CurvatureExpression s) :
    A.ricciAction.maxOrder ≤ A.maxOrder := by
  apply order_sumFin_le
  intro q
  change max 0 A.maxOrder ≤ A.maxOrder
  omega

private theorem order_timeLeaf_le (k : ℕ) : (CurvatureExpression.timeLeaf k).maxOrder ≤ k + 2 := by
  have hr := CurvatureExpression.maxOrder_residual_le k
  have ha := order_action_le (CurvatureExpression.curvature k)
  change max (max (k + 2) (CurvatureExpression.residual k).maxOrder)
    (CurvatureExpression.curvature k).ricciAction.maxOrder ≤ k + 2
  change (CurvatureExpression.curvature k).ricciAction.maxOrder ≤ k at ha
  omega

theorem CurvatureExpression.maxOrder_timeDerivative_le {s : ℕ} (A : CurvatureExpression s) :
    A.timeDerivative.maxOrder ≤ A.maxOrder + 2 := by
  induction A with
  | curvature k => exact order_timeLeaf_le k
  | zero s => exact Nat.zero_le _
  | add A B ihA ihB => simp only [timeDerivative, maxOrder]; omega
  | smul c A ih => exact ih
  | product A B ihA ihB => simp only [timeDerivative, maxOrder]; omega
  | perm e A ih => exact ih
  | trace A ih => exact ih

theorem CurvatureExpression.maxOrder_timeIter_le {s : ℕ} (A : CurvatureExpression s) (b : ℕ) :
    (A.timeIter b).maxOrder ≤ A.maxOrder + 2 * b := by
  induction b with
  | zero => exact Nat.le_add_right _ _
  | succ b ih =>
      have ht := maxOrder_timeDerivative_le (A.timeIter b)
      change (A.timeIter b).timeDerivative.maxOrder ≤ A.maxOrder + 2 * (b + 1)
      omega

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem CurvatureExpression.eval_norm_le {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) (C : ℝ) (hC : 0 ≤ C)
    {s : ℕ} (A : CurvatureExpression s)
    (hbound : ∀ k ≤ A.maxOrder, Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤ C) :
    Real.sqrt (normSq0S (S.base.metric t) x s (A.eval S t x)) ≤
      A.normBound (Module.finrank ℝ E) C := by
  let g := S.base.metric t
  obtain ⟨n, frame, basis, _, horth⟩ := exists_orthoBasisFrameAt S t x
  have hinv := metricInverseInBasis_identity_of_orthonormal g basis horth
  induction A with
  | curvature k => exact hbound k le_rfl
  | zero s =>
      have hz : normSq0S g x s (0 : Tensor0SSpace s I x) = 0 := by
        simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using
          normSq0S_smul g (0 : ℝ) (0 : Tensor0SSpace s I x)
      change Real.sqrt (normSq0S g x s (0 : Tensor0SSpace s I x)) ≤ 0
      rw [hz, Real.sqrt_zero]
  | @add s A B ihA ihB =>
      have ha := ihA (fun k hk => hbound k (hk.trans (Nat.le_max_left _ _)))
      have hb := ihB (fun k hk => hbound k (hk.trans (Nat.le_max_right _ _)))
      exact (_root_.DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le g x s (A.eval S t x) (B.eval S t x)).trans
        (add_le_add ha hb)
  | @smul s c A ih =>
      change Real.sqrt (normSq0S g x s (c • A.eval S t x)) ≤ |c| * A.normBound _ C
      rw [sqrt_normSq0S_smul]
      exact mul_le_mul_of_nonneg_left (ih hbound) (abs_nonneg c)
  | @product s q A B ihA ihB =>
      have ha := ihA (fun k hk => hbound k (hk.trans (Nat.le_max_left _ _)))
      have hb := ihB (fun k hk => hbound k (hk.trans (Nat.le_max_right _ _)))
      have he := normSq0S_product g x basis hinv (A.eval S t) (B.eval S t)
      change Real.sqrt (normSq0S g x (s + q) (tensor0SFieldProduct ∞ (A.eval S t) (B.eval S t) x)) ≤
        A.normBound _ C * B.normBound _ C
      rw [he, Real.sqrt_mul (normSq0S_nonneg g x s (A.eval S t x))]
      exact mul_le_mul ha hb (Real.sqrt_nonneg _) (A.normBound_nonneg _ C hC)
  | @perm s s' e A ih =>
      change Real.sqrt (normSq0S g x s' ((A.eval S t x).domDomCongr e)) ≤ A.normBound _ C
      rw [normSq0S_domDomCongr g x basis hinv e (A.eval S t x)]
      exact ih hbound
  | @trace s A ih =>
      have hh := Real.sqrt_le_sqrt (trace_normSq_rank_le g (A.eval S t x))
      rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (ih hbound) (Real.sqrt_nonneg _))

variable [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem curvature_mixed_time_bound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (a b : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k ≤ a + 2 * b, Real.sqrt (nablaKRm04NormSqIntrinsic S k (t : ℝ) x) ≤ C) :
    Real.sqrt (normSq0S (S.base.metric (t : ℝ)) x (4 + a)
      (iteratedCovariantTimeDerivWithin S.base.metric
        (fun r => nablaKRm04Field S r a x) D.carrier b (t : ℝ))) ≤
      ((CurvatureExpression.curvature a).timeIter b).normBound (Module.finrank ℝ E) C := by
  have he := CurvatureExpression.eval_timeIter S hS (.curvature a) b t x
  have ho := CurvatureExpression.maxOrder_timeIter_le (.curvature a) b
  have hb := CurvatureExpression.eval_norm_le S (t : ℝ) x C hC
    ((CurvatureExpression.curvature a).timeIter b) (fun k hk => hbound k (hk.trans ho))
  exact (congrArg (fun U : Tensor0SSpace (4 + a) I x =>
    Real.sqrt (normSq0S (S.base.metric (t : ℝ)) x (4 + a) U)) he).trans_le hb
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ExpressionBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointTimeExpressions.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow Bundle.continuousMultilinearMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem product_contDiffOn {ι : Type*} [Finite ι] {s q : ℕ} {x : M}
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (A : ℝ → Tensor0SSpace s I x) (B : ℝ → Tensor0SSpace q I x) (J : Set ℝ)
    (hA : ContDiffOn ℝ ∞ A J) (hB : ContDiffOn ℝ ∞ B J) :
    let P : ℝ → Tensor0SSpace (s + q) I x :=
      fun r => productFun (F := E) (E := TangentSpace I) (A r) (B r)
    ContDiffOn ℝ ∞ P J := by
  apply tensor0S_contDiffOn_of_components basis
  intro m
  let v := fun a => basis (m a)
  have ha := (tensor0SEvalCLM (I := I) (v ∘ Fin.castAdd q)).contDiff.comp_contDiffOn hA
  have hb := (tensor0SEvalCLM (I := I) (v ∘ Fin.natAdd s)).contDiff.comp_contDiffOn hB
  apply (ha.mul hb).congr
  intro r _
  exact product_fun_apply (A r) (B r) v

private theorem perm_contDiffOn {ι : Type*} [Finite ι] {s s' : ℕ} {x : M}
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (T : ℝ → Tensor0SSpace s I x)
    (e : Fin s ≃ Fin s') (J : Set ℝ) (hT : ContDiffOn ℝ ∞ T J) :
    ContDiffOn ℝ ∞ (fun r => (T r).domDomCongr e) J := by
  apply tensor0S_contDiffOn_of_components basis
  intro m
  exact (tensor0SEvalCLM (I := I) ((fun a => basis (m a)) ∘ e)).contDiff.comp_contDiffOn hT

private theorem trace_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace (s + 2) I x)
    (basis : Module.Basis ι ℝ (TangentSpace I x)) (B : ℝ → ι → ι → ℝ) (J : Set ℝ)
    (hB : ∀ t ∈ J, MetricInverseInBasis (g t) x basis (B t))
    (hBs : ∀ i j, ContDiffOn ℝ ∞ (fun t => B t i j) J) (hT : ContDiffOn ℝ ∞ T J) :
    ContDiffOn ℝ ∞ (fun r => metricTraceFirstTwo0STensor (g r) (T r)) J := by
  apply tensor0S_contDiffOn_of_components basis
  intro m
  let v := fun a => basis (m a)
  have ht (i j : ι) := (tensor0SEvalCLM (I := I)
    (metricTraceInput (basis i) (basis j) v)).contDiff.comp_contDiffOn hT
  have hh := ContDiffOn.sum (fun (i : ι) (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum (fun (j : ι) (_ : j ∈ Finset.univ) => (hBs i j).mul (ht i j)))
  apply hh.congr
  intro t htJ
  rw [component0S_apply, metricTraceFirstTwo0STensor_apply]
  exact metricTraceFirstTwo0SAt_eq_sum_basis (g t) basis (B t) (hB t htJ) (T t) v

variable [CompleteSpace E] [T2Space M] [I.Boundaryless]
section Regularity
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
include hJ hgram

theorem curvature_tensor_contDiffOn (a : ℕ) (x : M) :
    ContDiffOn ℝ ∞ (fun t => nablaKRm04Field S t a x) J := by
  let basis := coordinateFrameAtToBasis (I := I) x
  apply tensor0S_contDiffOn_of_components basis
  intro m
  have hh := covariantRiemannComponents_contMDiffOn S.base.metric J hJ hgram x a m
  have hs := hh.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
    (fun r hr => ⟨hr, self_mem_chartLeviCivitaGoodSet (I := I) x⟩)
  have he : (fun r => component0S basis (nablaKRm04Field S r a x) m) =
      (fun r => iterCov (S.base.metric r) 4 (metricRm04 (S.base.metric r)) a x
        (frameTuple (coordinateFrameAt (I := I) x) x m)) := by
    funext r
    unfold component0S
    rw [nablaKRm_eq_iterCov]
    apply congrArg (iterCov (S.base.metric r) 4 (metricRm04 (S.base.metric r)) a x)
    funext q
    exact coordinateFrameAt_toBasis_apply (I := I) x (m q)
  rw [he]
  exact hs.contDiffOn

theorem CurvatureExpression.eval_contDiffOn {s : ℕ} (A : CurvatureExpression s) (x : M) :
    ContDiffOn ℝ ∞ (fun t => A.eval S t x) J := by
  let basis := coordinateFrameAtToBasis (I := I) x
  let B := fun t (i j : CoordinateIdx (𝕜 := ℝ) E) =>
    inverseMetricFlatModelInChartComponent (S.base.metric t) x i j (extChartAt I x x)
  have hB (t : ℝ) (_ : t ∈ J) : MetricInverseInBasis (S.base.metric t) x basis (B t) :=
    gInvBasisAt (S.base.metric t) x (coordinateFrameAt_mem (I := I) x)
  have hBs (i j : CoordinateIdx (𝕜 := ℝ) E) : ContDiffOn ℝ ∞ (fun t => B t i j) J := by
    have hh := inverseComponents_contMDiffOn S.base.metric J hgram x i j
    have hs := hh.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
      (fun r hr => ⟨hr, self_mem_chartLeviCivitaGoodSet (I := I) x⟩)
    exact hs.contDiffOn
  induction A with
  | curvature k => exact curvature_tensor_contDiffOn S J hJ hgram k x
  | zero s => exact contDiffOn_const
  | add A B ihA ihB => exact ihA.add ihB
  | smul c A ih => exact ih.const_smul c
  | product A C ihA ihC => exact product_contDiffOn basis _ _ J ihA ihC
  | perm e A ih => exact perm_contDiffOn basis _ e J ih
  | trace A ih => exact trace_contDiffOn S.base.metric _ basis B J hB hBs ih

variable [BoundarylessManifold I M]

theorem CurvatureExpression.time_jet_contDiffOn {s : ℕ} (A : CurvatureExpression s) (b : ℕ) (x : M) :
    let U := iteratedCovariantTimeDerivWithin S.base.metric (fun t => A.eval S t x) J b
    ContDiffOn ℝ ∞ U J ∧
      ContDiffOn ℝ ∞ (fun t => normSq0S (S.base.metric t) x s (U t)) J := by
  let basis := coordinateFrameAtToBasis (I := I) x
  let B := fun t (i j : CoordinateIdx (𝕜 := ℝ) E) =>
    inverseMetricFlatModelInChartComponent (S.base.metric t) x i j (extChartAt I x x)
  have hB (t : ℝ) (_ : t ∈ J) : MetricInverseInBasis (S.base.metric t) x basis (B t) :=
    gInvBasisAt (S.base.metric t) x (coordinateFrameAt_mem (I := I) x)
  have hBs (i j : CoordinateIdx (𝕜 := ℝ) E) : ContDiffOn ℝ ∞ (fun t => B t i j) J := by
    have hh := inverseComponents_contMDiffOn S.base.metric J hgram x i j
    have hs := hh.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
      (fun r hr => ⟨hr, self_mem_chartLeviCivitaGoodSet (I := I) x⟩)
    exact hs.contDiffOn
  have hR (i j : CoordinateIdx (𝕜 := ℝ) E) :
      ContDiffOn ℝ ∞ (fun t => ricciTensor (S.base.metric t) x (basis i) (basis j)) J := by
    have hh := (tensor0SEvalCLM (I := I) (vec2 (basis i) (basis j))).contDiff.comp_contDiffOn
      (CurvatureExpression.eval_contDiffOn S J hJ hgram CurvatureExpression.ricci x)
    apply hh.congr
    intro t _
    exact ((congrArg (fun V : Tensor0SSpace 2 I x => V (vec2 (basis i) (basis j)))
      (CurvatureExpression.eval_ricci S t x)).trans
        (metricRicciAt_apply_eq_ricciTensor (S.base.metric t) x (basis i) (basis j))).symm
  have hT := CurvatureExpression.eval_contDiffOn S J hJ hgram A x
  have hu := iteratedCovariantTimeDerivWithin_contDiffOn S.base.metric _ basis B J hJ hB hBs hR hT b
  exact ⟨hu, normSq0S_contDiffOn_of_basis S.base.metric _ basis B J hB hBs hu⟩
end Regularity

variable [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)]

theorem CurvatureExpression.eval_timeIter_on {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hJ : UniqueDiffOn ℝ D.carrier)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (D.carrier ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdense : D.carrier ⊆ closure D.regular) {s : ℕ} (A : CurvatureExpression s)
    (b : ℕ) (x : M) :
    ∀ t ∈ D.carrier,
      iteratedCovariantTimeDerivWithin S.base.metric (fun r => A.eval S r x) D.carrier b t =
        (A.timeIter b).eval S t x := by
  have he : EqOn
      (iteratedCovariantTimeDerivWithin S.base.metric (fun r => A.eval S r x) D.carrier b)
      (fun r => (A.timeIter b).eval S r x) D.regular :=
    fun t ht => A.eval_timeIter S hS b ⟨t, ht⟩ x
  exact he.of_subset_closure
    (A.time_jet_contDiffOn S D.carrier hJ hgram b x).1.continuousOn
    ((A.timeIter b).eval_contDiffOn S D.carrier hJ hgram x).continuousOn D.regular_subset hdense
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointTimeExpressions.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteCurvatureBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

def completeCurvatureEndpointBound (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) : ℝ :=
  Real.sqrt (DifferentialGeometry.Analysis.completeEndpointTowerBound
    (∑ k ∈ Finset.range (N + 1), rmTowerCost n k) K T A N) +
      ∑ k ∈ Finset.range (N + 1), |A k|

theorem completeCurvatureEndpointBound_nonneg (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) :
    0 ≤ completeCurvatureEndpointBound n N T K A :=
  add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg (A k))

theorem completeCurvatureEndpointBound_congr_initial (n N : ℕ) (T K : ℝ) (A B : ℕ → ℝ)
    (hAB : ∀ k ≤ N, A k = B k) :
    completeCurvatureEndpointBound n N T K A = completeCurvatureEndpointBound n N T K B := by
  unfold completeCurvatureEndpointBound
  rw [DifferentialGeometry.Analysis.completeEndpointTowerBound_congr_initial _ K T A B N hAB]
  congr 1
  exact Finset.sum_congr rfl fun k hk => congrArg abs (hAB k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk))

theorem curvature_endpoint_bound_complete (T : ℝ) (hT : 0 ≤ T)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) (A : ℕ → ℝ)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0)) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t ∈ Icc 0 T, 0 < t → t ∈ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤ K)
    (hinit : ∀ k ≤ N, ∀ x : M, Real.sqrt (nablaKRm04NormSqIntrinsic S k 0 x) ≤ A k) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤
        completeCurvatureEndpointBound (Module.finrank ℝ E) N T K A := by
  classical
  by_cases hp : 0 < T
  · have hT := hp
    let c := ∑ k ∈ Finset.range (N + 1), rmTowerCost (Module.finrank ℝ E) k
    have hc : 0 ≤ c := Finset.sum_nonneg (fun k _ => rmTowerCost_nonneg _ k)
    have hcost (k : ℕ) (hk : k ≤ N) : rmTowerCost (Module.finrank ℝ E) k ≤ c :=
      Finset.single_le_sum (fun j _ => rmTowerCost_nonneg _ j) (Finset.mem_range.mpr (by omega))
    have hcont (k : ℕ) (_ : k ≤ N) :
        ContinuousOn (fun p : ℝ × M => nablaKRm04NormSqIntrinsic S k p.1 p.2) (Icc 0 T ×ˢ univ) := by
      have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
        (uniqueDiffOn_Icc hT) hgram k).continuousOn
      apply hh.congr
      intro p _
      dsimp only
      unfold nablaKRm04NormSqIntrinsic
      rw [nablaKRm_eq_iterCov]
      rfl
    have htime (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hp : 0 < t) (x : M) :
        DifferentiableWithinAt ℝ (fun s => nablaKRm04NormSqIntrinsic S k s x) (Icc 0 T) t := by
      obtain ⟨d, hd, _⟩ := towerHeatBoundOn_of_solution S hS k ⟨t, hregular t ht hp⟩ x
      exact (hd.mono hslab).differentiableWithinAt
    have hheat (k : ℕ) (hk : k ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T)
        (hp : 0 < t) (x : M) :
        parabolicOperatorWithDrift (flowG S) T (fun _ _ => 0) (nablaKRm04NormSqIntrinsic S k) t x ≤
          -2 * nablaKRm04NormSqIntrinsic S (k + 1) t x +
            towerReactionSum (nablaKRm04NormSqIntrinsic S) c k t x := by
      obtain ⟨d, hd, hle⟩ := (towerHeatBoundOn_of_solution S hS k).mono_const (hcost k hk)
        ⟨t, hregular t ht hp⟩ x
      have hderiv := (hd.mono hslab).derivWithin ((uniqueDiffOn_Icc hT) t ht)
      rw [parabolicOperatorWithDrift_eq, hderiv, heatOperatorWithDrift_zero_drift]
      change d - nablaKNormLap S k t x ≤ _
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hle)
    have hz (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) : nablaKRm04NormSqIntrinsic S 0 t x ≤ K ^ 2 :=
      (Real.sqrt_le_iff.mp (hcurv t ht x)).2
    have hcut := nonempty_shi_barrier_cutoff_data_of_solution S hS hT hslab
      (fun t ht => hregular t ⟨ht.1.le, ht.2⟩ ht.1) hcomplete (sq_nonneg K) hz
    have hb := DifferentialGeometry.Analysis.endpoint_tower_bound_complete (flowG S) T hT
      (nablaKRm04NormSqIntrinsic S) N c K A hc hK
      (fun k _ t _ x => nablaKRm04NormSqIntrinsic_nonneg S k t x) hz hcont
      (fun k _ t ht hp x => htime k t ht hp x)
      (fun k _ t _ _ => nablaKNorm_smooth S t k)
      (fun k hk x => (Real.sqrt_le_iff.mp (hinit k hk x)).2) hheat
      (fun k _ t _ _ x => towerNorm_grad_le S k t x) hcut
    intro k hk t ht x
    exact (Real.sqrt_le_sqrt (hb k hk t ht x)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg (A j)))
  · have hz : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro k hk t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have hsum : |A k| ≤ ∑ j ∈ Finset.range (N + 1), |A j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (A j)) (Finset.mem_range.mpr (by omega))
    exact ((hinit k hk x).trans (le_abs_self _)).trans
      (hsum.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.curvature_derivative_bound_closed (S : PartialStandardSolution)
    {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hθT : ENNReal.ofReal θ < S.lifetime)
    (hRm : ∀ t ∈ Icc 0 θ, ∀ x : E3,
      Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K)
    (N : ℕ) (A : ℕ → ℝ)
    (hinit : ∀ k ≤ N, ∀ x : E3, Real.sqrt (nablaKRm04NormSqIntrinsic S.toSolutionOn k 0 x) ≤ A k) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : E3,
      Real.sqrt (nablaKRm04NormSqIntrinsic S.toSolutionOn k t x) ≤
        completeCurvatureEndpointBound 3 N θ K A := by
  have hslab : Icc 0 θ ⊆ S.domain := fun s hs =>
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mpr
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hθT⟩
  have hreg : ∀ t ∈ Icc 0 θ, 0 < t → t ∈ (lifetimeInterval S.lifetime S.lifetime_pos).regular := fun t ht hp =>
    (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mpr
      ⟨hp, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hθT⟩
  have hg := chartGram_contMDiffOn_of_cartesian S.metric (Icc 0 θ)
    (S.smooth.mono (prod_mono hslab subset_rfl))
  have hh := curvature_endpoint_bound_complete θ hθ N K hK A _ S.toSolutionOn S.isSolutionOn
    (S.complete 0 (hslab ⟨le_rfl, hθ⟩)) hslab hreg hg hRm hinit
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hh

theorem uniformStandardLifetime_curvature_derivative_bounds_closed (θ : ℝ) (hθ : 0 ≤ θ)
    (hlt : ENNReal.ofReal θ < uniformStandardLifetime) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : StandardSolution, ∀ k : ℕ, k ≤ N →
      ∀ t ∈ Icc 0 θ, ∀ x : E3, Real.sqrt (nablaKRm04NormSqIntrinsic S.val.toSolutionOn k t x) ≤ C := by
  obtain ⟨hT, K, hK, hRm⟩ := uniformStandardLifetime_slab θ hθ hlt
  obtain ⟨A, _, hinit⟩ := standard_initial_curvature_derivative_bounds
  refine ⟨completeCurvatureEndpointBound 3 N θ K A, completeCurvatureEndpointBound_nonneg _ _ _ _ _, ?_⟩
  intro S
  exact S.val.curvature_derivative_bound_closed hθ hK (hT S) (hRm S) N A (fun k _ x => hinit S.val k x)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteCurvatureBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TerminalSpatialBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

private theorem compact_tower_mono_time (c K t T : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) (N : ℕ) :
    DifferentialGeometry.Analysis.endpointTowerBound c K t A N ≤
      DifferentialGeometry.Analysis.endpointTowerBound c K T A N := by
  have hT : 0 ≤ T := ht.trans htT
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
      have hl := DifferentialGeometry.Analysis.endpointTowerBound_nonneg c K t A hc hK ht n
      have hr := DifferentialGeometry.Analysis.endpointTowerBound_nonneg c K T A hc hK hT n
      simp only [DifferentialGeometry.Analysis.endpointTowerBound]
      gcongr

private theorem complete_tower_mono_time (c K t T : ℝ) (A : ℕ → ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) (N : ℕ) :
    DifferentialGeometry.Analysis.completeEndpointTowerBound c K t A N ≤
      DifferentialGeometry.Analysis.completeEndpointTowerBound c K T A N := by
  have hT : 0 ≤ T := ht.trans htT
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
      have hl := DifferentialGeometry.Analysis.completeEndpointTowerBound_nonneg c K t A hc hK ht n
      have hr := DifferentialGeometry.Analysis.completeEndpointTowerBound_nonneg c K T A hc hK hT n
      simp only [DifferentialGeometry.Analysis.completeEndpointTowerBound]
      gcongr

theorem compactCurvatureEndpointBound_mono_time (n N : ℕ) (t T K : ℝ) (A : ℕ → ℝ)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) :
    compactCurvatureEndpointBound n N t K A ≤ compactCurvatureEndpointBound n N T K A := by
  apply Real.sqrt_le_sqrt
  exact compact_tower_mono_time _ K t T A
    (Finset.sum_nonneg fun k _ => rmTowerCost_nonneg n k) hK ht htT N

theorem completeCurvatureEndpointBound_mono_time (n N : ℕ) (t T K : ℝ) (A : ℕ → ℝ)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) :
    completeCurvatureEndpointBound n N t K A ≤ completeCurvatureEndpointBound n N T K A := by
  unfold completeCurvatureEndpointBound
  exact add_le_add (Real.sqrt_le_sqrt (complete_tower_mono_time _ K t T A
    (Finset.sum_nonneg fun k _ => rmTowerCost_nonneg n k) hK ht htT N)) le_rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
private theorem spatial_norm_continuous {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (k : ℕ) (x : M) :
    ContinuousOn (fun t => Real.sqrt (nablaKRm04NormSqIntrinsic S k t x)) (Icc 0 T) := by
  exact ((CurvatureExpression.curvature k).time_jet_contDiffOn S (Icc 0 T)
    (uniqueDiffOn_Icc hT) hgram 0 x).2.continuousOn.sqrt

section Complete
variable [SigmaCompactSpace M]

theorem curvature_endpoint_bound_complete_terminal (T : ℝ) (hT : 0 ≤ T)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) (A : ℕ → ℝ)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0)) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioo 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤ K)
    (hinit : ∀ k ≤ N, ∀ x : M, Real.sqrt (nablaKRm04NormSqIntrinsic S k 0 x) ≤ A k) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤
        completeCurvatureEndpointBound (Module.finrank ℝ E) N T K A := by
  by_cases hp : 0 < T
  · intro k hk t ht x
    have hb : ∀ r ∈ Ico 0 T, Real.sqrt (nablaKRm04NormSqIntrinsic S k r x) ≤
        completeCurvatureEndpointBound (Module.finrank ℝ E) N T K A := by
      intro r hr
      let τ := (r + T) / 2
      have hτ : 0 < τ := by dsimp only [τ]; linarith [hr.1]
      have hτT : τ < T := by dsimp only [τ]; linarith [hr.2]
      have hrτ : r ≤ τ := by dsimp only [τ]; linarith [hr.2]
      have hsub : Icc 0 τ ⊆ Icc 0 T := fun z hz => ⟨hz.1, hz.2.trans hτT.le⟩
      have hg (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :=
        (hgram x₀ i j).mono (prod_mono hsub subset_rfl)
      have hh := curvature_endpoint_bound_complete τ hτ.le N K hK A D S hS hcomplete
        (hsub.trans hslab) (fun z hz hzpos => hregular ⟨hzpos, hz.2.trans_lt hτT⟩)
        hg (fun z hz => hcurv z (hsub hz)) hinit k hk r ⟨hr.1, hrτ⟩ x
      exact hh.trans (completeCurvatureEndpointBound_mono_time _ N τ T K A hK hτ.le hτT.le)
    have hcl : closure (Ico 0 T) = Icc 0 T := closure_Ico hp.ne
    have hc := spatial_norm_continuous S T hp hgram k x
    rw [← hcl] at hc
    exact le_on_closure hb hc continuousOn_const (by rw [hcl]; exact ht)
  · have hz : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro k hk t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have hsum : |A k| ≤ ∑ j ∈ Finset.range (N + 1), |A j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (A j)) (Finset.mem_range.mpr (by omega))
    exact ((hinit k hk x).trans (le_abs_self _)).trans
      (hsum.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
end Complete

section Compact
variable [CompactSpace M]

theorem curvature_endpoint_bound_compact_terminal (T : ℝ) (hT : 0 ≤ T)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) (A : ℕ → ℝ)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤ K)
    (hinit : ∀ k ≤ N, ∀ x : M, Real.sqrt (nablaKRm04NormSqIntrinsic S k 0 x) ≤ A k) :
    ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤
        compactCurvatureEndpointBound (Module.finrank ℝ E) N T K A +
          ∑ j ∈ Finset.range (N + 1), |A j| := by
  by_cases hp : 0 < T
  · intro k hk t ht x
    have hb : ∀ r ∈ Ico 0 T, Real.sqrt (nablaKRm04NormSqIntrinsic S k r x) ≤
        compactCurvatureEndpointBound (Module.finrank ℝ E) N T K A := by
      intro r hr
      let τ := (r + T) / 2
      have hτ : 0 < τ := by dsimp only [τ]; linarith [hr.1]
      have hτT : τ < T := by dsimp only [τ]; linarith [hr.2]
      have hrτ : r ≤ τ := by dsimp only [τ]; linarith [hr.2]
      have hsub : Icc 0 τ ⊆ Icc 0 T := fun z hz => ⟨hz.1, hz.2.trans hτT.le⟩
      have hg (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :=
        (hgram x₀ i j).mono (prod_mono hsub subset_rfl)
      have hh := curvature_endpoint_bound_compact τ hτ N K hK A D S hS (hsub.trans hslab)
        (fun z hz hzpos => hregular ⟨hzpos, hz.2.trans_lt hτT⟩)
        hg (fun z hz => hcurv z (hsub hz)) hinit k hk r ⟨hr.1, hrτ⟩ x
      exact hh.trans (compactCurvatureEndpointBound_mono_time _ N τ T K A hK hτ.le hτT.le)
    have hcl : closure (Ico 0 T) = Icc 0 T := closure_Ico hp.ne
    have he : Real.sqrt (nablaKRm04NormSqIntrinsic S k t x) ≤
        compactCurvatureEndpointBound (Module.finrank ℝ E) N T K A := by
      have hc := spatial_norm_continuous S T hp hgram k x
      rw [← hcl] at hc
      exact le_on_closure hb hc continuousOn_const (by rw [hcl]; exact ht)
    exact he.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg (A j)))
  · have hz : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro k hk t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have hsum : |A k| ≤ ∑ j ∈ Finset.range (N + 1), |A j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (A j)) (Finset.mem_range.mpr (by omega))
    exact ((hinit k hk x).trans (le_abs_self _)).trans
      (hsum.trans (le_add_of_nonneg_left (compactCurvatureEndpointBound_nonneg _ _ _ _ _)))
end Compact
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/TerminalSpatialBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointMixedBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

private def spatialBound (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) : ℝ :=
  completeCurvatureEndpointBound n N T (max 0 K) A +
    compactCurvatureEndpointBound n N T (max 0 K) A

private theorem spatialBound_nonneg (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) :
    0 ≤ spatialBound n N T K A :=
  add_nonneg (completeCurvatureEndpointBound_nonneg _ _ _ _ _)
    (compactCurvatureEndpointBound_nonneg _ _ _ _ _)

def endpointMixedCurvatureBound (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    ((CurvatureExpression.curvature a).timeIter b).normBound n (spatialBound n N T K A)

theorem endpointMixedCurvatureBound_nonneg (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ) :
    0 ≤ endpointMixedCurvatureBound n N T K A :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    CurvatureExpression.normBound_nonneg n _ (spatialBound_nonneg n N T K A)
      ((CurvatureExpression.curvature a).timeIter b)

theorem endpointMixedCurvatureBound_congr_initial (n N : ℕ) (T K : ℝ) (A B : ℕ → ℝ)
    (hAB : ∀ j ≤ 3 * N, A j = B j) :
    endpointMixedCurvatureBound n N T K A = endpointMixedCurvatureBound n N T K B := by
  have hab (j : ℕ) (hj : j ≤ N) : A j = B j := hAB j (by omega)
  unfold endpointMixedCurvatureBound spatialBound
  rw [completeCurvatureEndpointBound_congr_initial n N T (max 0 K) A B hab,
    compactCurvatureEndpointBound_congr_initial n N T (max 0 K) A B hab]

private theorem program_bound_le (n N : ℕ) (T K : ℝ) (A : ℕ → ℝ)
    (a b : ℕ) (hab : a + 2 * b ≤ N) :
    ((CurvatureExpression.curvature a).timeIter b).normBound n (spatialBound n N T K A) ≤
      endpointMixedCurvatureBound n N T K A := by
  let F := fun i j => ((CurvatureExpression.curvature i).timeIter j).normBound n
    (spatialBound n N T K A)
  have hF (i j : ℕ) : 0 ≤ F i j :=
    CurvatureExpression.normBound_nonneg n _ (spatialBound_nonneg n N T K A) _
  have hi : F a b ≤ ∑ j ∈ Finset.range (N + 1), F a j :=
    Finset.single_le_sum (fun j _ => hF a j) (Finset.mem_range.mpr (by omega))
  exact hi.trans (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hF i j))
    (Finset.mem_range.mpr (by omega)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem tensor_zero_dim {s : ℕ} (hs : 0 < s) {x : M}
    (h0 : Module.finrank ℝ E = 0) (T : Tensor0SSpace s I x) : T = 0 := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp h0
  apply Tensor0SSpace.toModel_injective
  change Tensor0SSpace.toModel T = Tensor0SSpace.toModel (0 : Tensor0SSpace s I x)
  rw [Tensor0SSpace.toModel_zero]
  ext v
  exact (Tensor0SSpace.toModel T).map_coord_zero (⟨0, hs⟩ : Fin s) (Subsingleton.elim _ _)

variable [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]

theorem curvature_endpoint_mixed_bound (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (K : ℝ) (A : ℕ → ℝ)
    (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hJ : UniqueDiffOn ℝ D.carrier)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (D.carrier ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdense : D.carrier ⊆ closure D.regular)
    (hkind : RiemannianMetricComplete (I := I) (S.base.metric 0) ∨ CompactSpace M)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x 4 (metricRm04 (S.base.metric t) x)) ≤ K)
    (hinit : ∀ j ≤ 3 * N, ∀ x : M, Real.sqrt (nablaKRm04NormSqIntrinsic S j 0 x) ≤ A j) :
    ∀ a b : ℕ, a + 2 * b ≤ N → ∀ t ∈ Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.base.metric t) x (4 + a)
        (iteratedCovariantTimeDerivWithin S.base.metric
          (fun r => nablaKRm04Field S r a x) D.carrier b t)) ≤
        endpointMixedCurvatureBound (Module.finrank ℝ E) N T K A := by
  by_cases h0 : Module.finrank ℝ E = 0
  · intro a b _ t _ x
    have hu := tensor_zero_dim (by omega : 0 < 4 + a) h0
      (iteratedCovariantTimeDerivWithin S.base.metric
        (fun r => nablaKRm04Field S r a x) D.carrier b t)
    rw [hu]
    have hz : normSq0S (S.base.metric t) x (4 + a) (0 : Tensor0SSpace (4 + a) I x) = 0 := by
      simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using
        normSq0S_smul (S.base.metric t) (0 : ℝ) (0 : Tensor0SSpace (4 + a) I x)
    rw [hz, Real.sqrt_zero]
    exact endpointMixedCurvatureBound_nonneg _ _ _ _ _
  · let : NeZero (Module.finrank ℝ E) := ⟨h0⟩
    have hK : 0 ≤ max 0 K := le_max_left _ _
    have hcurv' (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :=
      (hcurv t ht x).trans (le_max_right 0 K)
    have hi (j : ℕ) (hj : j ≤ N) (x : M) := hinit j (by omega) x
    have hg (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :=
      (hgram x₀ i j).mono (prod_mono hslab subset_rfl)
    have hb : ∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x : M,
        Real.sqrt (nablaKRm04NormSqIntrinsic S j t x) ≤
          spatialBound (Module.finrank ℝ E) N T K A := by
      rcases hkind with hc | hc
      · have hh := curvature_endpoint_bound_complete_terminal T hT N (max 0 K) hK A D S hS hc
          hslab hregular hg hcurv' hi
        intro j hj t ht x
        exact (hh j hj t ht x).trans
          (le_add_of_nonneg_right (compactCurvatureEndpointBound_nonneg _ _ _ _ _))
      · let : CompactSpace M := hc
        have hh := curvature_endpoint_bound_compact_terminal T hT N (max 0 K) hK A D S hS
          hslab hregular hg hcurv' hi
        intro j hj t ht x
        apply (hh j hj t ht x).trans
        unfold spatialBound completeCurvatureEndpointBound
        linarith [Real.sqrt_nonneg (DifferentialGeometry.Analysis.completeEndpointTowerBound
          (∑ k ∈ Finset.range (N + 1), rmTowerCost (Module.finrank ℝ E) k) (max 0 K) T A N)]
    intro a b hab t ht x
    have ho := CurvatureExpression.maxOrder_timeIter_le (.curvature a) b
    have he := CurvatureExpression.eval_timeIter_on S hS hJ hgram hdense (.curvature a) b x t
      (hslab ht)
    have hn := CurvatureExpression.eval_norm_le S t x _ (spatialBound_nonneg _ _ _ _ _)
      ((CurvatureExpression.curvature a).timeIter b)
      (fun j hj => hb j (hj.trans (ho.trans hab)) t ht x)
    exact ((congrArg (fun U : Tensor0SSpace (4 + a) I x =>
      Real.sqrt (normSq0S (S.base.metric t) x (4 + a) U)) he).trans_le hn).trans
        (program_bound_le _ N T K A a b hab)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/EndpointMixedBounds.lean ======
