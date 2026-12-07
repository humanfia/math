-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/Energy/ClockSupportEstimate.lean, DifferentialGeometry/Analysis/Parabolic/Scaling/ScaledSpeed.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/FixedBallScalarGradient.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRaySpeed.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRayLocalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Energy.ClockCutoffEnergy
import Submission.DG.Analysis.Elliptic.Barrier.SupportComparison
import Mathlib.Analysis.Complex.Exponential
import Submission.DG.Geometry.Metric.Variation.TimeDerivativeBounds
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.FiniteDistanceCutoff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import Submission.DG.Geometry.Curvature.ScalarGradientNorm
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.SpeedBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVectorBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Injectivity
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Geometry.Metric.Comparison.CurveEnergy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Energy/ClockSupportEstimate.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradient_product_local (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (x : M)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y)
    (hh : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y)
    (hgf : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g f)) x)
    (hgh : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g h)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g (fun y => f y * h y))) x := by
  have hr := mdifferentiableAt_add_section
    (hf.self_of_nhds.smul_section hgh)
    (hh.self_of_nhds.smul_section hgf)
  apply hr.congr_of_eventuallyEq
  filter_upwards [hf, hh] with y hfy hhy
  exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I)))
    (gradientFun_mul g hfy hhy)

private theorem gradient_const_mul_local (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (a : ℝ)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y)
    (hg : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g f)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) g (fun y => a * f y))) x := by
  apply (hg.smul_const_section (a := a)).congr_of_eventuallyEq
  filter_upwards [hf] with y hy
  exact congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I)))
    (gradientFun_const_smul g a hy)

private theorem clock_pair_regular
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T ε A t : ℝ) (χ : ℝ → M → ℝ) (x : M)
    (F : ParabolicCutoffLowerSupportAt G T ε χ t x)
    (u v : ℝ → M → ℝ)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hv_time : DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hu_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y)
    (hu_grad : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) (G.metric t) (u t))) x)
    (hv_grad : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (gradientFun (I := I) (G.metric t) (v t))) x) :
    DifferentiableWithinAt ℝ
        (fun s => s * (F.phi s x ^ 2 * u s x) + A * (F.phi s x * v s x))
        (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z => t * (F.phi t z ^ 2 * u t z) + A * (F.phi t z * v t z)) y) ∧
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% (gradientFun (I := I) (G.metric t)
          (fun z => t * (F.phi t z ^ 2 * u t z) + A * (F.phi t z * v t z)))) x := by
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
  have hUgrad := gradient_product_local (G.metric t) (q t) (u t) x
    hqspace hu_space hqgrad hu_grad
  have hVgrad := gradient_product_local (G.metric t) (φ t) (v t) x
    F.space_diff_nhds hv_space F.grad_diff hv_grad
  have hclocktime : DifferentiableWithinAt ℝ
      (fun s => s * U s x) (Icc 0 T) t :=
    differentiableWithinAt_id.mul hUtime
  have hclockspace := hUspace.mono fun y hy =>
    (mdifferentiableAt_const (c := t)).mul hy
  have hclockgrad := gradient_const_mul_local (G.metric t) (U t) x t hUspace hUgrad
  have hAtime := hVtime.const_mul A
  have hAspace := hVspace.mono fun y hy =>
    (mdifferentiableAt_const (c := A)).mul hy
  have hAgrad := gradient_const_mul_local (G.metric t) (V t) x A hVspace hVgrad
  have hsumspace := hclockspace.and hAspace |>.mono fun y hy => hy.1.add hy.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_two, U, V, q, φ, Pi.mul_def, Pi.add_def] using hclocktime.add hAtime
  · simpa only [pow_two, U, V, q, φ, Pi.mul_def, Pi.add_def] using hsumspace
  · have hr := mdifferentiableAt_add_section hclockgrad hAgrad
    apply hr.congr_of_eventuallyEq
    filter_upwards [hclockspace, hAspace] with y hcy hay
    apply congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I)))
    simpa only [pow_two, U, V, q, φ, Pi.mul_def, Pi.add_def] using gradientFun_add (G.metric t) hcy hay

variable [I.Boundaryless]

section FiniteSupport

variable
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T K ε a b A : ℝ) (hT : 0 < T) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 + 18 * ε * T ≤ A)
    (χ u v w : ℝ → M → ℝ) (Cpt : Set M) (hCpt : IsCompact Cpt)
    (hχcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hχrange : ∀ t ∈ Icc 0 T, ∀ x : M, χ t x ∈ Icc 0 1)
    (hχout : ∀ t ∈ Icc 0 T, ∀ x ∉ Cpt, χ t x = 0)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ Cpt))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc 0 T ×ˢ Cpt))
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ x : M, 0 < χ t x → 0 ≤ u t x ∧ 0 ≤ v t x)
    (hvK : ∀ t ∈ Icc 0 T, ∀ x : M, 0 < χ t x → v t x ≤ K ^ 2)
    (hw : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x → 0 ≤ w t x)
    (hcut : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      Nonempty (ParabolicCutoffLowerSupportAt G T ε χ t x))
    (hu_time : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hv_time : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t)
    (hu_space : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) y)
    (hu_grad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% (gradientFun (I := I) (G.metric t) (u t))) x)
    (hv_grad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% (gradientFun (I := I) (G.metric t) (v t))) x)
    (hgu : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) (u t) x)
        (gradientFun (I := I) (G.metric t) (u t) x) ≤ 4 * u t x * w t x)
    (hgv : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      (G.metric t).inner x
        (gradientFun (I := I) (G.metric t) (v t) x)
        (gradientFun (I := I) (G.metric t) (v t) x) ≤ 4 * v t x * u t x)
    (hPu : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      parabolicOperatorWithDrift G T (fun _ _ => 0) u t x ≤ -2 * w t x + a * u t x)
    (hPv : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, 0 < χ t x →
      parabolicOperatorWithDrift G T (fun _ _ => 0) v t x ≤ -2 * u t x + b)

include hT hε ha hb hA hCpt hχcont hχrange hχout hucont hvcont hnonneg hvK hw hcut
  hu_time hv_time hu_space hv_space hu_grad hv_grad hgu hgv hPu hPv

theorem clock_cutoff_pair_bound :
    ∀ t ∈ Icc 0 T, ∀ x : M,
      t * (χ t x ^ 2 * u t x) + A * (χ t x * v t x) ≤
        Real.exp (a * t) * (A * K ^ 2 + (A * b + 5 * A * ε * K ^ 2) * t) := by
  let Q := fun t x => t * (χ t x ^ 2 * u t x) + A * (χ t x * v t x)
  let B := A * b + 5 * A * ε * K ^ 2
  have hA0 : 0 ≤ A := by
    have heT : 0 ≤ 18 * ε * T := by positivity
    linarith only [hA, heT]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAK : 0 ≤ A * K ^ 2 := mul_nonneg hA0 (sq_nonneg K)
  have hχCpt : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ Cpt) :=
    hχcont.mono (prod_mono subset_rfl (subset_univ _))
  have hQc : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (Icc 0 T ×ˢ Cpt) :=
    (continuous_fst.continuousOn.mul ((hχCpt.pow 2).mul hucont)).add
      (continuousOn_const.mul (hχCpt.mul hvcont))
  have hQout : ∀ t ∈ Icc 0 T, ∀ x ∉ Cpt, Q t x ≤ 0 := by
    intro t ht x hx
    simp only [Q, hχout t ht x hx, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, mul_zero, add_zero, le_refl]
  have hQinit : ∀ x : M, Q 0 x ≤ A * K ^ 2 := by
    intro x
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    by_cases hpos : 0 < χ 0 x
    · have hv0 := (hnonneg 0 hz x hpos).2
      have hprod : χ 0 x * v 0 x ≤ K ^ 2 := by
        calc
          _ ≤ 1 * v 0 x := mul_le_mul_of_nonneg_right (hχrange 0 hz x).2 hv0
          _ ≤ K ^ 2 := by simpa only [one_mul] using hvK 0 hz x hpos
      simpa only [Q, zero_mul, zero_add] using mul_le_mul_of_nonneg_left hprod hA0
    · have hzero : χ 0 x = 0 :=
        le_antisymm (le_of_not_gt hpos) (hχrange 0 hz x).1
      simpa only [Q, hzero, zero_mul, mul_zero, add_zero] using hAK
  have hQbound := scalar_linear_reaction_bound_support G T hT (fun _ _ => 0)
    Q Cpt hCpt a B (A * K ^ 2) ha hB hAK hQc hQout hQinit
    (fun t ht htpos x hQpos => by
      have hχpos : 0 < χ t x := by
        by_contra hnpos
        have hzero : χ t x = 0 :=
          le_antisymm (le_of_not_gt hnpos) (hχrange t ht x).1
        simp only [Q, hzero, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
          mul_zero, add_zero, lt_self_iff_false] at hQpos
      obtain ⟨F⟩ := hcut t ht htpos x hχpos
      let V := fun s y => s * (F.phi s y ^ 2 * u s y) + A * (F.phi s y * v s y)
      have hr := clock_pair_regular G T ε A t χ x F u v
        (hu_time t ht htpos x hχpos) (hv_time t ht htpos x hχpos)
        (hu_space t ht htpos x hχpos) (hv_space t ht htpos x hχpos)
        (hu_grad t ht htpos x hχpos) (hv_grad t ht htpos x hχpos)
      refine ⟨V, ?_, ?_, hr.1, hr.2.1, hr.2.2, ?_⟩
      · simp only [V, Q, F.eq_at]
      · have hχnear : ∀ᶠ p in 𝓝[spacetimeSlab (M := M) T] (t, x),
            0 < χ p.1 p.2 :=
          Tendsto.eventually_const_lt hχpos (hχcont (t, x) ⟨ht, mem_univ x⟩)
        filter_upwards [F.lower_nhds, hχnear, self_mem_nhdsWithin] with p hp hpχ hpSlab
        have hpt : p.1 ∈ Icc 0 T := hpSlab.1
        obtain ⟨hup, hvp⟩ := hnonneg p.1 hpt p.2 hpχ
        have hupper := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1 hp.2 2) hup) hpt.1
        have hlower := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp.2 hvp) hA0
        exact add_le_add hupper hlower
      · exact parabolic_clock_cutoff_pair_le G T ε T t χ x F
          ((uniqueDiffOn_Icc hT) t ht) hε ht (hχrange t ht x)
          u v (w t x) a b (K ^ 2) A
          (hnonneg t ht x hχpos).1 (hnonneg t ht x hχpos).2
          (hw t ht htpos x hχpos) (hvK t ht x hχpos) ha hb hA
          (hu_time t ht htpos x hχpos) (hv_time t ht htpos x hχpos)
          (hu_space t ht htpos x hχpos) (hv_space t ht htpos x hχpos)
          (hu_grad t ht htpos x hχpos) (hv_grad t ht htpos x hχpos)
          (hgu t ht htpos x hχpos) (hgv t ht htpos x hχpos)
          (hPu t ht htpos x hχpos) (hPv t ht htpos x hχpos))
  exact hQbound

theorem upper_energy_bound_of_clock_cutoff :
    ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M, χ t x = 1 →
      u t x ≤ Real.exp (a * t) *
        (A * K ^ 2 + (A * b + 5 * A * ε * K ^ 2) * t) / t := by
  have hQ := clock_cutoff_pair_bound
    (G := G) (T := T) (K := K) (ε := ε) (a := a) (b := b) (A := A)
    (hT := hT) (hε := hε) (ha := ha) (hb := hb) (hA := hA)
    (χ := χ) (u := u) (v := v) (w := w) (Cpt := Cpt) (hCpt := hCpt)
    (hχcont := hχcont) (hχrange := hχrange) (hχout := hχout)
    (hucont := hucont) (hvcont := hvcont) (hnonneg := hnonneg) (hvK := hvK)
    (hw := hw) (hcut := hcut) (hu_time := hu_time) (hv_time := hv_time)
    (hu_space := hu_space) (hv_space := hv_space) (hu_grad := hu_grad) (hv_grad := hv_grad)
    (hgu := hgu) (hgv := hgv) (hPu := hPu) (hPv := hPv)
  have hA0 : 0 ≤ A := by
    have heT : 0 ≤ 18 * ε * T := by positivity
    linarith only [hA, heT]
  intro t ht htpos x hχone
  have hv0 := (hnonneg t ht x (by rw [hχone]; norm_num)).2
  have hAv : 0 ≤ A * v t x := mul_nonneg hA0 hv0
  have hh := hQ t ht x
  simp only [hχone, one_pow, one_mul] at hh
  apply (le_div_iff₀ htpos).2
  nlinarith only [hh, hAv]

end FiniteSupport

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Energy/ClockSupportEstimate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Scaling/ScaledSpeed.lean ======
section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis

theorem scaled_speed_bound
    (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤
      min (1 / 100 : ℝ) (1 / (16 * (1 + 2 * A + 4 * (n : ℝ) ^ 2) ^ 2)))
    (F F' : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hLscale : L ≤ Real.sqrt epsilon)
    (hF : ∀ q ∈ Icc (0 : ℝ) L, 0 ≤ F q)
    (hderiv : ∀ q ∈ Icc (0 : ℝ) L, HasDerivAt F (F' q) q)
    (hbound : ∀ q ∈ Icc (0 : ℝ) L,
      |F' q| ≤ 4 * A * q ^ 2 * Real.sqrt (F q) + 4 * (n : ℝ) ^ 2 * q * F q)
    (hinit : F 0 ≤ 1 / (25 * epsilon)) :
    ∀ q ∈ Icc (0 : ℝ) L, F q ≤ 1 / (15 * epsilon) := by
  let C : ℝ := 1 + 2 * A + 4 * (n : ℝ) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have heps100 : epsilon ≤ 1 / 100 := hepsilonSmall.trans (min_le_left _ _)
  have hepsC : epsilon ≤ 1 / (16 * C ^ 2) := hepsilonSmall.trans (min_le_right _ _)
  have hroot : Real.sqrt epsilon ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith only [heps100]⟩
  have hCsq : (C * Real.sqrt epsilon) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * C ^ 2)).mp hepsC
    rw [mul_pow, Real.sq_sqrt hepsilon.le]
    nlinarith only [hmul]
  have hCroot : C * Real.sqrt epsilon ≤ 1 / 4 :=
    (sq_le_sq₀ (mul_nonneg hC.le (Real.sqrt_nonneg epsilon)) (by norm_num)).mp hCsq
  have hlinear (q : ℝ) (hq : q ∈ Icc (0 : ℝ) L) : |F' q| ≤ C * F q + C := by
    have hq1 : q ≤ 1 := hq.2.trans (hLscale.trans hroot)
    have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hq.1, hq1]
    have hFq := hF q hq
    have hsqrt : 2 * Real.sqrt (F q) ≤ F q + 1 := by
      have hsquare := Real.sq_sqrt hFq
      nlinarith only [hsquare, sq_nonneg (Real.sqrt (F q) - 1)]
    have hgradScale := mul_le_mul_of_nonneg_right hq2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA) (Real.sqrt_nonneg (F q)))
    have hricScale := mul_le_mul_of_nonneg_right hq1
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (n : ℝ))) hFq)
    have hYoung := mul_le_mul_of_nonneg_left hsqrt
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA)
    have hraw := hbound q hq
    dsimp only [C]
    nlinarith only [hraw, hgradScale, hricScale, hYoung, hFq, hA, sq_nonneg (n : ℝ)]
  intro q hq
  have hsub : uIcc (0 : ℝ) q ⊆ Icc (0 : ℝ) L := by
    rw [uIcc_of_le hq.1]
    exact Icc_subset_Icc le_rfl hq.2
  have hgron := affineGronwall_of_abs_deriv_le F F' (t0 := 0) (t := q)
    (alpha := C) (beta := C) hC hC
    (fun s hs ↦ hF s (hsub hs)) (fun s hs ↦ hderiv s (hsub hs))
    (fun s hs ↦ hlinear s (hsub hs))
  rw [sub_zero, abs_of_nonneg hq.1, div_self hC.ne'] at hgron
  have hCq : C * q ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hq.2.trans hLscale) hC.le).trans hCroot
  have hexp : Real.exp (C * q) ≤ 4 / 3 := by
    have hnonneg := mul_nonneg hC.le hq.1
    have hlt : C * q < 1 := by linarith only [hCq]
    apply (Real.exp_bound_div_one_sub_of_interval hnonneg hlt).trans
    apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    nlinarith only [hCq]
  have hF0 : 0 ≤ F 0 := hF 0 ⟨le_rfl, hL⟩
  have hupper : F q ≤ (4 / 3 : ℝ) * (F 0 + 1) :=
    hgron.trans (mul_le_mul_of_nonneg_right hexp (by linarith only [hF0]))
  have hbudget : (4 / 3 : ℝ) * (F 0 + 1) ≤ 1 / (15 * epsilon) := by
    have hinitMul := (le_div_iff₀ (by positivity : 0 < 25 * epsilon)).mp hinit
    apply (le_div_iff₀ (by positivity : 0 < 15 * epsilon)).mpr
    nlinarith only [hinitMul, heps100]
  exact hupper.trans hbudget

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Scaling/ScaledSpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/FixedBallScalarGradient.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

private def curvatureCutoffEnergyConstant (n : ℕ) : ℝ :=
  Real.exp (2 * rmTowerCost n 1) * (1 + 18 * finiteDistanceCutoffConstant n) *
    (1 + rmTowerCost n 0 + 5 * finiteDistanceCutoffConstant n)

private theorem curvatureCutoffEnergyConstant_pos (n : ℕ) :
    0 < curvatureCutoffEnergyConstant n := by
  have hcut := finiteDistanceCutoffConstant_pos n
  have hcost := rmTowerCost_nonneg n 0
  unfold curvatureCutoffEnergyConstant
  positivity

def fixedBallCurvatureGradientConstant (n : ℕ) : ℝ :=
  curvatureCutoffEnergyConstant n * (4 * Real.exp ((n : ℝ) ^ 2)) ^ 6

theorem fixedBallCurvatureGradientConstant_pos (n : ℕ) :
    0 < fixedBallCurvatureGradientConstant n := by
  have hc := curvatureCutoffEnergyConstant_pos n
  unfold fixedBallCurvatureGradientConstant
  positivity

def fixedBallScalarGradientConstant (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 * Real.sqrt (fixedBallCurvatureGradientConstant n)

theorem fixedBallScalarGradientConstant_nonneg (n : ℕ) :
    0 ≤ fixedBallScalarGradientConstant n := by
  unfold fixedBallScalarGradientConstant
  positivity

private theorem first_two_reactions_le
    {v u K c₀ c₁ : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hvK : v ≤ K ^ 2) :
    c₀ * Real.sqrt v * Real.sqrt v * Real.sqrt v ≤ c₀ * K ^ 3 ∧
      c₁ * Real.sqrt v * Real.sqrt u * Real.sqrt u +
        c₁ * Real.sqrt u * Real.sqrt v * Real.sqrt u ≤ 2 * c₁ * K * u := by
  have hroot : Real.sqrt v ≤ K :=
    (Real.sqrt_le_sqrt hvK).trans_eq (Real.sqrt_sq hK)
  constructor
  · calc
      _ = c₀ * v * Real.sqrt v := by rw [mul_assoc c₀, Real.mul_self_sqrt hv]
      _ ≤ c₀ * K ^ 2 * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvK hc₀) hroot
          (Real.sqrt_nonneg _) (mul_nonneg hc₀ (sq_nonneg K))
      _ = _ := by ring
  · calc
      _ = 2 * c₁ * Real.sqrt v * (Real.sqrt u * Real.sqrt u) := by ring
      _ = 2 * c₁ * Real.sqrt v * u := by rw [Real.mul_self_sqrt hu]
      _ ≤ 2 * c₁ * K * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hroot (by positivity)) hu

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem curvature_norm_continuous_regular
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (L : ℝ) (hL : 0 < L) (hreg : Icc 0 L ⊆ D.regular) (k : ℕ) :
    ContinuousOn (fun p : ℝ × M => nablaKRm04NormSqIntrinsic S k p.1 p.2)
      (Icc 0 L ×ˢ (univ : Set M)) := by
  have hgram : ∀ (y₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (S.base.metric p.1) y₀ p.2 i j)
        (Icc 0 L ×ˢ (trivializationAt E (TangentSpace I) y₀).baseSet) := by
    intro y₀ i j
    let e := trivializationAt E (TangentSpace I : M → Type _) y₀
    let basis := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    let frame : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y := e.localFrame basis
    have hframe : IsLocalFrameOn I E ∞ frame e.baseSet := by
      simpa only [frame] using e.isLocalFrameOn_localFrame_baseSet I ∞ basis
    have hcomp := (hS.smoothMetric.frameCompSmooth frame hframe i j).mono
      (prod_mono hreg (Subset.refl _))
    refine hcomp.congr ?_
    intro p hp
    have hframe_eq (j : Fin (Module.finrank ℝ E)) :
        frame j p.2 = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) y₀ j p.2 := by
      dsimp only [frame]
      rw [e.localFrame_apply_of_mem_baseSet basis hp.2]
      change (e.linearEquivAt ℝ p.2 hp.2).symm (basis j) =
        e.symmL ℝ p.2 ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
      dsimp only [basis]
      rw [e.linearEquivAt_symm_apply, e.symmL_apply hp.2]
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, SolutionOn.family_metric]
    rw [hframe_eq i, hframe_eq j]
  have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 L)
    (uniqueDiffOn_Icc hL) hgram k).continuousOn
  apply hh.congr
  intro p _
  dsimp only
  unfold nablaKRm04NormSqIntrinsic
  rw [nablaKRm_eq_iterCov]
  rfl

omit [SigmaCompactSpace M] in
private theorem curvature_energy_of_finite_cutoff
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (R : ℝ) (hR : 0 < R) (hreg : Icc 0 (R ^ 2) ⊆ D.regular)
    (χ : ℝ → M → ℝ) (Cpt : Set M) (hCpt : IsCompact Cpt)
    (hχcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2)
      (spacetimeSlab (M := M) (R ^ 2)))
    (hχrange : ∀ s ∈ Icc 0 (R ^ 2), ∀ x, χ s x ∈ Icc (0 : ℝ) 1)
    (hχout : ∀ s ∈ Icc 0 (R ^ 2), ∀ x ∉ Cpt, χ s x = 0)
    (hcut : ∀ s ∈ Icc 0 (R ^ 2), 0 < s → ∀ x, 0 < χ s x →
      Nonempty (ParabolicCutoffLowerSupportAt (I := I) (flowG S) (R ^ 2)
        (finiteDistanceCutoffConstant (Module.finrank ℝ E) / R ^ 2) χ s x))
    (hzero : ∀ s ∈ Icc 0 (R ^ 2), ∀ x, 0 < χ s x →
      nablaKRm04NormSqIntrinsic S 0 s x ≤ (1 / R ^ 2) ^ 2)
    (O : M) (hχone : χ (R ^ 2) O = 1) :
    nablaKRm04NormSqIntrinsic S 1 (R ^ 2) O ≤
      curvatureCutoffEnergyConstant (Module.finrank ℝ E) / R ^ 6 := by
  let n := Module.finrank ℝ E
  let L := R ^ 2
  let K := 1 / R ^ 2
  let ε := finiteDistanceCutoffConstant n / R ^ 2
  let a := 2 * rmTowerCost n 1 * K
  let b := rmTowerCost n 0 * K ^ 3
  let A := 1 + 18 * finiteDistanceCutoffConstant n
  let W := nablaKRm04NormSqIntrinsic S
  have hL : 0 < L := sq_pos_of_pos hR
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hε : 0 ≤ ε := by
    exact div_nonneg (finiteDistanceCutoffConstant_pos n).le (sq_nonneg R)
  have ha : 0 ≤ a := by
    exact mul_nonneg (mul_nonneg (by norm_num) (rmTowerCost_nonneg n 1)) hK
  have hb : 0 ≤ b := mul_nonneg (rmTowerCost_nonneg n 0) (pow_nonneg hK 3)
  have hA : 1 + 18 * ε * L ≤ A := by
    dsimp only [ε, L, A]
    field_simp [hR.ne']
    rfl
  have hslab : Icc 0 L ⊆ D.carrier := fun s hs => D.regular_subset (hreg hs)
  have hnonneg (j : ℕ) (s : ℝ) (x : M) : 0 ≤ W j s x :=
    nablaKRm04NormSqIntrinsic_nonneg S j s x
  have htime (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 L) (x : M) :
      DifferentiableWithinAt ℝ (fun t => W j t x) (Icc 0 L) s := by
    obtain ⟨d, hd, _⟩ := towerHeatBoundOn_of_solution S hS j ⟨s, hreg hs⟩ x
    exact (hd.mono hslab).differentiableWithinAt
  have hcont (j : ℕ) :
      ContinuousOn (fun p : ℝ × M => W j p.1 p.2) (Icc 0 L ×ˢ Cpt) :=
    (curvature_norm_continuous_regular S hS L hL hreg j).mono
      (prod_mono (Subset.refl _) (subset_univ _))
  have hspace (j : ℕ) (s : ℝ) (x : M) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (W j s) y :=
    Eventually.of_forall fun y =>
      (nablaKNorm_smooth S s j).contMDiffAt.mdifferentiableAt (by simp)
  have hgrad (j : ℕ) (s : ℝ) (x : M) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% (gradientFun (I := I) (S.base.metric s) (W j s))) x :=
    gradientFun_mdiffAt (S.base.metric s) (nablaKNorm_smooth S s j) x
  have hheat (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 L) (x : M) :
      parabolicOperatorWithDrift (flowG S) L (fun _ _ => 0) (W j) s x ≤
        -2 * W (j + 1) s x + towerReactionSum W (rmTowerCost n j) j s x := by
    obtain ⟨d, hd, hle⟩ := towerHeatBoundOn_of_solution S hS j ⟨s, hreg hs⟩ x
    have hderiv := (hd.mono hslab).derivWithin ((uniqueDiffOn_Icc hL) s hs)
    rw [parabolicOperatorWithDrift_eq, hderiv, heatOperatorWithDrift_zero_drift]
    change d - nablaKNormLap S j s x ≤ _
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hle)
  have hreaction (s : ℝ) (hs : s ∈ Icc 0 L) (x : M) (hx : 0 < χ s x) :
      towerReactionSum W (rmTowerCost n 0) 0 s x ≤ b ∧
        towerReactionSum W (rmTowerCost n 1) 1 s x ≤ a * W 1 s x := by
    have hr := first_two_reactions_le
      (hnonneg 0 s x) (hnonneg 1 s x) hK
      (rmTowerCost_nonneg n 0) (rmTowerCost_nonneg n 1) (hzero s hs x hx)
    simpa [towerReactionSum, Finset.sum_range_succ, a, b] using hr
  have hPu (s : ℝ) (hs : s ∈ Icc 0 L) (_ : 0 < s) (x : M) (hx : 0 < χ s x) :
      parabolicOperatorWithDrift (flowG S) L (fun _ _ => 0) (W 1) s x ≤
        -2 * W 2 s x + a * W 1 s x :=
    (hheat 1 s hs x).trans (add_le_add le_rfl (hreaction s hs x hx).2)
  have hPv (s : ℝ) (hs : s ∈ Icc 0 L) (_ : 0 < s) (x : M) (hx : 0 < χ s x) :
      parabolicOperatorWithDrift (flowG S) L (fun _ _ => 0) (W 0) s x ≤
        -2 * W 1 s x + b :=
    (hheat 0 s hs x).trans (add_le_add le_rfl (hreaction s hs x hx).1)
  have hbound := DifferentialGeometry.Analysis.upper_energy_bound_of_clock_cutoff
    (G := flowG S) (T := L) (K := K) (ε := ε) (a := a) (b := b) (A := A)
    (hT := hL) (hε := hε) (ha := ha) (hb := hb) (hA := hA)
    (χ := χ) (u := W 1) (v := W 0) (w := W 2) (Cpt := Cpt) (hCpt := hCpt)
    (hχcont := hχcont) (hχrange := hχrange) (hχout := hχout)
    (hucont := hcont 1) (hvcont := hcont 0)
    (hnonneg := fun s _ x _ => ⟨hnonneg 1 s x, hnonneg 0 s x⟩)
    (hvK := hzero) (hw := fun s _ _ x _ => hnonneg 2 s x) (hcut := hcut)
    (hu_time := fun s hs _ x _ => htime 1 s hs x)
    (hv_time := fun s hs _ x _ => htime 0 s hs x)
    (hu_space := fun s _ _ x _ => hspace 1 s x)
    (hv_space := fun s _ _ x _ => hspace 0 s x)
    (hu_grad := fun s _ _ x _ => hgrad 1 s x)
    (hv_grad := fun s _ _ x _ => hgrad 0 s x)
    (hgu := fun s _ _ x _ => towerNorm_grad_le S 1 s x)
    (hgv := fun s _ _ x _ => towerNorm_grad_le S 0 s x)
    (hPu := hPu) (hPv := hPv)
    L ⟨hL.le, le_rfl⟩ hL O hχone
  have haL : a * L = 2 * rmTowerCost n 1 := by
    dsimp only [a, K, L]
    field_simp [hR.ne']
  rw [haL] at hbound
  have hscale : Real.exp (2 * rmTowerCost n 1) *
        (A * K ^ 2 + (A * b + 5 * A * ε * K ^ 2) * L) / L =
      curvatureCutoffEnergyConstant n / R ^ 6 := by
    dsimp only [A, K, b, ε, L, curvatureCutoffEnergyConstant]
    field_simp [hR.ne']
    ring
  exact hbound.trans_eq hscale

variable [T2Space (TangentBundle I M)]

theorem fixed_ball_curvature_and_scalar_gradient_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {time : RealTimeInterval.FlowTime D} (B : FlowMetricBall S time)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hreg : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.regular)
    (hRm : ∀ s ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      ∀ x ∈ B.set, B.radius ^ 4 * FlowMetricBall.rmNormSq S s x ≤ 1)
    (hcomplete : ∀ s ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.base.metric s))
    (hqual : ∃ Kqual : ℝ, 0 ≤ Kqual ∧
      ∀ s ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ x : M,
        normSq0S (I := I) (S.base.metric s) x 4 (S.base.rm04 s x) ≤ Kqual)
    (O : M)
    (hO : riemannianEDistOf (I := I) (S.base.metric (time : ℝ)) B.center O <
      ENNReal.ofReal (B.radius / 2))
    (b : RealTimeInterval.FlowTime D)
    (hb : (b : ℝ) ∈ Icc ((time : ℝ) - B.radius ^ 2 / 2) (time : ℝ)) :
    nablaKRm04NormSqIntrinsic S 1 (b : ℝ) O ≤
        fixedBallCurvatureGradientConstant (Module.finrank ℝ E) / B.radius ^ 6 ∧
      ∀ v : TangentSpace I O,
        |(S.base.metric (b : ℝ)).inner O
          (gradientFun (I := I) (S.base.metric (b : ℝ)) (S.scalar (b : ℝ)) O) v| ≤
          (fixedBallScalarGradientConstant (Module.finrank ℝ E) / B.radius ^ 3) *
            Real.sqrt ((S.base.metric (b : ℝ)).inner O v v) := by
  let n := Module.finrank ℝ E
  let R := B.radius / (4 * Real.exp ((n : ℝ) ^ 2))
  let a := (b : ℝ) - R ^ 2
  let S0 := S.timeShift a
  let χ := finiteDistanceCutoff S0 R O
  let Cpt : Set M := {x | riemannianEDistOf (I := I)
    (S.base.metric (time : ℝ)) B.center x ≤ ENNReal.ofReal B.radius}
  have hR : 0 < R := div_pos B.radius_pos (mul_pos (by norm_num) (Real.exp_pos _))
  have hRquarter : R ≤ B.radius / 4 := by
    have he : 1 ≤ Real.exp ((n : ℝ) ^ 2) := Real.one_le_exp (sq_nonneg _)
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.exp_pos _))).2
    nlinarith only [he, B.radius_pos]
  have hRr : R ≤ B.radius := hRquarter.trans (by linarith [B.radius_pos])
  have hwindow : Icc ((b : ℝ) - R ^ 2) (b : ℝ) ⊆
      Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) := by
    have hsquare := pow_le_pow_left₀ hR.le hRquarter 2
    intro s hs
    refine ⟨?_, hs.2.trans hb.2⟩
    nlinarith only [hs.1, hb.1, hsquare, sq_nonneg B.radius]
  have hcutoff := fixed_ball_finite_distance_cutoff S hS B
    hslab hreg hRm hcomplete hqual O hO b hb
  change IsCompact Cpt ∧
    (∀ s ∈ Icc 0 (R ^ 2), ∀ x, χ s x ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc 0 (R ^ 2), χ s O = 1) ∧
    ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (spacetimeSlab (M := M) (R ^ 2)) ∧
    (∀ s ∈ Icc 0 (R ^ 2), ∀ x, x ∉ Cpt → χ s x = 0) ∧
    (∀ s ∈ Icc 0 (R ^ 2), ∀ x, 0 < χ s x → x ∈ B.set) ∧
    (∀ s ∈ Icc 0 (R ^ 2), 0 < s → ∀ x, 0 < χ s x →
      Nonempty (ParabolicCutoffLowerSupportAt (I := I) (flowG S0) (R ^ 2)
        (finiteDistanceCutoffConstant n / R ^ 2) χ s x)) ∧
    (∀ s x, χ s x = DifferentialGeometry.Analysis.CutoffProfile.evalue
      (ENNReal.ofReal ((8 / R) * Real.exp (((n : ℝ) ^ 2 / R ^ 2) * s)) *
        riemannianEDistOf (I := I) (S.base.metric (s + a)) O x)) ∧
    (∀ s ∈ Icc 0 (R ^ 2), s + a ∈ Icc ((b : ℝ) - R ^ 2) (b : ℝ) ∧
      s + a ∈ D.regular) at hcutoff
  obtain ⟨hCpt, hχrange, hχcenter, hχcont, hχout, hχset, hcut, _hformula, hclock⟩ := hcutoff
  have hreg0 : Icc 0 (R ^ 2) ⊆ (D.timeShift a).regular :=
    fun s hs => (hclock s hs).2
  have hzero (s : ℝ) (hs : s ∈ Icc 0 (R ^ 2)) (x : M) (hx : 0 < χ s x) :
      nablaKRm04NormSqIntrinsic S0 0 s x ≤ (1 / R ^ 2) ^ 2 := by
    have hraw := hRm (s + a) (hwindow (hclock s hs).1) x (hχset s hs x hx)
    have hn := nablaKRm04NormSqIntrinsic_nonneg S0 0 s x
    have heq : nablaKRm04NormSqIntrinsic S0 0 s x =
        FlowMetricBall.rmNormSq S (s + a) x := rfl
    rw [← heq] at hraw
    have hsmall : R ^ 4 * nablaKRm04NormSqIntrinsic S0 0 s x ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRr 4) hn).trans hraw
    have hh : nablaKRm04NormSqIntrinsic S0 0 s x ≤ 1 / R ^ 4 :=
      (le_div_iff₀ (pow_pos hR 4)).2 (by simpa only [mul_comm] using hsmall)
    convert hh using 1
    ring
  have henergy := curvature_energy_of_finite_cutoff S0 (isSolutionOn_timeShift hS a)
    R hR hreg0 χ Cpt hCpt hχcont hχrange hχout hcut hzero O
    (hχcenter (R ^ 2) ⟨(sq_pos_of_pos hR).le, le_rfl⟩)
  have htime : R ^ 2 + a = (b : ℝ) := by dsimp only [a]; ring
  have hsame : nablaKRm04NormSqIntrinsic S0 1 (R ^ 2) O =
      nablaKRm04NormSqIntrinsic S 1 (b : ℝ) O := by
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm_eq_iterCov, nablaKRm_eq_iterCov]
    change normSq0S (I := I) (S.base.metric (R ^ 2 + a)) O 5
      (iterCov (I := I) (S.base.metric (R ^ 2 + a)) 4
        (S.base.rm04 (R ^ 2 + a)) 1 O) = _
    rw [htime]
  rw [hsame] at henergy
  have hscale : curvatureCutoffEnergyConstant n / R ^ 6 =
      fixedBallCurvatureGradientConstant n / B.radius ^ 6 := by
    dsimp only [fixedBallCurvatureGradientConstant, R]
    rw [div_pow]
    field_simp [B.radius_pos.ne', (Real.exp_pos ((n : ℝ) ^ 2)).ne']
  have hderiv := henergy.trans_eq hscale
  refine ⟨hderiv, ?_⟩
  intro v
  have hpair := DifferentialGeometry.Geometry.Curvature.scalar_gradient_inner_le_nablaRm
    (S.base.metric (b : ℝ)) O v
  have hnorm : normSq0S (I := I) (S.base.metric (b : ℝ)) O 5
      (iterCov (I := I) (S.base.metric (b : ℝ)) 4
        (metricRm04 (I := I) (S.base.metric (b : ℝ))) 1 O) =
      nablaKRm04NormSqIntrinsic S 1 (b : ℝ) O := by
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm_eq_iterCov]
    rfl
  rw [hnorm] at hpair
  have hC := (fixedBallCurvatureGradientConstant_pos n).le
  have hroot : Real.sqrt (nablaKRm04NormSqIntrinsic S 1 (b : ℝ) O) ≤
      Real.sqrt (fixedBallCurvatureGradientConstant n) / B.radius ^ 3 := by
    have hs := Real.sqrt_le_sqrt hderiv
    have heq : fixedBallCurvatureGradientConstant n / B.radius ^ 6 =
        (Real.sqrt (fixedBallCurvatureGradientConstant n) / B.radius ^ 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hC]
      ring
    rw [heq, Real.sqrt_sq
      (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg B.radius_pos.le 3))] at hs
    exact hs
  calc
    _ ≤ (n : ℝ) ^ 3 * Real.sqrt (nablaKRm04NormSqIntrinsic S 1 (b : ℝ) O) *
        Real.sqrt ((S.base.metric (b : ℝ)).inner O v v) := hpair
    _ ≤ (n : ℝ) ^ 3 *
        (Real.sqrt (fixedBallCurvatureGradientConstant n) / B.radius ^ 3) *
          Real.sqrt ((S.base.metric (b : ℝ)).inner O v v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [fixedBallScalarGradientConstant]; ring

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/FixedBallScalarGradient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRaySpeed.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

def originalRaySpeedEpsilon (n : ℕ) : ℝ :=
  min (1 / 100 : ℝ)
    (1 / (16 * (1 + 2 * fixedBallScalarGradientConstant n + 4 * (n : ℝ) ^ 2) ^ 2))

theorem originalRaySpeedEpsilon_pos (n : ℕ) : 0 < originalRaySpeedEpsilon n := by
  have hA := fixedBallScalarGradientConstant_nonneg n
  unfold originalRaySpeedEpsilon
  apply lt_min
  · norm_num
  · positivity

private theorem scaled_ray_derivative_bound
    (r A N q U G Q : ℝ) (hr : 0 < r) (hq : 0 ≤ q)
    (hG : |G| ≤ (A / r ^ 3) * Real.sqrt U)
    (hQ : |Q| ≤ (N / r ^ 2) * U) :
    |r * (4 * (r * q) ^ 2 * G - 4 * (r * q) * Q)| ≤
      4 * A * q ^ 2 * Real.sqrt U + 4 * N * q * U := by
  have hrs : 0 ≤ r * q := mul_nonneg hr.le hq
  have hraw : |4 * (r * q) ^ 2 * G - 4 * (r * q) * Q| ≤
      4 * (r * q) ^ 2 * |G| + 4 * (r * q) * |Q| := by
    apply (abs_sub _ _).trans_eq
    simp only [abs_mul, abs_of_nonneg hrs,
      abs_of_nonneg (sq_nonneg (r * q))]
    norm_num
  have hcoeff : 4 * (r * q) ^ 2 * |G| + 4 * (r * q) * |Q| ≤
      4 * (r * q) ^ 2 * ((A / r ^ 3) * Real.sqrt U) +
        4 * (r * q) * ((N / r ^ 2) * U) :=
    add_le_add (mul_le_mul_of_nonneg_left hG (by positivity))
      (mul_le_mul_of_nonneg_left hQ (by positivity))
  rw [abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (4 * (r * q) ^ 2 * ((A / r ^ 3) * Real.sqrt U) +
        4 * (r * q) * ((N / r ^ 2) * U)) :=
      mul_le_mul_of_nonneg_left (hraw.trans hcoeff) hr.le
    _ = _ := by field_simp [hr.ne']

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem lRegCurve_speedSq_le_of_local_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (p : M) (Z : TangentSpace I p)
    (r : ℝ) (hr : 0 < r) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤ originalRaySpeedEpsilon (Module.finrank ℝ E))
    (b : ℝ) (hb : 0 < b) (hbscale : b ≤ Real.sqrt epsilon * r)
    (hdom : b ∈ lRegularizedDomain S T p Z)
    (hZ : Real.sqrt ((S.base.metric T).inner p Z Z) ≤
      1 / (10 * Real.sqrt epsilon))
    (hgrad : ∀ s ∈ Icc (0 : ℝ) b,
      |(S.base.metric (T - s ^ 2)).inner (lRegularizedCurve S T p Z s)
        (gradientFun (I := I) (S.base.metric (T - s ^ 2))
          (S.scalar (T - s ^ 2)) (lRegularizedCurve S T p Z s))
        (lVelocity (I := I) (lRegularizedCurve S T p Z) s)| ≤
      (fixedBallScalarGradientConstant (Module.finrank ℝ E) / r ^ 3) *
        Real.sqrt (lRegularizedSpeedSq S T (lRegularizedCurve S T p Z) s))
    (hric : ∀ s ∈ Icc (0 : ℝ) b,
      |S.ricciAt (T - s ^ 2) (lRegularizedCurve S T p Z s)
        (vec2 (lVelocity (I := I) (lRegularizedCurve S T p Z) s)
          (lVelocity (I := I) (lRegularizedCurve S T p Z) s))| ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2) *
        lRegularizedSpeedSq S T (lRegularizedCurve S T p Z) s) :
    ∀ s ∈ Icc (0 : ℝ) b,
      lRegularizedSpeedSq S T (lRegularizedCurve S T p Z) s ≤ 1 / (15 * epsilon) := by
  let alpha : ℝ → M := lRegularizedCurve S T p Z
  let U : ℝ → ℝ := lRegularizedSpeedSq S T alpha
  let G : ℝ → ℝ := fun s ↦
    (S.base.metric (T - s ^ 2)).inner (alpha s)
      (gradientFun (I := I) (S.base.metric (T - s ^ 2))
        (S.scalar (T - s ^ 2)) (alpha s)) (lVelocity (I := I) alpha s)
  let Q : ℝ → ℝ := fun s ↦ S.ricciAt (T - s ^ 2) (alpha s)
    (vec2 (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))
  let F : ℝ → ℝ := fun q ↦ U (r * q)
  let F' : ℝ → ℝ := fun q ↦ r * (4 * (r * q) ^ 2 * G (r * q) - 4 * (r * q) * Q (r * q))
  let L : ℝ := b / r
  have hL : 0 ≤ L := div_nonneg hb.le hr.le
  have hLscale : L ≤ Real.sqrt epsilon := (div_le_iff₀ hr).mpr hbscale
  have hclock (q : ℝ) (hq : q ∈ Icc (0 : ℝ) L) : r * q ∈ Icc (0 : ℝ) b := by
    refine ⟨mul_nonneg hr.le hq.1, ?_⟩
    have h := (le_div_iff₀ hr).mp hq.2
    simpa only [mul_comm] using h
  have hreg := lRegularizedCurve_isLRegularizedCurveOn S hS T p Z hb hdom
  have hF (q : ℝ) (_hq : q ∈ Icc (0 : ℝ) L) : 0 ≤ F q :=
    lRegularizedSpeedSq_nonneg S T alpha (r * q)
  have hFderiv (q : ℝ) (hq : q ∈ Icc (0 : ℝ) L) : HasDerivAt F (F' q) q := by
    have hUderiv := hasDerivAt_lRegularizedSpeedSq S hS T hreg
      (by simpa only [uIcc_of_le hb.le] using hclock q hq)
    exact (hUderiv.comp q (hasDerivAt_const_mul r)).congr_deriv (mul_comm _ _)
  have hFbound (q : ℝ) (hq : q ∈ Icc (0 : ℝ) L) :
      |F' q| ≤ 4 * fixedBallScalarGradientConstant (Module.finrank ℝ E) * q ^ 2 *
        Real.sqrt (F q) + 4 * (Module.finrank ℝ E : ℝ) ^ 2 * q * F q := by
    exact scaled_ray_derivative_bound r (fixedBallScalarGradientConstant (Module.finrank ℝ E))
      ((Module.finrank ℝ E : ℝ) ^ 2) q (F q) (G (r * q)) (Q (r * q)) hr hq.1
      (hgrad (r * q) (hclock q hq)) (hric (r * q) (hclock q hq))
  have hT : T ∈ D.regular := by
    have hzero := lRegularizedDomain_segment S T p Z hdom le_rfl hb.le
    simpa using lRegularizedDomain_regularity S T p Z hzero
  have hU0 : U 0 = 4 * (S.base.metric T).inner p Z Z := by
    dsimp only [U, alpha, lRegularizedSpeedSq]
    norm_num only [zero_pow, sub_zero]
    rw [lRegularizedCurve_zero, lRegularizedCurve_velocity_zero S hS T p Z hT]
    rw [((S.base.metric T).inner p).map_smul, smul_apply,
      ((S.base.metric T).inner p Z).map_smul]
    simp only [smul_eq_mul]
    ring
  have hZnonneg : 0 ≤ (S.base.metric T).inner p Z Z := by
    by_cases hzero : Z = 0
    · rw [hzero]
      simp
    · exact ((S.base.metric T).pos p Z hzero).le
  have hZsq : (S.base.metric T).inner p Z Z ≤ (1 / (10 * Real.sqrt epsilon)) ^ 2 := by
    rw [← Real.sq_sqrt hZnonneg]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hZ
  have hinit : F 0 ≤ 1 / (25 * epsilon) := by
    change U (r * 0) ≤ _
    rw [mul_zero, hU0]
    calc
      _ ≤ 4 * (1 / (10 * Real.sqrt epsilon)) ^ 2 :=
        mul_le_mul_of_nonneg_left hZsq (by norm_num)
      _ = _ := by
        rw [div_pow, mul_pow, Real.sq_sqrt hepsilon.le]
        field_simp [hepsilon.ne']
        ring
  have hspeed := DifferentialGeometry.Analysis.scaled_speed_bound (Module.finrank ℝ E)
    (fixedBallScalarGradientConstant (Module.finrank ℝ E))
    (fixedBallScalarGradientConstant_nonneg _) epsilon hepsilon hepsilonSmall
    F F' L hL hLscale hF hFderiv hFbound hinit
  intro s hs
  have hq : s / r ∈ Icc (0 : ℝ) L :=
    ⟨div_nonneg hs.1 hr.le, div_le_div_of_nonneg_right hs.2 hr.le⟩
  have hcancel : r * (s / r) = s := by field_simp [hr.ne']
  simpa only [F, U, alpha, hcancel] using hspeed (s / r) hq

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRaySpeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRayLocalization.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

def originalRayLocalizationEpsilon (n : ℕ) : ℝ :=
  min (originalRaySpeedEpsilon n) (1 / (8 * (1 + (n : ℝ) ^ 2)))

theorem originalRayLocalizationEpsilon_pos (n : ℕ) :
    0 < originalRayLocalizationEpsilon n := by
  exact lt_min (originalRaySpeedEpsilon_pos n) (by positivity)

private theorem localization_metric_factor_le (n : ℕ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤ originalRayLocalizationEpsilon n) :
    Real.exp (2 * (n : ℝ) ^ 2 * epsilon) ≤ 4 / 3 := by
  have hsmall : epsilon ≤ 1 / (8 * (1 + (n : ℝ) ^ 2)) :=
    hepsilonSmall.trans (min_le_right _ _)
  have hmul := (le_div_iff₀ (by positivity : 0 < 8 * (1 + (n : ℝ) ^ 2))).mp hsmall
  have hquarter : 2 * (n : ℝ) ^ 2 * epsilon ≤ 1 / 4 := by
    nlinarith only [hmul, hepsilon.le]
  have hnonneg : 0 ≤ 2 * (n : ℝ) ^ 2 * epsilon := by positivity
  have hlt : 2 * (n : ℝ) ^ 2 * epsilon < 1 := by linarith only [hquarter]
  apply (Real.exp_bound_div_one_sub_of_interval hnonneg hlt).trans
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
  nlinarith only [hquarter]

private theorem first_exit_closed
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {gamma : ℝ → X} {b : ℝ} (hb : 0 < b)
    (hgamma : ContinuousOn gamma (Icc (0 : ℝ) b))
    (h0 : gamma 0 ∈ interior K) (hbK : gamma b ∉ K) :
    ∃ t : ℝ, t ∈ Ioc (0 : ℝ) b ∧
      (∀ s ∈ Icc (0 : ℝ) t, gamma s ∈ K) ∧ gamma t ∈ frontier K := by
  let J := Icc (0 : ℝ) b
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let gammaJ : J → X := fun t ↦ gamma t
  let A : Set J := gammaJ ⁻¹' (interior K)ᶜ
  have hgammaJ : Continuous gammaJ := hgamma.domRestrict
  have hA : IsClosed A := isOpen_interior.isClosed_compl.preimage hgammaJ
  have hbA : (⟨b, by simp [J, hb.le]⟩ : J) ∈ A := by
    change gamma b ∉ interior K
    exact fun h ↦ hbK (interior_subset h)
  obtain ⟨t, htA, htmin⟩ := hA.isCompact.exists_isMinOn
    ⟨⟨b, by simp [J, hb.le]⟩, hbA⟩ continuous_subtype_val.continuousOn
  have htNot : gamma (t : ℝ) ∉ interior K := htA
  have htne : (t : ℝ) ≠ 0 := by
    intro h
    apply htNot
    simpa only [h] using h0
  have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (Ne.symm htne)
  have hbefore : ∀ s ∈ Ico (0 : ℝ) t, gamma s ∈ interior K := by
    intro s hs
    by_contra hsNot
    let sJ : J := ⟨s, hs.1, hs.2.le.trans t.property.2⟩
    have hsA : sJ ∈ A := hsNot
    exact (not_le_of_gt hs.2) (htmin hsA)
  have htClosure : (t : ℝ) ∈ closure (Ico (0 : ℝ) t) := by
    rw [closure_Ico (Ne.symm htne)]
    exact ⟨htpos.le, le_rfl⟩
  have hcont : ContinuousWithinAt gamma (Ico (0 : ℝ) t) t :=
    (hgamma t t.property).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans t.property.2⟩
  have htK : gamma t ∈ K := by
    have h := hcont.mem_closure htClosure fun s hs ↦ interior_subset (hbefore s hs)
    simpa only [hK.closure_eq] using h
  refine ⟨t, ⟨htpos, t.property.2⟩, ?_, ?_⟩
  · intro s hs
    by_cases hst : s = t
    · simpa only [hst] using htK
    · exact interior_subset (hbefore s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩)
  · rw [frontier, hK.closure_eq]
    exact ⟨htK, htNot⟩

section Prefix

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] {D : RealTimeInterval}

private theorem original_ray_prefix_edist_lt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {time : RealTimeInterval.FlowTime D} (B : FlowMetricBall S time)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hreg : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.regular)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      ∀ x ∈ B.set, B.radius ^ 4 * FlowMetricBall.rmNormSq S t x ≤ 1)
    (hcomplete : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hqual : ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤ originalRayLocalizationEpsilon (Module.finrank ℝ E))
    (Z : TangentSpace I B.center)
    (hZ : Real.sqrt ((S.base.metric (time : ℝ)).inner B.center Z Z) ≤
      1 / (10 * Real.sqrt epsilon))
    (a : ℝ) (ha : 0 < a) (haScale : a ≤ Real.sqrt (epsilon * B.radius ^ 2))
    (haDom : a ∈ lRegularizedDomain S (time : ℝ) B.center Z)
    (hprefix : ∀ s ∈ Icc (0 : ℝ) a,
      riemannianEDistOf (S.base.metric (time : ℝ)) B.center
        (lRegularizedCurve S (time : ℝ) B.center Z s) ≤ ENNReal.ofReal (B.radius / 3)) :
    riemannianEDistOf (S.base.metric (time : ℝ)) B.center
      (lRegularizedCurve S (time : ℝ) B.center Z a) < ENNReal.ofReal (B.radius / 3) := by
  let T : ℝ := time
  let r : ℝ := B.radius
  let alpha : ℝ → M := lRegularizedCurve S T B.center Z
  let n := Module.finrank ℝ E
  have hr : 0 < r := B.radius_pos
  have hepsSpeed : epsilon ≤ originalRaySpeedEpsilon n :=
    hepsilonSmall.trans (min_le_left _ _)
  have heps100 : epsilon ≤ 1 / 100 :=
    hepsSpeed.trans (show originalRaySpeedEpsilon n ≤ 1 / 100 from min_le_left _ _)
  have heps1 : epsilon < 1 := by linarith only [heps100]
  have hscale : Real.sqrt (epsilon * r ^ 2) = Real.sqrt epsilon * r := by
    rw [Real.sqrt_mul hepsilon.le, Real.sqrt_sq hr.le]
  have hsquare (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) : s ^ 2 ≤ epsilon * r ^ 2 := by
    calc
      s ^ 2 ≤ (Real.sqrt (epsilon * r ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hs.1 (hs.2.trans haScale) 2
      _ = _ := Real.sq_sqrt (mul_nonneg hepsilon.le (sq_nonneg r))
  have hclock (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      T - s ^ 2 ∈ Icc (T - epsilon * r ^ 2) T :=
    ⟨by linarith only [hsquare s hs], sub_le_self _ (sq_nonneg s)⟩
  have hbig (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      T - s ^ 2 ∈ Icc (T - r ^ 2) T := by
    have h := mul_le_mul_of_nonneg_right heps1.le (sq_nonneg r)
    exact ⟨by linarith only [hsquare s hs, h], sub_le_self _ (sq_nonneg s)⟩
  have hlate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      T - s ^ 2 ∈ Icc (T - r ^ 2 / 2) T := by
    have h := mul_le_mul_of_nonneg_right heps100 (sq_nonneg r)
    exact ⟨by nlinarith only [hsquare s hs, h, sq_nonneg r],
      sub_le_self _ (sq_nonneg s)⟩
  have hhalf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      riemannianEDistOf (S.base.metric T) B.center (alpha s) < ENNReal.ofReal (r / 2) := by
    apply (hprefix s hs).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / 2)).mpr
    linarith only [hr]
  have hinball (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) : alpha s ∈ B.set := by
    change riemannianEDistOf (S.base.metric T) B.center (alpha s) < ENNReal.ofReal r
    exact (hhalf s hs).trans (by
      apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      linarith only [hr])
  have hgrad (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      |(S.base.metric (T - s ^ 2)).inner (alpha s)
        (gradientFun (I := I) (S.base.metric (T - s ^ 2))
          (S.scalar (T - s ^ 2)) (alpha s)) (lVelocity (I := I) alpha s)| ≤
        (fixedBallScalarGradientConstant n / r ^ 3) *
          Real.sqrt (lRegularizedSpeedSq S T alpha s) := by
    let clock : RealTimeInterval.FlowTime D := ⟨T - s ^ 2, hslab (hbig s hs)⟩
    have h := (fixed_ball_curvature_and_scalar_gradient_bound S hS B hslab hreg
      hRm hcomplete hqual (alpha s) (hhalf s hs) clock (hlate s hs)).2
    simpa only [lRegularizedSpeedSq] using h (lVelocity (I := I) alpha s)
  have hsqrt : Real.sqrt (1 / r ^ 4) = 1 / r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring,
      show 1 / (r ^ 2) ^ 2 = (1 / r ^ 2) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.mpr (sq_pos_of_pos hr)).le
  have hric (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      |S.ricciAt (T - s ^ 2) (alpha s)
        (vec2 (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s))| ≤
      ((n : ℝ) ^ 2 / r ^ 2) * lRegularizedSpeedSq S T alpha s := by
    have hcurv : normSq0S (I := I) (S.base.metric (T - s ^ 2)) (alpha s) 4
        (S.base.rm04 (T - s ^ 2) (alpha s)) ≤ 1 / r ^ 4 := by
      apply (le_div_iff₀ (pow_pos hr 4)).mpr
      simpa only [FlowMetricBall.rmNormSq, mul_comm] using hRm (T - s ^ 2) (hbig s hs) (alpha s) (hinball s hs)
    have h := ricci_quadratic_form_bound_of_solution_curvature_bound
      (I := I) S (alpha s) (lVelocity (I := I) alpha s) hcurv
    rw [← metricRicciAt_apply_eq_ricciTensor, hsqrt] at h
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, lRegularizedSpeedSq,
      n, div_eq_mul_inv, one_mul] using h
  have hspeed := lRegCurve_speedSq_le_of_local_bounds S hS T B.center Z
    r hr epsilon hepsilon hepsSpeed a ha (haScale.trans_eq hscale) haDom hZ hgrad hric
  have hmetric := fixed_set_metric_comparison_of_rm S hS T r hr hslab hreg hRm
    hepsilon heps1
  have hfactor := localization_metric_factor_le n epsilon hepsilon hepsilonSmall
  have hreference (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) :
      (S.base.metric T).inner (alpha s) (lVelocity (I := I) alpha s)
        (lVelocity (I := I) alpha s) ≤ 4 / (45 * epsilon) := by
    have hcomp := (hmetric (T - s ^ 2) (hclock s hs)).2
      (alpha s) (hinball s hs) (lVelocity (I := I) alpha s)
    calc
      _ ≤ Real.exp (2 * (n : ℝ) ^ 2 * epsilon) * lRegularizedSpeedSq S T alpha s := hcomp.1
      _ ≤ (4 / 3 : ℝ) * (1 / (15 * epsilon)) :=
        mul_le_mul hfactor (hspeed s hs) (lRegularizedSpeedSq_nonneg S T alpha s) (by norm_num)
      _ = _ := by field_simp [hepsilon.ne']; ring
  have hregular : IsLRegularizedCurveOn S T alpha (Icc (0 : ℝ) a) B.center Z := by
    simpa only [uIcc_of_le ha.le] using lRegularizedCurve_isLRegularizedCurveOn S hS T B.center Z ha haDom
  have hE := lRegCurve_reference_integrable (S.base.metric T) hregular
  have hEI : IntervalIntegrable (fun s ↦ (S.base.metric T).inner (alpha s)
      (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) volume 0 a := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le ha.le] using hE
  have hEC : curveEnergy (S.base.metric T) alpha 0 a ≤ a * (4 / (45 * epsilon)) := by
    have h := intervalIntegral.integral_mono_on ha.le hEI intervalIntegrable_const hreference
    simpa only [curveEnergy, lVelocity, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] using h
  have hdist := edistOf_le_budget (S.base.metric T) ha.le
    (lRegularizedCurve_c1On S hS T B.center Z haDom) hE hEC
  have hprodnonneg : 0 ≤ Real.sqrt a * Real.sqrt (a * (4 / (45 * epsilon))) := by positivity
  have hprodsq : (Real.sqrt a * Real.sqrt (a * (4 / (45 * epsilon)))) ^ 2 =
      a ^ 2 * (4 / (45 * epsilon)) := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]
    ring
  have hbudget : a ^ 2 * (4 / (45 * epsilon)) ≤ 4 * r ^ 2 / 45 := by
    calc
      _ ≤ (epsilon * r ^ 2) * (4 / (45 * epsilon)) :=
        mul_le_mul_of_nonneg_right (hsquare a ⟨ha.le, le_rfl⟩) (by positivity)
      _ = _ := by field_simp [hepsilon.ne']
  have hstrictsq : (Real.sqrt a * Real.sqrt (a * (4 / (45 * epsilon)))) ^ 2 < (r / 3) ^ 2 := by
    rw [hprodsq]
    nlinarith only [hbudget, sq_pos_of_pos hr]
  have hstrict : Real.sqrt a * Real.sqrt (a * (4 / (45 * epsilon))) < r / 3 :=
    (sq_lt_sq₀ hprodnonneg (by positivity)).mp hstrictsq
  have hdist' : riemannianEDistOf (S.base.metric T) B.center (alpha a) ≤
      ENNReal.ofReal (Real.sqrt a * Real.sqrt (a * (4 / (45 * epsilon)))) := by
    simpa only [alpha, lRegularizedCurve_zero, sub_zero] using hdist
  exact hdist'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)

end Prefix

section OriginalInjectivity

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] {D : RealTimeInterval}

theorem lRegCurve_mem_terminal_third_ball_of_fixed_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {time : RealTimeInterval.FlowTime D} (B : FlowMetricBall S time)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hreg : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.regular)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      ∀ x ∈ B.set, B.radius ^ 4 * FlowMetricBall.rmNormSq S t x ≤ 1)
    (hcomplete : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hqual : ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤ originalRayLocalizationEpsilon (Module.finrank ℝ E))
    (Z : TangentSpace I B.center)
    (hZ : Real.sqrt ((S.base.metric (time : ℝ)).inner B.center Z Z) ≤
      1 / (10 * Real.sqrt epsilon))
    (hinj : Z ∈ lInjDomain (E := E) (I := I) S (time : ℝ) B.center (epsilon * B.radius ^ 2)) :
    ∀ s ∈ Icc (0 : ℝ) (Real.sqrt (epsilon * B.radius ^ 2)),
      s ∈ lRegularizedDomain S (time : ℝ) B.center Z ∧
        riemannianEDistOf (S.base.metric (time : ℝ)) B.center
          (lRegularizedCurve S (time : ℝ) B.center Z s) < ENNReal.ofReal (B.radius / 3) := by
  let b : ℝ := Real.sqrt (epsilon * B.radius ^ 2)
  let alpha : ℝ → M := lRegularizedCurve S (time : ℝ) B.center Z
  let g := S.base.metric (time : ℝ)
  let K : Set M := {x | riemannianEDistOf g B.center x ≤ ENNReal.ofReal (B.radius / 3)}
  let O : Set M := {x | riemannianEDistOf g B.center x < ENNReal.ofReal (B.radius / 3)}
  have hr : 0 < B.radius := B.radius_pos
  obtain ⟨sigma, hsigma, hmin⟩ := hinj
  have hpositive : (Z, sigma) ∈ lExpPosDom S (time : ℝ) B.center := hmin.1
  have hsigmaDom := ((mem_lExpPosDom S (time : ℝ) B.center Z sigma).mp hpositive).2.2
  have hbDom : b ∈ lRegularizedDomain S (time : ℝ) B.center Z :=
    lRegularizedDomain_segment S (time : ℝ) B.center Z hsigmaDom (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt hsigma.le)
  have hdomain (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      s ∈ lRegularizedDomain S (time : ℝ) B.center Z :=
    lRegularizedDomain_segment S (time : ℝ) B.center Z hbDom hs.1 hs.2
  have hcont : Continuous (fun x : M ↦ riemannianEDistOf g B.center x) := by
    simpa only [riemannianEDistOf] using continuous_riemannianEDist g B.center
  have hK : IsClosed K := isClosed_le hcont continuous_const
  have hO : IsOpen O := isOpen_lt hcont continuous_const
  have hOK : O ⊆ interior K := by
    apply interior_maximal ?_ hO
    intro x hx
    change riemannianEDistOf g B.center x ≤ ENNReal.ofReal (B.radius / 3)
    exact (show riemannianEDistOf g B.center x < ENNReal.ofReal (B.radius / 3) from hx).le
  have hzero : alpha 0 ∈ O := by
    change riemannianEDistOf g B.center (lRegularizedCurve S (time : ℝ) B.center Z 0) < _
    rw [lRegularizedCurve_zero, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (show 0 < B.radius / 3 by positivity)
  have hclosed (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : alpha s ∈ K := by
    by_contra hsNot
    have hspos : 0 < s := by
      apply lt_of_le_of_ne hs.1
      intro h
      apply hsNot
      simpa only [← h] using interior_subset (hOK hzero)
    have hc1 := lRegularizedCurve_c1On S hS (time : ℝ) B.center Z (hdomain s hs)
    obtain ⟨a, ha, hprefix, hfront⟩ := first_exit_closed hK hspos hc1.continuousOn
      (hOK hzero) hsNot
    have hascale : a ≤ b := ha.2.trans hs.2
    have haDom := hdomain a ⟨ha.1.le, hascale⟩
    have hstrict := original_ray_prefix_edist_lt S hS B hslab hreg hRm hcomplete hqual
      epsilon hepsilon hepsilonSmall Z hZ a ha.1 hascale haDom hprefix
    have hinside : alpha a ∈ interior K := hOK hstrict
    exact hfront.2 hinside
  intro s hs
  refine ⟨hdomain s hs, ?_⟩
  by_cases hs0 : s = 0
  · subst s
    exact hzero
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    exact original_ray_prefix_edist_lt S hS B hslab hreg hRm hcomplete hqual
      epsilon hepsilon hepsilonSmall Z hZ s hspos hs.2 (hdomain s hs)
      (fun u hu ↦ hclosed u ⟨hu.1, hu.2.trans hs.2⟩)

end OriginalInjectivity

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalRayLocalization.lean ======
