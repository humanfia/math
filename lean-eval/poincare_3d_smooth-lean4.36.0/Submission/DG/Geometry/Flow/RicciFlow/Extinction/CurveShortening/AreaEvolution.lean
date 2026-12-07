-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/TimeJet/Convergence.lean, DifferentialGeometry/Analysis/Integration/Integral/UniformConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Naturality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Convergence.lean, DifferentialGeometry/Topology/LoopSpace/ContractibleNearby.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ContractibleLoopPerturbation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GenericCurves.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.UniformConvergence
import Submission.DG.Topology.LoopSpace.ImmersionStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaError.Density
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParabolicReconstruction
import Submission.DG.Geometry.Metric.Family.Retraction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic
import Submission.DG.Geometry.Metric.ShortGeodesicBounds
import Submission.DG.Geometry.Metric.Distance.Topology
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LoopModel
import Submission.DG.Topology.Manifold.IntervalExtension
import Submission.DG.Topology.Manifold.AddCircle.Descent
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BoundaryIsotopy
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ImmersedPersistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.Loops
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Topology.LoopSpace.GenericApproximation
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LeastAreaConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/TimeJet/Convergence.lean ======
section


noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_prod_fst_eq_fderivWithin
    {f : ℝ × ℝ → E} {s : Set ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f (univ ×ˢ s) q) (hq : q.2 ∈ s) :
    deriv (fun x => f (x, q.2)) q.1 =
      fderivWithin ℝ f (univ ×ˢ s) q (1, 0) := by
  simpa only [derivWithin_univ] using
    Calculus.derivWithin_prod_fst_of_hasFDerivWithinAt f
      (fderivWithin ℝ f (univ ×ˢ s) q) hq uniqueDiffWithinAt_univ
      hf.hasFDerivWithinAt

theorem derivWithin_prod_snd_eq_fderivWithin
    {f : ℝ × ℝ → E} {s : Set ℝ} {q : ℝ × ℝ}
    (hs : UniqueDiffWithinAt ℝ s q.2)
    (hf : DifferentiableWithinAt ℝ f (univ ×ˢ s) q) :
    derivWithin (fun t => f (q.1, t)) s q.2 =
      fderivWithin ℝ f (univ ×ˢ s) q (0, 1) := by
  have hh : HasDerivWithinAt (fun t : ℝ => (q.1, t)) ((0, 1) : ℝ × ℝ) s q.2 :=
    (hasDerivWithinAt_const q.2 s q.1).prodMk (hasDerivWithinAt_id q.2 s)
  exact (hf.hasFDerivWithinAt.comp_hasDerivWithinAt (t := univ ×ˢ s) q.2 hh
    (fun _ ht => ⟨mem_univ _, ht⟩)).derivWithin hs

theorem deriv_deriv_prod_fst_eq_iteratedFDerivWithin
    {f : ℝ × ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f (univ ×ˢ s)) {q : ℝ × ℝ} (hq : q.2 ∈ s) :
    deriv (deriv (fun x => f (x, q.2))) q.1 =
      iteratedFDerivWithin ℝ 2 f (univ ×ˢ s) q (fun _ => (1, 0)) := by
  have hu : UniqueDiffOn ℝ (univ ×ˢ s) := (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)).prod hs
  have hd : DifferentiableOn ℝ f (univ ×ˢ s) := hf.differentiableOn (by norm_num)
  have hfd : DifferentiableOn ℝ (fderivWithin ℝ f (univ ×ˢ s)) (univ ×ˢ s) :=
    (hf.fderivWithin hu (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hfun : deriv (fun x => f (x, q.2)) =
      fun x => fderivWithin ℝ f (univ ×ˢ s) (x, q.2) (1, 0) := by
    funext x
    exact deriv_prod_fst_eq_fderivWithin (hd (x, q.2) ⟨mem_univ _, hq⟩) hq
  rw [hfun, iteratedFDerivWithin_two_apply f hu ⟨mem_univ _, hq⟩]
  have hh : HasDerivAt (fun x : ℝ => (x, q.2)) ((1, 0) : ℝ × ℝ) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hcomp := (hfd q ⟨mem_univ _, hq⟩).hasFDerivWithinAt.comp_hasDerivAt (t := univ ×ˢ s) q.1 hh
    (Eventually.of_forall fun _ => ⟨mem_univ _, hq⟩)
  simpa only [Function.comp_apply, map_zero, add_zero] using
    (hcomp.clm_apply (hasDerivAt_const q.1 ((1, 0) : ℝ × ℝ))).deriv

theorem tendstoUniformlyOn_of_iteratedFDerivWithin_zero
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {f : ι → X → E} {g : X → E} {s K : Set X}
    (h : TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ 0 (f j) s)
      (iteratedFDerivWithin ℝ 0 g s) l K) :
    TendstoUniformlyOn f g l K := by
  have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const (fun _ : Fin 0 => (0 : X))).comp_tendstoUniformlyOn h
  simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using hh

theorem tendstoUniformlyOn_spacetime_derivatives_of_iteratedFDerivWithin
    {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → E} {g : ℝ × ℝ → E}
    {s : Set ℝ} {K : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hK : K ⊆ univ ×ˢ s)
    (hf : ∀ᶠ j in l, ContDiffOn ℝ 2 (f j) (univ ×ˢ s))
    (hg : ContDiffOn ℝ 2 g (univ ×ˢ s))
    (h : ∀ m ≤ 2, TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ m (f j) (univ ×ˢ s))
      (iteratedFDerivWithin ℝ m g (univ ×ˢ s)) l K) :
    TendstoUniformlyOn f g l K ∧
    TendstoUniformlyOn (fun j q => deriv (fun x => f j (x, q.2)) q.1)
      (fun q => deriv (fun x => g (x, q.2)) q.1) l K ∧
    TendstoUniformlyOn (fun j q => derivWithin (fun t => f j (q.1, t)) s q.2)
      (fun q => derivWithin (fun t => g (q.1, t)) s q.2) l K ∧
    TendstoUniformlyOn (fun j q => deriv (deriv (fun x => f j (x, q.2))) q.1)
      (fun q => deriv (deriv (fun x => g (x, q.2))) q.1) l K := by
  have hu : UniqueDiffOn ℝ (univ ×ˢ s) := (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)).prod hs
  refine ⟨tendstoUniformlyOn_of_iteratedFDerivWithin_zero (h 0 (by omega)), ?_, ?_, ?_⟩
  · have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (fun _ : Fin 1 => ((1, 0) : ℝ × ℝ))).comp_tendstoUniformlyOn (h 1 (by omega))
    refine (hh.congr ?_).congr_right ?_
    · filter_upwards [hf] with j hj q hq
      dsimp only [Function.comp_apply]
      rw [iteratedFDerivWithin_one_apply (hu q (hK hq))]
      exact (deriv_prod_fst_eq_fderivWithin (hj.differentiableOn (by norm_num) q (hK hq)) (hK hq).2).symm
    · intro q hq
      dsimp only [Function.comp_apply]
      rw [iteratedFDerivWithin_one_apply (hu q (hK hq))]
      exact (deriv_prod_fst_eq_fderivWithin (hg.differentiableOn (by norm_num) q (hK hq)) (hK hq).2).symm
  · have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (fun _ : Fin 1 => ((0, 1) : ℝ × ℝ))).comp_tendstoUniformlyOn (h 1 (by omega))
    refine (hh.congr ?_).congr_right ?_
    · filter_upwards [hf] with j hj q hq
      dsimp only [Function.comp_apply]
      rw [iteratedFDerivWithin_one_apply (hu q (hK hq))]
      exact (derivWithin_prod_snd_eq_fderivWithin (hs q.2 (hK hq).2)
        (hj.differentiableOn (by norm_num) q (hK hq))).symm
    · intro q hq
      dsimp only [Function.comp_apply]
      rw [iteratedFDerivWithin_one_apply (hu q (hK hq))]
      exact (derivWithin_prod_snd_eq_fderivWithin (hs q.2 (hK hq).2)
        (hg.differentiableOn (by norm_num) q (hK hq))).symm
  · have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (fun _ : Fin 2 => ((1, 0) : ℝ × ℝ))).comp_tendstoUniformlyOn (h 2 le_rfl)
    refine (hh.congr ?_).congr_right ?_
    · filter_upwards [hf] with j hj q hq
      exact (deriv_deriv_prod_fst_eq_iteratedFDerivWithin hs hj (hK hq).2).symm
    · intro q hq
      exact (deriv_deriv_prod_fst_eq_iteratedFDerivWithin hs hg (hK hq).2).symm

end DifferentialGeometry.Analysis
end

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuousOn_spacetime_derivatives
    {f : ℝ × ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f (univ ×ˢ s)) :
    ContinuousOn (fun q : ℝ × ℝ =>
      (f q, deriv (fun x => f (x, q.2)) q.1,
        deriv (deriv (fun x => f (x, q.2))) q.1,
        derivWithin (fun t => f (q.1, t)) s q.2)) (univ ×ˢ s) := by
  have hu : UniqueDiffOn ℝ (univ ×ˢ s) :=
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)).prod hs
  have hd : ContinuousOn (fderivWithin ℝ f (univ ×ˢ s)) (univ ×ˢ s) :=
    hf.continuousOn_fderivWithin hu (by norm_num)
  have hx : ContinuousOn (fun q : ℝ × ℝ => deriv (fun x => f (x, q.2)) q.1)
      (univ ×ˢ s) := by
    apply (hd.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))).congr
    intro q hq
    exact deriv_prod_fst_eq_fderivWithin (hf.differentiableOn (by norm_num) q hq) hq.2
  have ht : ContinuousOn
      (fun q : ℝ × ℝ => derivWithin (fun t => f (q.1, t)) s q.2) (univ ×ˢ s) := by
    apply (hd.clm_apply (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))).congr
    intro q hq
    exact derivWithin_prod_snd_eq_fderivWithin (hs q.2 hq.2)
      (hf.differentiableOn (by norm_num) q hq)
  have hxx : ContinuousOn
      (fun q : ℝ × ℝ => deriv (deriv (fun x => f (x, q.2))) q.1) (univ ×ˢ s) := by
    have hjet := hf.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hu
    have heval := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (fun _ : Fin 2 => ((1, 0) : ℝ × ℝ))).continuous.comp_continuousOn hjet
    apply heval.congr
    intro q hq
    exact deriv_deriv_prod_fst_eq_iteratedFDerivWithin hs hf hq.2
  exact hf.continuousOn.prodMk (hx.prodMk (hxx.prodMk ht))

private theorem tendstoUniformlyOn_prod_same_index
    {ι X Y Z : Type*} [UniformSpace Y] [UniformSpace Z]
    {l : Filter ι} {s : Set X} {f : ι → X → Y} {g : X → Y}
    {f' : ι → X → Z} {g' : X → Z}
    (h : TendstoUniformlyOn f g l s) (h' : TendstoUniformlyOn f' g' l s) :
    TendstoUniformlyOn (fun j x => (f j x, f' j x)) (fun x => (g x, g' x)) l s := by
  intro u hu
  exact (tendsto_id.prodMk tendsto_id).eventually ((h.prodMk h') u hu)

theorem tendstoUniformlyOn_spacetime_derivatives_prod_of_iteratedFDerivWithin
    {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → E} {g : ℝ × ℝ → E}
    {s : Set ℝ} {K : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hK : K ⊆ univ ×ˢ s)
    (hf : ∀ᶠ j in l, ContDiffOn ℝ 2 (f j) (univ ×ˢ s))
    (hg : ContDiffOn ℝ 2 g (univ ×ˢ s))
    (h : ∀ m ≤ 2, TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ m (f j) (univ ×ˢ s))
      (iteratedFDerivWithin ℝ m g (univ ×ˢ s)) l K) :
    TendstoUniformlyOn (fun j q =>
      (f j q, deriv (fun x => f j (x, q.2)) q.1,
        deriv (deriv (fun x => f j (x, q.2))) q.1,
        derivWithin (fun t => f j (q.1, t)) s q.2))
      (fun q => (g q, deriv (fun x => g (x, q.2)) q.1,
        deriv (deriv (fun x => g (x, q.2))) q.1,
        derivWithin (fun t => g (q.1, t)) s q.2)) l K := by
  obtain ⟨hv, hx, ht, hxx⟩ :=
    tendstoUniformlyOn_spacetime_derivatives_of_iteratedFDerivWithin hs hK hf hg h
  exact tendstoUniformlyOn_prod_same_index hv
    (tendstoUniformlyOn_prod_same_index hx (tendstoUniformlyOn_prod_same_index hxx ht))

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/TimeJet/Convergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/UniformConvergence.lean ======
section


noncomputable section
open Filter MeasureTheory Set
open scoped Topology

theorem TendstoUniformlyOn.intervalIntegral
    {P E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter A} {J : Set P} {a b : ℝ}
    {f : A → ℝ × P → E} {g : ℝ × P → E}
    (hfg : TendstoUniformlyOn f g l (uIcc a b ×ˢ J))
    (hf : ∀ᶠ i in l, ∀ t ∈ J, IntervalIntegrable (fun x => f i (x, t)) volume a b)
    (hg : ∀ t ∈ J, IntervalIntegrable (fun x => g (x, t)) volume a b) :
    TendstoUniformlyOn (fun i t => ∫ x in a..b, f i (x, t))
      (fun t => ∫ x in a..b, g (x, t)) l J := by
  rw [Metric.tendstoUniformlyOn_iff] at hfg ⊢
  intro ε hε
  have hden : 0 < 2 * (|b - a| + 1) := by positivity
  have hδ : 0 < ε / (2 * (|b - a| + 1)) := div_pos hε hden
  filter_upwards [hf, hfg (ε / (2 * (|b - a| + 1))) hδ] with i hi hclose t ht
  rw [dist_eq_norm, norm_sub_rev, ← intervalIntegral.integral_sub (hi t ht) (hg t ht)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (2 * (|b - a| + 1))) (fun x hx => ?_)).trans_lt ?_
  · exact (by simpa only [dist_eq_norm, norm_sub_rev] using
      (hclose (x, t) ⟨uIoc_subset_uIcc hx, ht⟩).le)
  · have hmul : ε / (2 * (|b - a| + 1)) * (2 * (|b - a| + 1)) = ε :=
      div_mul_cancel₀ ε hden.ne'
    nlinarith [abs_nonneg (b - a)]

end

section

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_mul_of_tendstoUniformlyOn_Icc
    {f : ℕ → ℝ → ℝ} {v g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlim : TendstoUniformlyOn f v atTop (Icc a b)) :
    Tendsto (fun n => ∫ x in Ioo a b, f n x * g x) atTop
      (𝓝 (∫ x in Ioo a b, v x * g x)) := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hprod : TendstoUniformlyOn (fun n x => f n x * g x) (fun x => v x * g x)
      atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / C) (div_pos hε hC)] with n hn
    intro x hx
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    have hfg : |v x - f n x| < ε / C := by simpa only [Real.dist_eq] using hn x hx
    have hgc : |g x| ≤ C := by
      have h := hD x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
    calc
      |v x - f n x| * |g x| ≤ |v x - f n x| * C :=
        mul_le_mul_of_nonneg_left hgc (abs_nonneg _)
      _ < ε := (lt_div_iff₀ hC).mp hfg
  have hprod' : TendstoUniformlyOn (fun n x => f n x * g x) (fun x => v x * g x)
      atTop (uIcc a b) := by simpa only [uIcc_of_le hab] using hprod
  have hFG : ∀ n, ContinuousOn (fun x => f n x * g x) (uIcc a b) := by
    intro n x hx
    rw [uIcc_of_le hab] at hx ⊢
    exact (hf n x hx).mul (hg x hx)
  have hh := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (a := a) (b := b)
    (Eventually.of_forall hFG) hprod'
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hh

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/UniformConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Naturality.lean ======
section


noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curve
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace K] {I' : ModelWithCorners ℝ F K} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]

theorem areaError_comp_of_vanishingSecondFundamentalForm
    {g : ℝ → SmoothRiemannianMetric I M} {g' : ℝ → SmoothRiemannianMetric I' N}
    {e : M → N} (he : ContMDiff I I' ∞ e)
    (hg : ∀ t p v w, (g' t).inner (e p) (mfderiv I I' e p v) (mfderiv I I' e p w) =
      (g t).inner p v w)
    (hII : ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (g' t) e)
    {c : CurveMap M} {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    CurveMap.areaError (I := I') (fun z τ => e (c z τ)) g' J t = c.areaError g J t := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) :=
    contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hs' : ContMDiff 𝓘(ℝ, ℝ) I' ∞
      (fun y => CurveMap.lift (fun z τ => e (c z τ)) y t) := he.comp hs
  unfold areaError integral
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [areaError_integrand_eq_normalVelocityErrorDensity (fun z τ => e (c z τ)) g' J x t ((hs' x).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)),
    areaError_integrand_eq_normalVelocityErrorDensity c g J x t ((hs x).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out))]
  have hX : CurveMap.X (I := I') (fun z τ => e (c z τ)) x t =
      mfderiv I I' e (c.lift x t) (c.X (I := I) x t) :=
    mfderiv_comp_apply x (he.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) 1
  have hV := velocity_comp he
    ((c.time_slice_contMDiffWithinAt J hc x t ht).mdifferentiableWithinAt (by simp)) hJ
  have hA := Dx_X_comp_of_vanishingSecondFundamentalForm hII hs x
  rw [hX, hV, hA]
  exact normalVelocityErrorDensity_comp _ _ (mfderiv I I' e (c.lift x t)).toLinearMap
    (hg t (c.lift x t)) _ _ _

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Naturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Convergence.lean ======
section


noncomputable section
open Filter MeasureTheory Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tendstoUniformlyOn_areaError_of_integrand
    {A : Type*} {l : Filter A} {J : Set ℝ}
    (g : ℝ → SmoothRiemannianMetric I M) (c : A → CurveMap M) (cInf : CurveMap M)
    (hc : ∀ᶠ i in l, ∀ t ∈ J, IntervalIntegrable
      (fun x => Real.sqrt ((c i).normSq g ((c i).normalVelocityError g J) x t) *
        (c i).speed g x t) volume 0 1)
    (hInf : ∀ t ∈ J, IntervalIntegrable
      (fun x => Real.sqrt (cInf.normSq g (cInf.normalVelocityError g J) x t) *
        cInf.speed g x t) volume 0 1)
    (hconv : TendstoUniformlyOn
      (fun i (p : ℝ × ℝ) =>
        Real.sqrt ((c i).normSq g ((c i).normalVelocityError g J) p.1 p.2) *
          (c i).speed g p.1 p.2)
      (fun p : ℝ × ℝ =>
        Real.sqrt (cInf.normSq g (cInf.normalVelocityError g J) p.1 p.2) *
          cInf.speed g p.1 p.2) l (Icc (0 : ℝ) 1 ×ˢ J)) :
    TendstoUniformlyOn (fun i => (c i).areaError g J) (cInf.areaError g J) l J := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hconv
  exact hconv.intervalIntegral hc hInf

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curve
open DifferentialGeometry.Analysis

private theorem uniform_prod_same {α β γ ι : Type*} [UniformSpace β] [UniformSpace γ]
    {l : Filter ι} {K : Set α} {f : ι → α → β} {g : α → β}
    {f' : ι → α → γ} {g' : α → γ}
    (hf : TendstoUniformlyOn f g l K) (hg : TendstoUniformlyOn f' g' l K) :
    TendstoUniformlyOn (fun i q => (f i q, f' i q)) (fun q => (g q, g' q)) l K := by
  intro V hV
  exact (tendsto_id.prodMk tendsto_id).eventually ((hf.prodMk hg) V hV)

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : TopologicalSpace.Opens F}

private def opensSpacetimeJet (c : CurveMap U) (J : Set ℝ) (p : ℝ × ℝ) :
    ℝ × U × F × F × F :=
  (p.2, c.lift p.1 p.2,
    deriv (fun x => (c.lift x p.2 : F)) p.1,
    deriv (deriv (fun x => (c.lift x p.2 : F))) p.1,
    derivWithin (fun t => (c.lift p.1 t : F)) J p.2)

omit [FiniteDimensional ℝ F] in
private theorem opensSpacetimeJet_continuousOn
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {c : CurveMap U}
    (hc : c.SmoothOn (I := 𝓘(ℝ, F)) J) :
    ContinuousOn (opensSpacetimeJet c J) (univ ×ˢ J) := by
  have hcF : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (c.lift p.1 p.2 : F)) (univ ×ˢ J) :=
    (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn hc)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)
  have hj := continuousOn_spacetime_derivatives hJ hcF
  exact continuousOn_snd.prodMk (hc.continuousOn.prodMk
    (hj.snd.fst.prodMk (hj.snd.snd.fst.prodMk hj.snd.snd.snd)))

omit [FiniteDimensional ℝ F] in
private theorem opensSpacetimeJet_X_ne_zero {J : Set ℝ} {c : CurveMap U}
    (hi : c.ImmersedOn (I := 𝓘(ℝ, F)) J)
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ J) : (opensSpacetimeJet c J p).2.2.1 ≠ 0 := by
  rw [opensSpacetimeJet, ← X_opens_eq_deriv c p.1 p.2]
  exact hi p.1 p.2 hp.2

private theorem density_opensSpacetimeJet_eq {J : Set ℝ} {c : CurveMap U}
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (hJ : UniqueDiffOn ℝ J) (hc : c.SmoothOn (I := 𝓘(ℝ, F)) J)
    {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ J) :
    normalVelocityErrorDensity (covariantCurveJet g (opensSpacetimeJet c J p)) =
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2 := by
  symm
  exact areaError_integrand_opens_eq_normalVelocityErrorDensity c g J p.1 p.2
    (((contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc p.2 hp.2)) p.1).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out))
    ((c.time_slice_contMDiffWithinAt J hc p.1 p.2 hp.2).mdifferentiableWithinAt (by simp))
    (hJ p.2 hp.2)

theorem tendstoUniformlyOn_areaError_opens_of_iteratedFDerivWithin
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D g) {a b : ℝ} (hab : a < b)
    (hreg : Icc a b ⊆ D.regular) (c : ℕ → CurveMap U) (cInf : CurveMap U)
    (hc : ∀ i, (c i).SmoothOn (I := 𝓘(ℝ, F)) (Icc a b))
    (hi : ∀ i, (c i).ImmersedOn (I := 𝓘(ℝ, F)) (Icc a b))
    (hcInf : cInf.SmoothOn (I := 𝓘(ℝ, F)) (Icc a b))
    (hiInf : cInf.ImmersedOn (I := 𝓘(ℝ, F)) (Icc a b))
    (hjet : ∀ m ≤ 2, TendstoUniformlyOn
      (fun i p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => ((c i).lift q.1 q.2 : F)) (univ ×ˢ Icc a b) p)
      (fun p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => (cInf.lift q.1 q.2 : F)) (univ ×ˢ Icc a b) p)
      atTop (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :
    TendstoUniformlyOn (fun i => (c i).areaError g (Icc a b))
      (cInf.areaError g (Icc a b)) atTop (Icc a b) := by
  let J := Icc a b
  let K := Icc (0 : ℝ) 1 ×ˢ J
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ univ ×ˢ J := fun _ h => ⟨mem_univ _, h.2⟩
  have hcf : ∀ i, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => ((c i).lift p.1 p.2 : F))
      (univ ×ˢ J) := fun i =>
    (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn (hc i))).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)
  have hcif : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (cInf.lift p.1 p.2 : F))
      (univ ×ˢ J) :=
    (contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn hcInf)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)
  obtain ⟨hv, hx, ht, hxx⟩ := tendstoUniformlyOn_spacetime_derivatives_of_iteratedFDerivWithin
    hJ hsub (Eventually.of_forall hcf) hcif hjet
  have hvU : TendstoUniformlyOn (fun i (p : ℝ × ℝ) => (c i).lift p.1 p.2)
      (fun p => cInf.lift p.1 p.2) atTop K := by
    simpa only [Metric.tendstoUniformlyOn_iff, Subtype.dist_eq] using hv
  have htime : TendstoUniformlyOn (fun _ : ℕ => fun p : ℝ × ℝ => p.2)
      (fun p : ℝ × ℝ => p.2) atTop K := by
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  have hj : TendstoUniformlyOn (fun i => opensSpacetimeJet (c i) J)
      (opensSpacetimeJet cInf J) atTop K :=
    uniform_prod_same htime (uniform_prod_same hvU (uniform_prod_same hx (uniform_prod_same hxx ht)))
  have hdensity := normalVelocityErrorDensity_covariantCurveJet_tendstoUniformlyOn hG hK
    ((opensSpacetimeJet_continuousOn hJ hcInf).mono hsub)
    (fun p hp => hreg hp.2)
    (fun p hp => opensSpacetimeJet_X_ne_zero hiInf (hsub hp)) hj
  have hactual := (hdensity.congr (Eventually.of_forall fun i p hp =>
    density_opensSpacetimeJet_eq g hJ (hc i) (hsub hp))).congr_right
      (fun p hp => density_opensSpacetimeJet_eq g hJ hcInf (hsub hp))
  have hint : ∀ d : CurveMap U, d.SmoothOn (I := 𝓘(ℝ, F)) J →
      d.ImmersedOn (I := 𝓘(ℝ, F)) J → ∀ t ∈ J,
      IntervalIntegrable (fun x => Real.sqrt (d.normSq g (d.normalVelocityError g J) x t) *
        d.speed g x t) volume 0 1 := by
    intro d hd hid t htJ
    have hjd := opensSpacetimeJet_continuousOn hJ hd
    have hden : ContinuousOn (fun p => normalVelocityErrorDensity
        (covariantCurveJet g (opensSpacetimeJet d J p))) (univ ×ˢ J) := by
      intro p hp
      exact (normalVelocityErrorDensity_covariantCurveJet_continuousAt hG
        (hreg hp.2) (opensSpacetimeJet_X_ne_zero hid hp)).comp_continuousWithinAt
          (hjd p hp)
    have ha : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt
        (d.normSq g (d.normalVelocityError g J) p.1 p.2) * d.speed g p.1 p.2)
        (univ ×ˢ J) := hden.congr fun p hp => (density_opensSpacetimeJet_eq g hJ hd hp).symm
    exact (ha.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ _, htJ⟩)).intervalIntegrable
  exact tendstoUniformlyOn_areaError_of_integrand g c cInf
    (Eventually.of_forall fun i => hint (c i) (hc i) (hi i)) (hint cInf hcInf hiInf) hactual

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem tendstoUniformlyOn_areaError_of_embedding_iteratedFDerivWithin
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g) {a b : ℝ} (hab : a < b)
    (hreg : Icc a b ⊆ D.regular) {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (hemb : Topology.IsEmbedding e)
    (heImm : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, F) e p))
    (c : ℕ → CurveMap M) (cInf : CurveMap M)
    (hc : ∀ i, (c i).SmoothOn (I := I) (Icc a b))
    (hi : ∀ i, (c i).ImmersedOn (I := I) (Icc a b))
    (hcInf : cInf.SmoothOn (I := I) (Icc a b))
    (hiInf : cInf.ImmersedOn (I := I) (Icc a b))
    (hjet : ∀ m ≤ 2, TendstoUniformlyOn
      (fun i p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => e ((c i).lift q.1 q.2)) (univ ×ˢ Icc a b) p)
      (fun p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => e (cInf.lift q.1 q.2)) (univ ×ˢ Icc a b) p)
      atTop (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :
    TendstoUniformlyOn (fun i => (c i).areaError g (Icc a b))
      (cInf.areaError g (Icc a b)) atTop (Icc a b) := by
  let _ : Nonempty M := ⟨cInf 0 0⟩
  obtain ⟨U, hEU, G, hGs, hinner, hII⟩ :=
    exists_metricFamilySmoothOn_totally_geodesic_extension g hG he hemb heImm
  let j : M → U := fun p => ⟨e p, hEU (mem_range_self p)⟩
  have hj : ContMDiff I 𝓘(ℝ, F) ∞ j := (ContMDiff.subtypeVal_comp_iff U j).mp he
  have hmetric : ∀ t p v w, (G t).inner (j p)
      (mfderiv I 𝓘(ℝ, F) j p v) (mfderiv I 𝓘(ℝ, F) j p w) = (g t).inner p v w := by
    intro t p v w
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp j p]
    exact hinner t p v w
  have hsm : ∀ d : CurveMap M, d.SmoothOn (I := I) (Icc a b) →
      CurveMap.SmoothOn (I := 𝓘(ℝ, F)) (fun z t => j (d z t)) (Icc a b) :=
    fun d hd => hj.comp_contMDiffOn hd
  have himm : ∀ d : CurveMap M, d.SmoothOn (I := I) (Icc a b) →
      d.ImmersedOn (I := I) (Icc a b) →
      CurveMap.ImmersedOn (I := 𝓘(ℝ, F)) (fun z t => j (d z t)) (Icc a b) := by
    intro d hd hid x t ht hzero
    have hs := (contMDiffOn_univ.mp (d.space_slice_contMDiffOn (Icc a b) hd t ht)).mdifferentiableAt
      (x := x) (by simp)
    have hX : CurveMap.X (I := 𝓘(ℝ, F)) (fun z t => j (d z t)) x t =
        mfderiv I 𝓘(ℝ, F) j (d.lift x t) (d.X (I := I) x t) :=
      mfderiv_comp_apply x (hj.mdifferentiableAt (by simp)) hs 1
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) j (d.lift x t)) := by
      rw [← DifferentialGeometry.mfderiv_subtypeVal_comp j (d.lift x t)]
      exact heImm (d.lift x t)
    have hXF : (CurveMap.X (I := 𝓘(ℝ, F)) (fun z t => j (d z t)) x t : F) =
        (mfderiv I 𝓘(ℝ, F) j (d.lift x t) (d.X x t) : F) := hX
    have hzF : (CurveMap.X (I := 𝓘(ℝ, F)) (fun z t => j (d z t)) x t : F) = 0 := hzero
    have hlinzero : (mfderiv I 𝓘(ℝ, F) j (d.lift x t) 0 : F) = 0 := map_zero _
    exact hid x t ht (hinj (hXF.symm.trans (hzF.trans hlinzero.symm)))
  have hconv := tendstoUniformlyOn_areaError_opens_of_iteratedFDerivWithin hGs hab hreg
    (fun i z t => j (c i z t)) (fun z t => j (cInf z t))
    (fun i => hsm (c i) (hc i)) (fun i => himm (c i) (hc i) (hi i))
    (hsm cInf hcInf) (himm cInf hcInf hiInf) hjet
  have heq : ∀ d : CurveMap M, d.SmoothOn (I := I) (Icc a b) → ∀ t ∈ Icc a b,
      CurveMap.areaError (I := 𝓘(ℝ, F)) (fun z τ => j (d z τ)) G (Icc a b) t =
        d.areaError g (Icc a b) t := by
    intro d hd t ht
    exact areaError_comp_of_vanishingSecondFundamentalForm hj hmetric hII hd ht
      ((uniqueDiffOn_Icc hab) t ht)
  exact (hconv.congr (Eventually.of_forall fun i t ht => heq (c i) (hc i) t ht)).congr_right
    (fun t ht => heq cInf hcInf t ht)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Convergence.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/ContractibleNearby.lean ======
section


noncomputable section

open Set Function Bundle Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff ENNReal NNReal


namespace DifferentialGeometry.Topology.FreeLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M]


variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pos_forall_nullhomotopic_of_riemannianEDistOf_lt
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧
      ∀ {γ₀ γ₁ : freeLoop M}, γ₀.Nullhomotopic →
      (∀ z, riemannianEDistOf g (γ₁ z) (γ₀ z) < ρ) → γ₁.Nullhomotopic := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have hg : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  obtain ⟨ρ, W, hρ, hW, hregion, hG⟩ := exists_uniform_smooth_shortGeodesic (I := I) g hg
  refine ⟨(ρ : ℝ≥0∞), by exact_mod_cast hρ, ?_⟩
  intro γ₀ γ₁ h₀ hclose
  have hmem : ∀ q : unitInterval × loopCircle,
      ((q.1 : ℝ), (γ₁ q.2, γ₀ q.2)) ∈ W := fun q =>
    hregion (q.1 : ℝ) q.1.property (γ₁ q.2) (γ₀ q.2) (hclose q.2).le
  have hΦ : Continuous fun q : unitInterval × loopCircle =>
      ((q.1 : ℝ), (γ₁ q.2, γ₀ q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((γ₁.continuous.comp continuous_snd).prodMk (γ₀.continuous.comp continuous_snd))
  have hcont : Continuous fun q : unitInterval × loopCircle =>
      shortGeodesic g hg (γ₁ q.2) (γ₀ q.2) (q.1 : ℝ) :=
    hG.continuousOn.comp_continuous hΦ hmem
  have hhom : ContinuousMap.Homotopic γ₁ γ₀ :=
    ⟨{ toContinuousMap :=
          ⟨fun q : unitInterval × loopCircle =>
            shortGeodesic g hg (γ₁ q.2) (γ₀ q.2) (q.1 : ℝ), hcont⟩
       map_zero_left := fun z => shortGeodesic_zero g hg (γ₁ z) (γ₀ z)
       map_one_left := fun z =>
          shortGeodesic_one g hg (lt_top_iff_ne_top.mp ((hclose z).trans_le le_top)) }⟩
  obtain ⟨q, hq⟩ := h₀
  exact ⟨q, hhom.trans hq⟩

theorem exists_pos_forall_nullhomotopic_of_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : _root_.Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ {γ₀ γ₁ : freeLoop M}, γ₀.Nullhomotopic →
      (∀ z, ‖e (γ₁ z) - e (γ₀ z)‖ < δ) → γ₁.Nullhomotopic := by
  obtain ⟨ρ, hρ, hclose⟩ := exists_pos_forall_nullhomotopic_of_riemannianEDistOf_lt g
  obtain ⟨δ, hδ, hδ'⟩ :=
    DifferentialGeometry.SmoothRiemannianMetric.exists_pos_forall_riemannianEDistOf_lt_of_norm_sub_lt
      g e he hρ
  exact ⟨δ, hδ, fun h₀ h => hclose h₀ fun z => hδ' _ _ (h z)⟩

theorem exists_pos_forall_loopFamily_nullhomotopic_of_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : _root_.Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ {K : Type*} (γ Γ : K → freeLoop M) (J : Set K),
      (∀ t ∈ J, (γ t).Nullhomotopic) →
      (∀ t ∈ J, ∀ z, ‖e (Γ t z) - e (γ t z)‖ < δ) →
      ∀ t ∈ J, (Γ t).Nullhomotopic := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_nullhomotopic_of_norm_sub_lt g e he
  exact ⟨δ, hδ, fun {K} γ Γ J hγ hclose t ht => h (hγ t ht) fun z => hclose t ht z⟩

end DifferentialGeometry.Topology.FreeLoop

end

noncomputable section

open Set Function Bundle Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Topology.FreeLoop

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem loopFamily_norm_sub_lt_of_iteratedFDerivWithin_zero
    {M : Type*} [TopologicalSpace M] (e : M → F)
    (γ Γ : ℝ → freeLoop M) (J : Set ℝ) (δ : ℝ)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ 0
          (fun q : ℝ × ℝ => e (Γ q.2 (q.1 : loopCircle))) (univ ×ˢ J) p -
        iteratedFDerivWithin ℝ 0
          (fun q : ℝ × ℝ => e (γ q.2 (q.1 : loopCircle))) (univ ×ˢ J) p‖ < δ) :
    ∀ t ∈ J, ∀ z, ‖e (Γ t z) - e (γ t z)‖ < δ := by
  intro t ht z
  obtain ⟨x, hx, hxeq⟩ := AddCircle.eq_coe_Ico z
  have hbound := h (x, t) ⟨⟨hx.1, hx.2.le⟩, ht⟩
  rw [← dist_eq_norm, dist_iteratedFDerivWithin_zero] at hbound
  simpa only [hxeq, dist_eq_norm] using hbound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

theorem exists_pos_forall_loopFamily_nullhomotopic_of_iteratedFDerivWithin_zero
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : _root_.Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ (γ Γ : ℝ → freeLoop M) (J : Set ℝ),
      (∀ t ∈ J, (γ t).Nullhomotopic) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
        ‖iteratedFDerivWithin ℝ 0
            (fun q : ℝ × ℝ => e (Γ q.2 (q.1 : loopCircle))) (univ ×ˢ J) p -
          iteratedFDerivWithin ℝ 0
            (fun q : ℝ × ℝ => e (γ q.2 (q.1 : loopCircle))) (univ ×ˢ J) p‖ < δ) →
      ∀ t ∈ J, (Γ t).Nullhomotopic := by
  obtain ⟨δ, hδ, hclose⟩ := exists_pos_forall_loopFamily_nullhomotopic_of_norm_sub_lt g e he
  exact ⟨δ, hδ, fun γ Γ J hγ h =>
    hclose γ Γ J hγ (loopFamily_norm_sub_lt_of_iteratedFDerivWithin_zero e γ Γ J δ h)⟩


end DifferentialGeometry.Topology.FreeLoop
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/ContractibleNearby.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ContractibleLoopPerturbation.lean ======
section


noncomputable section

open Set Function Bundle Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pos_forall_riemannianEDistOf_lt_of_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : Topology.IsEmbedding e)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ x y : M, ‖e x - e y‖ < δ → riemannianEDistOf g x y < ρ := by
  exact DifferentialGeometry.SmoothRiemannianMetric.exists_pos_forall_riemannianEDistOf_lt_of_norm_sub_lt
    g e he hρ

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pos_forall_isContractibleLoop_of_riemannianEDistOf_lt
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧
      ∀ {γ₀ γ₁ : ContinuousFreeLoop M}, IsContractibleLoop γ₀ →
      (∀ z, riemannianEDistOf g (γ₁ z) (γ₀ z) < ρ) → IsContractibleLoop γ₁ := by
  exact DifferentialGeometry.Topology.FreeLoop.exists_pos_forall_nullhomotopic_of_riemannianEDistOf_lt g

theorem exists_pos_forall_isContractibleLoop_of_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ {γ₀ γ₁ : ContinuousFreeLoop M}, IsContractibleLoop γ₀ →
      (∀ z, ‖e (γ₁ z) - e (γ₀ z)‖ < δ) → IsContractibleLoop γ₁ := by
  exact DifferentialGeometry.Topology.FreeLoop.exists_pos_forall_nullhomotopic_of_norm_sub_lt g e he

theorem exists_pos_forall_loopFamily_isContractibleLoop_of_norm_sub_lt
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ (γ Γ : ℝ → ContinuousFreeLoop M) (J : Set ℝ),
      (∀ t ∈ J, IsContractibleLoop (γ t)) →
      (∀ t ∈ J, ∀ z, ‖e (Γ t z) - e (γ t z)‖ < δ) →
      ∀ t ∈ J, IsContractibleLoop (Γ t) := by
  obtain ⟨δ, hδ, h⟩ :=
    DifferentialGeometry.Topology.FreeLoop.exists_pos_forall_loopFamily_nullhomotopic_of_norm_sub_lt g e he
  exact ⟨δ, hδ, h⟩

omit [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem exists_ne_isContractibleLoop_of_norm_sub_lt (e : M → F) {δ : ℝ} {x y : M}
    (hne : x ≠ y) (h : ‖e y - e x‖ < δ) :
    ∃ γ₁ : ContinuousFreeLoop M, γ₁ ≠ constantLoops x ∧
      (∀ z, ‖e (γ₁ z) - e (constantLoops x z)‖ < δ) ∧ IsContractibleLoop γ₁ := by
  refine ⟨constantLoops y, ?_, ?_, isContractibleLoop_constant y⟩
  · intro hxy
    exact hne (congrArg
      (fun γ : ContinuousFreeLoop M => γ (0 : Surgery.Topology.Circle)) hxy).symm
  · intro z
    change ‖e y - e x‖ < δ
    exact h

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem loopFamily_norm_sub_lt_of_iteratedFDerivWithin_zero
    {M : Type*} [TopologicalSpace M] (e : M → F)
    (γ Γ : ℝ → ContinuousFreeLoop M) (J : Set ℝ) (δ : ℝ)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ 0
          (fun q : ℝ × ℝ => e (Γ q.2 (q.1 : Surgery.Topology.Circle))) (univ ×ˢ J) p -
        iteratedFDerivWithin ℝ 0
          (fun q : ℝ × ℝ => e (γ q.2 (q.1 : Surgery.Topology.Circle))) (univ ×ˢ J) p‖ < δ) :
    ∀ t ∈ J, ∀ z, ‖e (Γ t z) - e (γ t z)‖ < δ := by
  exact DifferentialGeometry.Topology.FreeLoop.loopFamily_norm_sub_lt_of_iteratedFDerivWithin_zero
    e γ Γ J δ h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

theorem exists_pos_forall_loopFamily_isContractibleLoop_of_iteratedFDerivWithin_zero
    (g : SmoothRiemannianMetric I M) (e : M → F) (he : Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ (γ Γ : ℝ → ContinuousFreeLoop M) (J : Set ℝ),
      (∀ t ∈ J, IsContractibleLoop (γ t)) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
        ‖iteratedFDerivWithin ℝ 0
            (fun q : ℝ × ℝ => e (Γ q.2 (q.1 : Surgery.Topology.Circle))) (univ ×ˢ J) p -
          iteratedFDerivWithin ℝ 0
            (fun q : ℝ × ℝ => e (γ q.2 (q.1 : Surgery.Topology.Circle))) (univ ×ˢ J) p‖ < δ) →
      ∀ t ∈ J, IsContractibleLoop (Γ t) := by
  exact DifferentialGeometry.Topology.FreeLoop.exists_pos_forall_loopFamily_nullhomotopic_of_iteratedFDerivWithin_zero
    g e he


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ContractibleLoopPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyExtension.lean ======
section


noncomputable section

open Set Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_uncurry_of_smoothOn_univ
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) univ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2) := by
  rw [← contMDiffOn_univ]
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle)) (univ ×ˢ univ) := hγ
  have hswap : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (univ ×ˢ univ) :=
    hlift.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have hsource : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2) (univ ×ˢ univ) := by
    apply AddCircle.contMDiffOn_of_comp_coe
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hswap
    exact hswap
  simpa only [univ_prod_univ] using hsource

theorem smoothOn_curveOfLoopFamily_of_contMDiff
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2)) (J : Set ℝ) :
    (curveOfLoopFamily γ).SmoothOn (I := I) J := by
  have hcoe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ => (p.2, (p.1 : Surgery.Topology.Circle))) :=
    contDiff_snd.contMDiff.prodMk (AddCircle.contMDiff_coe.comp contDiff_fst.contMDiff)
  exact (hγ.comp hcoe).contMDiffOn

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_smooth_loopFamily_extension
    {a b : ℝ} {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : Width.SmoothTubularRetraction e)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    ∃ γext : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily γext).SmoothOn (I := I) univ ∧
      ∀ t ∈ Icc a b, γext t = γ t := by
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle)) (univ ×ˢ Icc a b) := hγ
  have hswap : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.1 (p.2 : Surgery.Topology.Circle)) (Icc a b ×ˢ univ) :=
    hlift.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun _ hp => ⟨hp.2, hp.1⟩)
  have hsource : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2) (Icc a b ×ˢ univ) := by
    apply AddCircle.contMDiffOn_of_comp_coe
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hswap
    exact hswap
  obtain ⟨G, hG, hGeq⟩ := _root_.Manifold.exists_contMDiff_extension_Icc_of_retraction
    e.smooth R.retract R.neighborhood R.isOpen_neighborhood R.range_subset R.smoothOn
    R.leftInverse hsource
  let γext : ℝ → ContinuousFreeLoop M := fun t =>
    ⟨fun z => G (t, z), hG.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨γext, ?_, ?_⟩
  · have hcoe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (p.2, (p.1 : Surgery.Topology.Circle))) :=
      contDiff_snd.contMDiff.prodMk (AddCircle.contMDiff_coe.comp contDiff_fst.contMDiff)
    exact (hG.comp hcoe).contMDiffOn
  · intro t ht
    apply ContinuousMap.ext
    intro z
    exact hGeq ⟨ht, mem_univ z⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_smooth_immersed_loopFamily_extension
    {a b : ℝ} (hab : a ≤ b) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : Width.SmoothTubularRetraction e)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ γext : ℝ → ContinuousFreeLoop M, ∃ lo hi : ℝ,
      lo < a ∧ b < hi ∧
      (curveOfLoopFamily γext).SmoothOn (I := I) univ ∧
      (curveOfLoopFamily γext).ImmersedOn (I := I) (Icc lo hi) ∧
      ∀ t ∈ Icc a b, γext t = γ t := by
  obtain ⟨γext, hext, heq⟩ := exists_smooth_loopFamily_extension e R γ hγ
  have hiext : (curveOfLoopFamily γext).ImmersedOn (I := I) (Icc a b) := by
    intro x t ht
    change mfderiv 𝓘(ℝ, ℝ) I
      (fun y : ℝ => γext t (y : Surgery.Topology.Circle)) x 1 ≠ 0
    rw [heq t ht]
    exact hi x t ht
  obtain ⟨lo, hi, hlo, hhi, himm⟩ :=
    CurveMap.exists_immersedOn_Icc_superset hab (curveOfLoopFamily γext) hext hiext
  exact ⟨γext, lo, hi, hlo, hhi, hext, himm, heq⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

noncomputable section

open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology (ContinuousFreeLoop)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem deriv_embeddedLoopFamily_eq {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) (r : ℝ) :
    deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) r =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e.map (γ t (r : Surgery.Topology.Circle))
        ((curveOfLoopFamily γ).X (I := I) r t) := by
  exact DifferentialGeometry.Topology.deriv_loop_family_comp e.map e.smooth
    (fun p => γ p.1 p.2) hγ ht r

theorem norm_deriv_embeddedLoopFamily_sub_le_iteratedFDerivWithin_one {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ Γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hΓ : (curveOfLoopFamily Γ).SmoothOn (I := I) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (r : ℝ) :
    ‖deriv (fun s : ℝ => e.map (Γ t (s : Surgery.Topology.Circle))) r -
      deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) r‖ ≤
      ‖iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e.map (Γ q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (r, t) -
        iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (r, t)‖ := by
  exact DifferentialGeometry.Topology.norm_deriv_loop_family_sub_le_iteratedFDerivWithin_one
    e.map e.smooth (fun p => γ p.1 p.2) (fun p => Γ p.1 p.2) hab hγ hΓ ht r

theorem exists_loopFamily_immersion_separation_radius {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ Γ : ℝ → ContinuousFreeLoop M,
        (curveOfLoopFamily Γ).SmoothOn (I := I) (Icc a b) →
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e.map (Γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ Icc a b) q -
            iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) q‖ < ε) →
        (curveOfLoopFamily Γ).ImmersedOn (I := I) (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ z w : Surgery.Topology.Circle,
          z ≠ w → Γ t z = Γ t w → δ ≤ dist z w := by
  obtain ⟨ε, hε, δ, hδ, hstable⟩ :=
    DifferentialGeometry.Topology.exists_loop_family_immersion_separation_radius
      e.map e.smooth e.injective_mfderiv (fun p => γ p.1 p.2) hab hγ hi
  exact ⟨ε, hε, δ, hδ, fun Γ hΓ hclose => hstable (fun p => Γ p.1 p.2) hΓ hclose⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/LoopFamilyExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GenericCurves.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
private theorem isEmbedding_of_continuous_injective_of_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : Topology.IsEmbedding f :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf hinj
    fun _ hs => (hs.isCompact.image hf).isClosed).toIsEmbedding

def LoopFamilyEmbeddedOffFinset (γ : ℝ → ContinuousFreeLoop M) (J : Set ℝ) : Prop :=
  ∃ exceptional : Finset ℝ, ∀ t ∈ J, t ∉ exceptional → Topology.IsEmbedding (γ t)

namespace LoopFamilyEmbeddedOffFinset

variable {γ : ℝ → ContinuousFreeLoop M} {J J' : Set ℝ}

theorem mono (h : J' ⊆ J) (hγ : LoopFamilyEmbeddedOffFinset γ J) :
    LoopFamilyEmbeddedOffFinset γ J' :=
  let ⟨exceptional, hexc⟩ := hγ
  ⟨exceptional, fun t ht hne => hexc t (h ht) hne⟩

theorem of_slicewiseEmbedding (h : ∀ t ∈ J, Topology.IsEmbedding (γ t)) :
    LoopFamilyEmbeddedOffFinset γ J :=
  ⟨∅, fun t ht _ => h t ht⟩

end LoopFamilyEmbeddedOffFinset

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem loopFamilyEmbeddedOffFinset_iff_injective [T2Space M]
    (γ : ℝ → ContinuousFreeLoop M) (J : Set ℝ) :
    LoopFamilyEmbeddedOffFinset γ J ↔ ∃ exceptional : Finset ℝ,
      ∀ t ∈ J, t ∉ exceptional → Function.Injective (γ t) := by
  constructor
  · rintro ⟨exceptional, hexc⟩
    exact ⟨exceptional, fun t ht hne => (hexc t ht hne).injective⟩
  · rintro ⟨exceptional, hinj⟩
    exact ⟨exceptional, fun t ht hne =>
      isEmbedding_of_continuous_injective_of_compact (γ t).continuous (hinj t ht hne)⟩

theorem loopFamily_spacetimeMap_injOn_of_embeddedOffFinset (γ : ℝ → ContinuousFreeLoop M)
    {J : Set ℝ} (hemb : LoopFamilyEmbeddedOffFinset γ J) :
    ∃ exceptional : Finset ℝ,
      Set.InjOn (fun p : ℝ × Surgery.Topology.Circle => (p.1, γ p.1 p.2))
        ((J \ ↑exceptional) ×ˢ univ) :=
  let ⟨exceptional, hexc⟩ := hemb
  ⟨exceptional, loopFamily_spacetimeMap_injective γ (J := J \ ↑exceptional)
    (fun t ht => hexc t ht.1 ht.2)⟩

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]
variable [SigmaCompactSpace M]
variable {D : RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty

omit hBoundary hCompact hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_generic_curves_of_slicewiseEmbedding
    (B : RicciBackground (I := I) (M := M) D a b) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(curveOfLoopFamily (approximants j)).areaError B.family.metric (Icc a b) t -
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |loopFamilyLeastArea B.family.metric (approximants j) t -
            loopFamilyLeastArea B.family.metric γ t| < ε) := by
  refine ⟨fun _ => γ, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hγ, hi, ⟨∅, fun t ht _ => hemb t ht⟩⟩
  · intro ε hε
    refine ⟨0, ?_⟩
    intro j _ m _ p _
    rw [sub_self, norm_zero]
    exact hε
  · intro ε hε
    refine ⟨0, ?_⟩
    intro j _ t _
    rw [sub_self, abs_zero]
    exact hε
  · intro hctr
    refine ⟨fun j t ht => hctr t ht, ?_⟩
    intro ε hε
    refine ⟨0, ?_⟩
    intro j _ t _
    rw [sub_self, abs_zero]
    exact hε

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_generic_loopFamily_approximation_of_smoothOn_univ
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) univ)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily Γ).SmoothOn (I := I) univ ∧
      (curveOfLoopFamily Γ).ImmersedOn (I := I) (Icc a b) ∧
      (∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b, t ∉ exceptional → Topology.IsEmbedding (Γ t)) ∧
      ∀ m : ℕ, m ≤ n → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (Γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p‖ < ε := by
  obtain ⟨β, hβ, hβi, hβemb, hβjets⟩ :=
    DifferentialGeometry.Topology.exists_generic_loop_family_approximation_of_contMDiff
      hdim e.map e.smooth e.isClosedEmbedding.isEmbedding e.injective_mfderiv
      (fun p => γ p.1 p.2) hab (contMDiff_uncurry_of_smoothOn_univ γ hγ) hi n hε
  let Γ : ℝ → ContinuousFreeLoop M := fun t =>
    ⟨fun z => β (t, z), hβ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨Γ, smoothOn_curveOfLoopFamily_of_contMDiff Γ hβ univ, hβi, hβemb, hβjets⟩

theorem exists_generic_loopFamily_approximation
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : Width.SmoothTubularRetraction e)
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily Γ).SmoothOn (I := I) univ ∧
      (curveOfLoopFamily Γ).ImmersedOn (I := I) (Icc a b) ∧
      (∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b, t ∉ exceptional → Topology.IsEmbedding (Γ t)) ∧
      ∀ m : ℕ, m ≤ n → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (Γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p‖ < ε := by
  obtain ⟨γext, lo, hi', hlo, hhi, hext, hiext, heq⟩ :=
    exists_smooth_immersed_loopFamily_extension hab.le e R γ hγ hi
  have hiexact : (curveOfLoopFamily γext).ImmersedOn (I := I) (Icc a b) :=
    fun x t ht => hiext x t ⟨hlo.le.trans ht.1, ht.2.trans hhi.le⟩
  obtain ⟨Γ, hΓ, hΓi, hΓemb, hΓjets⟩ :=
    exists_generic_loopFamily_approximation_of_smoothOn_univ hdim e γext hab hext hiexact n hε
  refine ⟨Γ, hΓ, hΓi, hΓemb, ?_⟩
  have hagree : EqOn
      (fun q : ℝ × ℝ => e.map (γext q.2 (q.1 : Surgery.Topology.Circle)))
      (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle))) (univ ×ˢ Icc a b) := by
    intro q hq
    change e.map (γext q.2 (q.1 : Surgery.Topology.Circle)) =
      e.map (γ q.2 (q.1 : Surgery.Topology.Circle))
    rw [heq q.2 hq.2]
  intro m hm p hp
  have h := hΓjets m hm p hp
  rw [iteratedFDerivWithin_congr hagree ⟨mem_univ _, hp.2⟩ m] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_generic_loopFamily_approximation_sequence
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(curveOfLoopFamily (approximants j)).areaError g (Icc a b) t -
          (curveOfLoopFamily γ).areaError g (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |loopFamilyLeastArea g (approximants j) t - loopFamilyLeastArea g γ t| < ε) := by
  let _ : Nonempty M := ⟨γ a 0⟩
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨r, U, hU, heU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction
      e.smooth e.isClosedEmbedding.isEmbedding e.injective_mfderiv
  let R : Width.SmoothTubularRetraction e := ⟨U, hU, heU, r, hr, hleft⟩
  obtain ⟨δ, hδ, hctr⟩ :=
    exists_pos_forall_loopFamily_isContractibleLoop_of_iteratedFDerivWithin_zero
      (g a) e.map e.isClosedEmbedding.isEmbedding
  have hsize (j : ℕ) : 0 < min δ (1 / ((j : ℝ) + 1)) :=
    lt_min hδ (by positivity)
  choose app hsmooth himm hemb hbound using fun j : ℕ =>
    exists_generic_loopFamily_approximation hdim e R γ hab hγ hi 2 (hsize j)
  have hs (j : ℕ) : (curveOfLoopFamily (app j)).SmoothOn (I := I) (Icc a b) :=
    (hsmooth j).mono (prod_mono subset_rfl (subset_univ _))
  have hconv : ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (app j q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
            (univ ×ˢ Icc a b) p‖ < ε := by
    intro ε hε
    have hsmall : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hsmall
    exact ⟨j₀, fun j hj m hm p hp =>
      (hbound j m hm p hp).trans ((min_le_right _ _).trans_lt (hj₀ j hj))⟩
  have hjet : ∀ m ≤ 2, TendstoUniformlyOn
      (fun j p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => e.map ((curveOfLoopFamily (app j)).lift q.1 q.2))
        (univ ×ˢ Icc a b) p)
      (fun p => iteratedFDerivWithin ℝ m
        (fun q : ℝ × ℝ => e.map ((curveOfLoopFamily γ).lift q.1 q.2))
        (univ ×ˢ Icc a b) p) atTop (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    intro m hm
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop j₀] with j hj p hp
    rw [dist_eq_norm, norm_sub_rev]
    exact hj₀ j hj m hm p hp
  have harea := CurveMap.tendstoUniformlyOn_areaError_of_embedding_iteratedFDerivWithin
    hg hab hreg e.smooth e.isClosedEmbedding.isEmbedding e.injective_mfderiv
    (fun j => curveOfLoopFamily (app j)) (curveOfLoopFamily γ) hs himm hγ hi hjet
  refine ⟨app, fun j => ⟨hs j, himm j, hemb j⟩, hconv, ?_, ?_⟩
  · intro ε hε
    have h := Metric.tendstoUniformlyOn_iff.mp harea ε hε
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
    refine ⟨j₀, fun j hj t ht => ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hj₀ j hj t ht
  · intro hγctr
    have happctr : ∀ j t, t ∈ Icc a b → IsContractibleLoop (app j t) := fun j =>
      hctr γ (app j) (Icc a b) hγctr (fun p hp =>
        (hbound j 0 (by norm_num) p hp).trans_le (min_le_left _ _))
    refine ⟨happctr, ?_⟩
    exact uniform_loopFamilyLeastArea_of_uniform_c1 D g hg hab (hreg.trans D.regular_subset)
      e γ app hγ hs hγctr happctr (fun ε hε => by
        obtain ⟨j₀, hj₀⟩ := hconv ε hε
        exact ⟨j₀, fun j hj m hm p hp => hj₀ j hj m (hm.trans (by norm_num)) p hp⟩)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/GenericCurves.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]

variable [SigmaCompactSpace M]
variable {D : RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty


omit hNonempty [SigmaCompactSpace M] in
theorem rfs_csf_generic_curves (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(curveOfLoopFamily (approximants j)).areaError B.family.metric (Icc a b) t -
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |loopFamilyLeastArea B.family.metric (approximants j) t -
            loopFamilyLeastArea B.family.metric γ t| < ε) := by
  exact exists_generic_loopFamily_approximation_sequence hdim e B.family.metric
    B.smooth B.lt B.regular γ hγ hi



end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution.lean ======
