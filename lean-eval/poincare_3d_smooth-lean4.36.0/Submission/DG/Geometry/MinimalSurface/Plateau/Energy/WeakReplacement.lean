-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/MovingBall.lean, DifferentialGeometry/Analysis/Integration/Lp/StrongConvergence.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ZeroExtension.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakLocalComparison.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakReplacement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Submission.DG.Analysis.Integration.Lp.QuadraticConvergence
import Submission.DG.Topology.Order.LiminfSum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Submission.DG.Analysis.Integration.LpNorm
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Submission.DG.External.DeGiorgi.SobolevSpace.WeakDerivatives
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Locality
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Mathlib.Topology.Sequences
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.LocalComparison
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.EmbeddedSequence
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.Complex
import Submission.DG.Analysis.Sobolev.Euclidean.TargetApproximation.Energy
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundedDerivative
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Integrability

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/MovingBall.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

private theorem eventually_mem_closedBall_iff_of_tendsto_radius
    {P I : Type*} [PseudoMetricSpace P] {l : Filter I} {c x : P}
    {r : ℝ} {rn : I → ℝ} (hr : Tendsto rn l (𝓝 r))
    (hx : x ∉ Metric.sphere c r) :
    ∀ᶠ n in l, (x ∈ Metric.closedBall c (rn n) ↔ x ∈ Metric.closedBall c r) := by
  have hne : dist x c ≠ r := by simpa only [Metric.mem_sphere] using hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [(tendsto_order.1 hr).1 (dist x c) hlt] with n hn
    simp only [Metric.mem_closedBall]
    exact iff_of_true hn.le hlt.le
  · filter_upwards [(tendsto_order.1 hr).2 (dist x c) hgt] with n hn
    simp only [Metric.mem_closedBall]
    exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hgt)

theorem ae_tendsto_indicator_closedBall_of_tendsto_radius
    {P I E : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
    [TopologicalSpace E] [Zero E] {μ : Measure P} {l : Filter I}
    {c : P} {r : ℝ} {rn : I → ℝ}
    (f : I → P → E) (f₀ : P → E)
    (hr : Tendsto rn l (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) l (𝓝 (f₀ x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (Metric.closedBall c (rn n)).indicator (f n) x) l
      (𝓝 ((Metric.closedBall c r).indicator f₀ x)) := by
  have hzero : ∀ᵐ x ∂μ, x ∉ Metric.sphere c r := by
    rw [ae_iff]
    convert hsphere using 1
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  filter_upwards [hzero, hf] with x hx hfx
  have hmem := eventually_mem_closedBall_iff_of_tendsto_radius hr hx
  by_cases hx₀ : x ∈ Metric.closedBall c r
  · rw [Set.indicator_of_mem hx₀]
    apply Filter.Tendsto.congr' _ hfx
    filter_upwards [hmem] with n hn
    exact (Set.indicator_of_mem (hn.mpr hx₀) (f n)).symm
  · rw [Set.indicator_of_notMem hx₀]
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (0 : E)))
    filter_upwards [hmem] with n hn
    exact (Set.indicator_of_notMem (fun h => hx₀ (hn.mp h)) (f n)).symm

theorem ae_tendsto_indicator_closedBall_restrict_volume_complex
    {I E : Type*} [TopologicalSpace E] [Zero E] {l : Filter I}
    (Ω : Set ℂ) {c : ℂ} {r : ℝ} {rn : I → ℝ}
    (f : I → ℂ → E) (f₀ : ℂ → E)
    (hr : Tendsto rn l (𝓝 r))
    (hf : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => f n x) l (𝓝 (f₀ x))) :
    ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun n => (Metric.closedBall c (rn n)).indicator (f n) x) l
        (𝓝 ((Metric.closedBall c r).indicator f₀ x)) := by
  apply ae_tendsto_indicator_closedBall_of_tendsto_radius f f₀ hr _ hf
  exact le_antisymm
    ((Measure.restrict_apply_le (μ := volume) Ω (Metric.sphere c r)).trans_eq
      (Measure.addHaar_sphere volume c r)) bot_le

private theorem norm_indicator_le_max
    {P E : Type*} [MeasurableSpace P] {μ : Measure P} [NormedAddCommGroup E]
    (s : Set P) (f : P → E) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖s.indicator f x‖ ≤ max 0 C := by
  filter_upwards [hC] with x hx
  by_cases hxs : x ∈ s
  · simpa only [Set.indicator_of_mem hxs] using hx.trans (le_max_right 0 C)
  · simpa only [Set.indicator_of_notMem hxs, norm_zero] using le_max_left (0 : ℝ) C

variable {P X : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
  [OpensMeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [PseudoMetricSpace P] [OpensMeasurableSpace P] in
private theorem integral_indicator_bilinear
    (s : Set P) (hs : MeasurableSet s)
    (A : P → X →L[ℝ] X →L[ℝ] ℝ) (u : P → X) :
    (∫ x, s.indicator A x (u x) (u x) ∂μ) = ∫ x in s, A x (u x) (u x) ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]
    · simp only [Set.indicator_of_notMem hxs, zero_apply]

theorem integral_quadratic_closedBall_le_liminf_of_weak_of_tendsto_radius
    {c : P} {r : ℝ} {rn : ℕ → ℝ}
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (A₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, ∀ z, 0 ≤ A n x z z)
    (hr : Tendsto rn atTop (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (u : ℕ → Lp X 2 μ) (u₀ : Lp X 2 μ)
    (hu : ∀ F : Lp X 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => F (u n)) atTop (𝓝 (F u₀))) :
    (∫ x in Metric.closedBall c r, A₀ x (u₀ x) (u₀ x) ∂μ) ≤
      liminf (fun n => ∫ x in Metric.closedBall c (rn n), A n x (u n x) (u n x) ∂μ)
        atTop := by
  have hpos' (n : ℕ) : ∀ᵐ x ∂μ, ∀ z,
      0 ≤ (Metric.closedBall c (rn n)).indicator (A n) x z z := by
    filter_upwards [hpos n] with x hx
    intro z
    by_cases hxs : x ∈ Metric.closedBall c (rn n)
    · simpa only [Set.indicator_of_mem hxs] using hx z
    · simp only [Set.indicator_of_notMem hxs, zero_apply, le_refl]
  have h := integral_quadratic_le_liminf_of_weak_of_ae_tendsto (μ := μ) (X := X)
    (fun n => (Metric.closedBall c (rn n)).indicator (A n))
    ((Metric.closedBall c r).indicator A₀)
    (fun n => (hA n).indicator measurableSet_closedBall)
    (max 0 C) (fun n => norm_indicator_le_max (μ := μ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (Metric.closedBall c (rn n)) (A n) (hC n))
    (ae_tendsto_indicator_closedBall_of_tendsto_radius A A₀ hr hsphere hconv)
    hpos' u u₀ hu
  simpa only [integral_indicator_bilinear _ measurableSet_closedBall] using h

theorem tendsto_integral_quadratic_closedBall_of_tendsto_L2_of_tendsto_radius
    {c : P} {r : ℝ} {rn : ℕ → ℝ}
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (A₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ C)
    (hr : Tendsto rn atTop (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (u : ℕ → Lp X 2 μ) (u₀ : Lp X 2 μ) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto
      (fun n => ∫ x in Metric.closedBall c (rn n), A n x (u n x) (u n x) ∂μ) atTop
      (𝓝 (∫ x in Metric.closedBall c r, A₀ x (u₀ x) (u₀ x) ∂μ)) := by
  have h := tendsto_integral_quadratic_of_tendsto_L2_of_ae_tendsto (μ := μ) (X := X)
    (fun n => (Metric.closedBall c (rn n)).indicator (A n))
    ((Metric.closedBall c r).indicator A₀)
    (fun n => (hA n).indicator measurableSet_closedBall)
    (fun n => norm_indicator_le_max (μ := μ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (Metric.closedBall c (rn n)) (A n) (hC n))
    (ae_tendsto_indicator_closedBall_of_tendsto_radius A A₀ hr hsphere hconv) u u₀ hu
  simpa only [integral_indicator_bilinear _ measurableSet_closedBall] using h

theorem tendsto_integral_quadratic_closedBall_of_tendsto_eLpNorm_of_tendsto_radius
    {c : P} {r : ℝ} {rn : ℕ → ℝ}
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (A₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ C)
    (hr : Tendsto rn atTop (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (f : ℕ → P → X) (f₀ : P → X)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto
      (fun n => ∫ x in Metric.closedBall c (rn n), A n x (f n x) (f n x) ∂μ) atTop
      (𝓝 (∫ x in Metric.closedBall c r, A₀ x (f₀ x) (f₀ x) ∂μ)) := by
  have h := tendsto_integral_quadratic_of_tendsto_eLpNorm_of_ae_tendsto (μ := μ) (X := X)
    (fun n => (Metric.closedBall c (rn n)).indicator (A n))
    ((Metric.closedBall c r).indicator A₀)
    (fun n => (hA n).indicator measurableSet_closedBall)
    (fun n => norm_indicator_le_max (μ := μ) (E := X →L[ℝ] X →L[ℝ] ℝ)
      (Metric.closedBall c (rn n)) (A n) (hC n))
    (ae_tendsto_indicator_closedBall_of_tendsto_radius A A₀ hr hsphere hconv)
    f f₀ hf hf₀ hlim
  simpa only [integral_indicator_bilinear _ measurableSet_closedBall] using h

end MeasureTheory

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {P X : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
  [OpensMeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem isBoundedUnder_integral_quadratic_closedBall_of_weak
    {c : P} (rn : ℕ → ℝ)
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ C)
    (u : ℕ → Lp X 2 μ) (u₀ : Lp X 2 μ)
    (hu : ∀ F : Lp X 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => F (u n)) atTop (𝓝 (F u₀))) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n => ∫ x in Metric.closedBall c (rn n), A n x (u n x) (u n x) ∂μ) := by
  let AI : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ :=
    fun n => (Metric.closedBall c (rn n)).indicator (A n)
  have hAI (n : ℕ) : AEStronglyMeasurable (AI n) μ :=
    (hA n).indicator measurableSet_closedBall
  have hCI (n : ℕ) : ∀ᵐ x ∂μ, ‖AI n x‖ ≤ max 0 C := by
    filter_upwards [hC n] with x hx
    by_cases hxs : x ∈ Metric.closedBall c (rn n)
    · simpa only [AI, Set.indicator_of_mem hxs] using hx.trans (le_max_right 0 C)
    · change ‖(Metric.closedBall c (rn n)).indicator (A n) x‖ ≤ max 0 C
      rw [Set.indicator_of_notMem hxs]
      exact (ContinuousLinearMap.opNorm_zero : ‖(0 : X →L[ℝ] X →L[ℝ] ℝ)‖ = 0).le.trans
        (le_max_left 0 C)
  obtain ⟨D, hD⟩ := isBoundedUnder_integral_quadratic_of_weak AI
    (fun n x y => ((hAI n).apply_continuousLinearMap x).apply_continuousLinearMap y)
    (Eventually.of_forall hCI) u u₀ hu
  have heq (n : ℕ) : (∫ x, AI n x (u n x) (u n x) ∂μ) =
      ∫ x in Metric.closedBall c (rn n), A n x (u n x) (u n x) ∂μ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hxs : x ∈ Metric.closedBall c (rn n)
      · simp only [AI, Set.indicator_of_mem hxs]
      · simp only [AI, Set.indicator_of_notMem hxs, zero_apply]
  refine ⟨D, ?_⟩
  change ∀ᶠ n in atTop,
    (∫ x in Metric.closedBall c (rn n), A n x (u n x) (u n x) ∂μ) ≤ D
  change ∀ᶠ n in atTop, ‖∫ x, AI n x (u n x) (u n x) ∂μ‖ ≤ D at hD
  filter_upwards [hD] with n hn
  exact (le_abs_self _).trans (by simpa only [heq, Real.norm_eq_abs] using hn)

theorem sum_integral_quadratic_closedBall_le_liminf_of_weak_of_tendsto_radius
    {ι : Type*} [Fintype ι] {c : P} {r : ℝ} {rn : ℕ → ℝ}
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (A₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, ∀ z, 0 ≤ A n x z z)
    (hr : Tendsto rn atTop (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (u : ι → ℕ → Lp X 2 μ) (u₀ : ι → Lp X 2 μ)
    (hu : ∀ j (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => F (u j n)) atTop (𝓝 (F (u₀ j)))) :
    (∑ j, ∫ x in Metric.closedBall c r, A₀ x (u₀ j x) (u₀ j x) ∂μ) ≤
      liminf (fun n => ∑ j, ∫ x in Metric.closedBall c (rn n),
        A n x (u j n x) (u j n x) ∂μ) atTop := by
  let q (j : ι) (n : ℕ) := ∫ x in Metric.closedBall c (rn n),
    A n x (u j n x) (u j n x) ∂μ
  have hlo (j : ι) : IsBoundedUnder (· ≥ ·) atTop (q j) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ q j n
    exact Eventually.of_forall fun n => integral_nonneg_of_ae
      (ae_restrict_of_ae ((hpos n).mono fun x hx => hx _))
  have hhi (j : ι) : IsBoundedUnder (· ≤ ·) atTop (q j) :=
    isBoundedUnder_integral_quadratic_closedBall_of_weak rn A hA hC (u j) (u₀ j) (hu j)
  have hlsc (j : ι) : (∫ x in Metric.closedBall c r, A₀ x (u₀ j x) (u₀ j x) ∂μ) ≤
      liminf (q j) atTop :=
    integral_quadratic_closedBall_le_liminf_of_weak_of_tendsto_radius
      A A₀ hA hC hpos hr hsphere hconv (u j) (u₀ j) (hu j)
  have hsum := sum_liminf_le Finset.univ q (fun j _ => hlo j) (fun j _ => hhi j)
  have heqsum : (∑ j, q j) = (fun n => ∑ j, q j n) := by
    funext n
    exact Finset.sum_apply n Finset.univ q
  rw [heqsum] at hsum
  exact (Finset.sum_le_sum fun j _ => hlsc j).trans hsum

theorem sum_integral_quadratic_closedBall_le_of_weak_of_tendsto_L2
    {ι : Type*} [Fintype ι] {c : P} {r : ℝ} {rn : ℕ → ℝ}
    (A : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (A₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (B : ℕ → P → X →L[ℝ] X →L[ℝ] ℝ) (B₀ : P → X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hB : ∀ n, AEStronglyMeasurable (B n) μ)
    {CA CB : ℝ}
    (hCA : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ CA)
    (hCB : ∀ n, ∀ᵐ x ∂μ, ‖B n x‖ ≤ CB)
    (hpos : ∀ n, ∀ᵐ x ∂μ, ∀ z, 0 ≤ A n x z z)
    (hr : Tendsto rn atTop (𝓝 r)) (hsphere : μ (Metric.sphere c r) = 0)
    (hAconv : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)))
    (hBconv : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 (B₀ x)))
    (u : ι → ℕ → Lp X 2 μ) (u₀ : ι → Lp X 2 μ)
    (v : ι → ℕ → Lp X 2 μ) (v₀ : ι → Lp X 2 μ)
    (hu : ∀ j (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => F (u j n)) atTop (𝓝 (F (u₀ j))))
    (hv : ∀ j, Tendsto (v j) atTop (𝓝 (v₀ j)))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop,
      (∑ j, ∫ x in Metric.closedBall c (rn n), A n x (u j n x) (u j n x) ∂μ) ≤
        (∑ j, ∫ x in Metric.closedBall c (rn n), B n x (v j n x) (v j n x) ∂μ) + ε n) :
    (∑ j, ∫ x in Metric.closedBall c r, A₀ x (u₀ j x) (u₀ j x) ∂μ) ≤
      ∑ j, ∫ x in Metric.closedBall c r, B₀ x (v₀ j x) (v₀ j x) ∂μ := by
  let q (n : ℕ) := ∑ j, ∫ x in Metric.closedBall c (rn n),
    A n x (u j n x) (u j n x) ∂μ
  let q₀ := ∑ j, ∫ x in Metric.closedBall c r, B₀ x (v₀ j x) (v₀ j x) ∂μ
  have hlo : IsBoundedUnder (· ≥ ·) atTop q := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ q n
    exact Eventually.of_forall fun n => Finset.sum_nonneg fun j _ => integral_nonneg_of_ae
      (ae_restrict_of_ae ((hpos n).mono fun x hx => hx _))
  have hstrong : Tendsto (fun n => ∑ j,
      ∫ x in Metric.closedBall c (rn n), B n x (v j n x) (v j n x) ∂μ)
      atTop (𝓝 q₀) :=
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_integral_quadratic_closedBall_of_tendsto_L2_of_tendsto_radius
        B B₀ hB hCB hr hsphere hBconv (v j) (v₀ j) (hv j)
  have hright : Tendsto (fun n => (∑ j,
      ∫ x in Metric.closedBall c (rn n), B n x (v j n x) (v j n x) ∂μ) + ε n)
      atTop (𝓝 q₀) := by
    simpa only [add_zero] using hstrong.add hε
  have hupp : liminf q atTop ≤ q₀ := by
    apply liminf_le_of_le hlo
    intro b hb
    apply ge_of_tendsto hright
    filter_upwards [hb, hle] with n hbn hn
    exact hbn.trans hn
  exact (sum_integral_quadratic_closedBall_le_liminf_of_weak_of_tendsto_radius
    A A₀ hA hCA hpos hr hsphere hAconv u u₀ hu).trans hupp

end MeasureTheory

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/MovingBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/StrongConvergence.lean ======
section


noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
  {μ ν : Measure P}

private theorem tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub_of_ae_eq
    (u v : ℕ → P → X) (f g : P → X)
    (huf : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 μ) atTop (𝓝 0))
    (hvg : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0))
    (hfg : f =ᵐ[μ] g) :
    Tendsto (fun n => eLpNorm (fun x => u n x - v n x) 2 μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : eLpNorm (fun x => u n x - v n x) 2 μ ≤
      eLpNorm (fun x => u n x - f x) 2 μ + eLpNorm (fun x => v n x - g x) 2 μ := by
    have heq : (fun x => u n x - v n x) =ᵐ[μ]
        (fun x => (u n x - f x) - (v n x - g x)) := by
      filter_upwards [hfg] with x hx
      rw [hx]
      abel
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_sub_le (f := fun x => u n x - f x) (g := fun x => v n x - g x)
      (p := 2) (μ := μ) (by norm_num)
  have hsum : Tendsto
      (fun n => eLpNorm (fun x => u n x - f x) 2 μ +
        eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0) := by
    simpa only [add_zero] using huf.add hvg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hbound

private theorem integral_norm_sub_sq_tendsto_zero
    (u v : ℕ → P → X) (f g : P → X)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (huf : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 μ) atTop (𝓝 0))
    (hvg : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0))
    (hfg : f =ᵐ[μ] g) :
    Tendsto (fun n => ∫ x, ‖u n x - v n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub_of_ae_eq u v f g
    huf hvg hfg
  have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h
  have heq (n : ℕ) : (∫ x, ‖u n x - v n x‖ ^ 2 ∂μ) =
      (eLpNorm (fun x => u n x - v n x) 2 μ).toReal ^ 2 := by
    have hsub : MemLp (fun x => u n x - v n x) 2 μ :=
      (hu n).sub (hv n)
    have hm : MemLp (fun x => ‖u n x - v n x‖) 2 μ := hsub.norm
    rw [DifferentialGeometry.Analysis.Integration.integral_sq_eq_l2 hm]
    rw [eLpNorm_norm _ hsub.aestronglyMeasurable]
  simpa only [heq, Function.comp_def, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)]
    using hr.pow 2

theorem tendsto_integral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq_of_measure_le
    (hν : ν ≤ μ) (u v : ℕ → P → X) (f g : P → X)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (huf : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 μ) atTop (𝓝 0))
    (hvg : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0))
    (hfg : f =ᵐ[ν] g) :
    Tendsto (fun n => ∫ x, ‖u n x - v n x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  apply integral_norm_sub_sq_tendsto_zero u v f g
    (fun n => (hu n).mono_measure hν) (fun n => (hv n).mono_measure hν) _ _ hfg
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huf
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure _ hν)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvg
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure _ hν)

theorem tendsto_integral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq
    (u v : ℕ → P → X) (f g : P → X)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (huf : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 μ) atTop (𝓝 0))
    (hvg : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0))
    (hfg : f =ᵐ[μ] g) :
    Tendsto (fun n => ∫ x, ‖u n x - v n x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_integral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq_of_measure_le
    le_rfl u v f g hu hv huf hvg hfg

theorem tendsto_setIntegral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq
    (S : Set P) (u v : ℕ → P → X) (f g : P → X)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (huf : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 μ) atTop (𝓝 0))
    (hvg : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0))
    (hfg : f =ᵐ[μ.restrict S] g) :
    Tendsto (fun n => ∫ x in S, ‖u n x - v n x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_integral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq_of_measure_le
    Measure.restrict_le_self u v f g hu hv huf hvg hfg

end MeasureTheory

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/StrongConvergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ZeroExtension.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakPartialDeriv.indicator_of_cutoff
    {j : Fin d} {f g χ : E → ℝ} {Ω : Set E}
    (hf : HasWeakPartialDeriv j g f Ω) (hΩ : MeasurableSet Ω)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχΩ : tsupport χ ⊆ Ω)
    (hχone : ∀ᵐ x ∂volume.restrict Ω,
      (f x ≠ 0 ∨ g x ≠ 0) → χ =ᶠ[𝓝 x] (fun _ => 1)) :
    HasWeakPartialDeriv j (Ω.indicator g) (Ω.indicator f) univ := by
  classical
  intro φ hφ hφc _
  let ψ : E → ℝ := fun x => χ x * φ x
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψΩ : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hχΩ
  have hlocal := hf ψ hψ hψc hψΩ
  have hleft :
      (fun x => f x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =ᵐ[volume.restrict Ω]
        (fun x => f x * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    filter_upwards [hχone] with x hx
    by_cases hfx : f x = 0
    · simp only [hfx, zero_mul]
    · have hnear : ψ =ᶠ[𝓝 x] φ := by
        filter_upwards [hx (Or.inl hfx)] with y hy
        simp only [ψ, hy, one_mul]
      rw [hnear.fderiv_eq]
  have hright : (fun x => g x * ψ x) =ᵐ[volume.restrict Ω]
      (fun x => g x * φ x) := by
    filter_upwards [hχone] with x hx
    by_cases hgx : g x = 0
    · simp only [hgx, zero_mul]
    · have hχx : χ x = 1 := (hx (Or.inr hgx)).eq_of_nhds
      simp only [ψ, hχx, one_mul]
  rw [integral_congr_ae hleft, integral_congr_ae hright] at hlocal
  simp only [Measure.restrict_univ]
  calc
    (∫ x, Ω.indicator f x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x, Ω.indicator (fun y => f y * fderiv ℝ φ y (EuclideanSpace.single j 1)) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (Set.indicator_mul_left Ω f (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))).symm
    _ = ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single j 1) := integral_indicator hΩ
    _ = -∫ x in Ω, g x * φ x := hlocal
    _ = -∫ x, Ω.indicator (fun y => g y * φ y) x := by rw [integral_indicator hΩ]
    _ = -∫ x, Ω.indicator g x * φ x := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Set.indicator_mul_left Ω g φ

theorem HasWeakPartialDeriv.indicator_of_cutoff_of_ae_zero_off
    {j : Fin d} {f g χ : E → ℝ} {Ω K : Set E}
    (hf : HasWeakPartialDeriv j g f Ω) (hΩ : MeasurableSet Ω)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχΩ : tsupport χ ⊆ Ω)
    (hzero : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f x = 0 ∧ g x = 0)
    (hχone : ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) :
    HasWeakPartialDeriv j (Ω.indicator g) (Ω.indicator f) univ := by
  apply hf.indicator_of_cutoff hΩ hχ hχΩ
  filter_upwards [hzero] with x hx
  intro hfg
  have hxK : x ∈ K := by
    by_contra hxK
    obtain ⟨hfx, hgx⟩ := hx hxK
    exact hfg.elim (fun h => h hfx) (fun h => h hgx)
  exact hχone x hxK

end DeGiorgi

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private def MemW1pWitness.indicatorOfCutoff
    {p : ℝ≥0∞} {Ω : Set V} (hΩ : IsOpen Ω)
    {f χ : V → ℝ} (hf : MemW1pWitness p f Ω)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ω)
    (hcut : ∀ᵐ x ∂volume.restrict Ω,
      (f x ≠ 0 ∨ hf.weakGrad x ≠ 0) → χ =ᶠ[𝓝 x] 1) :
    MemW1pWitness p (Ω.indicator f) univ where
  memLp := by
    simpa only [Measure.restrict_univ] using
      (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf.memLp
  weakGrad := Ω.indicator hf.weakGrad
  weakGrad_component_memLp := by
    intro j
    have h := (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr
      (hf.weakGrad_component_memLp j)
    have heq : (fun x => (Ω.indicator hf.weakGrad x) j) =
        Ω.indicator (fun x => hf.weakGrad x j) := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    simpa only [Measure.restrict_univ, heq] using h
  isWeakGrad := by
    intro j
    have hcutj : ∀ᵐ x ∂volume.restrict Ω,
        (f x ≠ 0 ∨ hf.weakGrad x j ≠ 0) → χ =ᶠ[𝓝 x] 1 := by
      filter_upwards [hcut] with x hx
      intro hn
      apply hx
      rcases hn with hf | hg
      · exact Or.inl hf
      · right
        intro hz
        exact hg (by rw [hz]; rfl)
    have heq : (fun x => (Ω.indicator hf.weakGrad x) j) =
        Ω.indicator (fun x => hf.weakGrad x j) := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [heq]
    exact HasWeakPartialDeriv.indicator_of_cutoff (hf.isWeakGrad j) hΩ.measurableSet hχ hsupp hcutj

end DeGiorgi

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*}
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_extension_of_eq_on_collar
    {Ω : Set V} (hΩ : IsOpen Ω) {b : V} {a c : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hball : Metric.ball b c ⊆ Ω)
    {w q : V → F}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball b c))
    (hqw : q =ᵐ[volume.restrict (Metric.ball b c \ Metric.closedBall b a)] w) :
    ∃ (v : V → F), Nonempty (∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω) ∧
      (v =ᵐ[volume.restrict (Metric.ball b c)] q) ∧
      (v =ᵐ[volume.restrict (Ω \ Metric.closedBall b a)] w) := by
  classical
  let B := Metric.ball b c
  let hwB (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hball (hw i)
  let hd (i : ι) := (hq i).add ((hwB i).smul (-1))
  have hgrad (i : ι) := DeGiorgi.MemW1pWitness.weakGrad_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) sdiff_subset (hq i) (hwB i)
    (hqw.mono fun x hx => congrArg (fun z : F => z i) hx)
  have hrestr : (volume.restrict B).restrict (Metric.closedBall b a)ᶜ =
      volume.restrict (B \ Metric.closedBall b a) := by
    rw [Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet.compl]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, and_comm]
  let a' := (2 * a + c) / 3
  let c' := (a + 2 * c) / 3
  have haa' : a < a' := by dsimp only [a']; linarith
  have ha'c' : a' < c' := by dsimp only [a', c']; linarith
  have hc'c : c' < c := by dsimp only [c']; linarith
  let χ : ContDiffBump b := ⟨a', c', ha.trans_lt haa', ha'c'⟩
  have hχsupp : tsupport (χ : V → ℝ) ⊆ B := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hc'c
  have hcut (i : ι) : ∀ᵐ x ∂volume.restrict B,
      ((fun x => q x i + -1 * w x i) x ≠ 0 ∨ (hd i).weakGrad x ≠ 0) →
      (χ : V → ℝ) =ᶠ[𝓝 x] 1 := by
    have heq : ∀ᵐ x ∂volume.restrict B, x ∉ Metric.closedBall b a → q x = w x := by
      exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).mp
        (by rw [hrestr]; exact hqw)
    have hgeq : ∀ᵐ x ∂volume.restrict B, x ∉ Metric.closedBall b a →
        (hq i).weakGrad x = (hwB i).weakGrad x := by
      exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).mp
        (by rw [hrestr]; exact hgrad i)
    filter_upwards [heq, hgeq] with x hx hg
    intro hn
    by_cases hxa : x ∈ Metric.closedBall b a
    · exact χ.eventuallyEq_one_of_mem_ball (Metric.closedBall_subset_ball haa' hxa)
    · exfalso
      have hz : (hd i).weakGrad x = 0 := by
        change (hq i).weakGrad x + -1 • (hwB i).weakGrad x = 0
        rw [hg hxa]
        simp
      exact hn.elim (fun h => h (by rw [hx hxa]; ring)) (fun h => h hz)
  let hz (i : ι) := DeGiorgi.MemW1pWitness.indicatorOfCutoff Metric.isOpen_ball
    (hd i) χ.contDiff hχsupp (hcut i)
  let v : V → F := fun x => WithLp.toLp 2 fun i =>
    w x i + B.indicator (fun y => q y i + -1 * w y i) x
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω :=
    (hw i).add (DeGiorgi.MemW1pWitness.restrict hΩ (subset_univ _) (hz i))
  refine ⟨v, ⟨hv⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    ext i
    change w x i + B.indicator (fun y => q y i + -1 * w y i) x = q x i
    rw [indicator_of_mem (show x ∈ B from hx)]
    ring
  · have heq : ∀ᵐ x ∂volume, x ∈ B \ Metric.closedBall b a → q x = w x :=
      (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.diff
        Metric.isClosed_closedBall.measurableSet)).mp hqw
    filter_upwards [ae_restrict_of_ae heq,
      ae_restrict_mem (hΩ.measurableSet.diff Metric.isClosed_closedBall.measurableSet)]
      with x hx hxΩ
    ext i
    by_cases hxB : x ∈ B
    · have hxq := hx ⟨hxB, hxΩ.2⟩
      simp only [v, indicator_of_mem hxB, hxq]
      ring
    · simp only [v, indicator_of_notMem hxB, add_zero]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/ZeroExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakLocalComparison.lean ======
section


noncomputable section

open Manifold Set MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem sum_integral_quadratic_lp_columns_eq
    {b ρ : ℝ} (hρb : ρ ≤ b) (A : ℂ → F →L[ℝ] F →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Metric.closedBall (0 : ℂ) b)))
    {C : ℝ} (hC : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b), ‖A z‖ ≤ C)
    (f : ℂ → F) (G : Fin 2 → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
    (hG : ∀ j, (G j : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
      (fun z => fderiv ℝ f z (![1, Complex.I] j))) :
    (∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) ρ,
      A z (G j z) (G j z) ∂volume.restrict (Metric.closedBall (0 : ℂ) b)) =
      2 * ∫ z in Metric.closedBall (0 : ℂ) ρ,
        (A z (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A z (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  let μ := volume.restrict (Metric.closedBall (0 : ℂ) b)
  have hrestrict : μ.restrict (Metric.closedBall (0 : ℂ) ρ) =
      volume.restrict (Metric.closedBall (0 : ℂ) ρ) :=
    Measure.restrict_restrict_of_subset (Metric.closedBall_subset_closedBall hρb)
  have hbil (j : Fin 2) : Integrable (fun z => A z (G j z) (G j z)) μ :=
    integrable_bilinear_of_apply_aestronglyMeasurable A
      (fun x y => (hA.apply_continuousLinearMap x).apply_continuousLinearMap y)
      hC (Lp.memLp (G j)) (Lp.memLp (G j))
  have hi (j : Fin 2) : IntegrableOn (fun z =>
      A z (fderiv ℝ f z (![1, Complex.I] j)) (fderiv ℝ f z (![1, Complex.I] j)))
      (Metric.closedBall (0 : ℂ) ρ) := by
    have hi := (hbil j).integrableOn (s := Metric.closedBall (0 : ℂ) ρ)
    have heq : (fun z => A z (G j z) (G j z)) =ᵐ[μ.restrict (Metric.closedBall (0 : ℂ) ρ)]
        (fun z => A z (fderiv ℝ f z (![1, Complex.I] j))
          (fderiv ℝ f z (![1, Complex.I] j))) := by
      filter_upwards [ae_restrict_of_ae (hG j)] with z hz
      rw [hz]
    have hi' := hi.congr heq
    rwa [hrestrict] at hi'
  have heq (j : Fin 2) :
      (∫ z in Metric.closedBall (0 : ℂ) ρ, A z (G j z) (G j z) ∂μ) =
        ∫ z in Metric.closedBall (0 : ℂ) ρ,
          A z (fderiv ℝ f z (![1, Complex.I] j)) (fderiv ℝ f z (![1, Complex.I] j)) := by
    trans ∫ z in Metric.closedBall (0 : ℂ) ρ,
      A z (fderiv ℝ f z (![1, Complex.I] j)) (fderiv ℝ f z (![1, Complex.I] j)) ∂μ
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (hG j)] with z hz
      rw [hz]
    · rw [hrestrict]
  change (∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) ρ, A z (G j z) (G j z) ∂μ) = _
  simp_rw [heq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_div, integral_add (by simpa only [IntegrableOn, Matrix.cons_val_zero] using hi 0)
    (by simpa only [IntegrableOn, Matrix.cons_val_one, Matrix.cons_val_zero] using hi 1)]
  ring

end Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_pullback_quadratic_weak_limit_comparison
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (τ : ℕ → C(loopCircle, loopCircle))
    (hτ : ∀ n, IsWeaklyMonotoneOnce (τ n))
    (u v : ℕ → ℂ → F) (Ku Kv : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Ku n) (u n)) (hv : ∀ n, LipschitzWith (Kv n) (v n))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) 1) (range Φ))
    (hvK : ∀ n, MapsTo (v n) (Metric.closedBall (0 : ℂ) b) (range Φ))
    (htrace : ∀ n θ, u n (diskBoundary θ) = Φ (γ (τ n θ)))
    (hgap : Tendsto (fun n => ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b},
      ‖u n z - v n z‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b},
      ‖fderiv ℝ (u n) z‖ ^ 2 + ‖fderiv ℝ (v n) z‖ ^ 2) ≤ B)
    {V : Set F} (hV : IsOpen V) (hKV : range Φ ⊆ V)
    (T : F → F) (hT : Differentiable ℝ T) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    (hTK : MapsTo T V (range Φ)) (hfix : ∀ y ∈ range Φ, T y = y)
    (hmin : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
      (pullbackMetricCoefficients g r (u n z)
          (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
        pullbackMetricCoefficients g r (u n z)
          (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (u₀ v₀ : ℂ → F)
    (hu₀ : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b),
      Tendsto (fun n => u n z) atTop (𝓝 (u₀ z)))
    (hv₀ : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b),
      Tendsto (fun n => v n z) atTop (𝓝 (v₀ z)))
    (hu₀K : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b), u₀ z ∈ range Φ)
    (hv₀K : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b), v₀ z ∈ range Φ)
    (Gu Hv : Fin 2 → ℕ → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
    (G₀ H₀ : Fin 2 → Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)))
    (hGu : ∀ j n, (Gu j n : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
      (fun z => fderiv ℝ (u n) z (![1, Complex.I] j)))
    (hHv : ∀ j n, (Hv j n : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
      (fun z => fderiv ℝ (v n) z (![1, Complex.I] j)))
    (hweak : ∀ j (ℓ : Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) →L[ℝ] ℝ),
      Tendsto (fun n => ℓ (Gu j n)) atTop (𝓝 (ℓ (G₀ j))))
    (hstrong : ∀ j, Tendsto (Hv j) atTop (𝓝 (H₀ j))) :
    ∃ ρ ∈ Icc a b,
      (∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) ρ,
        pullbackMetricCoefficients g r (u₀ z) (G₀ j z) (G₀ j z)) ≤
        ∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) ρ,
          pullbackMetricCoefficients g r (v₀ z) (H₀ j z) (H₀ j z) := by
  let μ := volume.restrict (Metric.closedBall (0 : ℂ) b)
  let A := pullbackMetricCoefficients g r
  let e : (ℂ → F) → ℂ → ℝ := fun f z =>
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  let infimum := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
    weaklyMonotoneDiskCompetitors g γ)
  have hAc : ContinuousOn A U := (contDiffOn_pullback_metric_coefficients g hU hr).continuousOn
  have hnorm : Continuous (fun A : F →L[ℝ] F →L[ℝ] ℝ => ‖A‖) :=
    @continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance
  have hnormA : ContinuousOn (fun y => ‖A y‖) (range Φ) :=
    hnorm.comp_continuousOn (hAc.mono hΦU)
  obtain ⟨C, hC⟩ := ((isCompact_range hΦ).image_of_continuousOn hnormA).bddAbove
  have huKb (n : ℕ) : MapsTo (u n) (Metric.closedBall (0 : ℂ) b) (range Φ) :=
    (huK n).mono_left (Metric.closedBall_subset_closedBall hb1)
  have hAu (n : ℕ) : AEStronglyMeasurable (fun z => A (u n z)) μ :=
    (hAc.comp (hu n).continuous.continuousOn (fun z hz => hΦU (huKb n hz))).aestronglyMeasurable
      measurableSet_closedBall
  have hAv (n : ℕ) : AEStronglyMeasurable (fun z => A (v n z)) μ :=
    (hAc.comp (hv n).continuous.continuousOn (fun z hz => hΦU (hvK n hz))).aestronglyMeasurable
      measurableSet_closedBall
  have hCu (n : ℕ) : ∀ᵐ z ∂μ, ‖A (u n z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hC (mem_image_of_mem (fun y => ‖A y‖) (huKb n hz))
  have hCv (n : ℕ) : ∀ᵐ z ∂μ, ‖A (v n z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hC (mem_image_of_mem (fun y => ‖A y‖) (hvK n hz))
  have hAulim : ∀ᵐ z ∂μ, Tendsto (fun n => A (u n z)) atTop (𝓝 (A (u₀ z))) := by
    filter_upwards [hu₀, hu₀K] with z hz hzK
    exact ((hAc (u₀ z) (hΦU hzK)).continuousAt (hU.mem_nhds (hΦU hzK))).tendsto.comp hz
  have hAvlim : ∀ᵐ z ∂μ, Tendsto (fun n => A (v n z)) atTop (𝓝 (A (v₀ z))) := by
    filter_upwards [hv₀, hv₀K] with z hz hzK
    exact ((hAc (v₀ z) (hΦU hzK)).continuousAt (hU.mem_nhds (hΦU hzK))).tendsto.comp hz
  obtain ⟨ρ, h, hρ, _, _, _, _, hε, hle⟩ :=
    exists_pullback_energy_comparison_sequence g hΦ hU hr hΦU hleft τ hτ u v Ku Kv
      hu hv ha hab hb1 huK hvK htrace hgap henergy hV hKV T hT hL hTK hfix hmin
  let ε : ℕ → ℝ := fun n =>
    (∫ z in Metric.closedBall (0 : ℂ) (ρ n) \ Metric.closedBall (0 : ℂ) (ρ n - h n),
      e (attachThinAnnulus (u n) (v n) T (ρ n) (h n)) z) +
        ((∫ z in Metric.closedBall (0 : ℂ) 1, e (u n) z) - infimum)
  change Tendsto ε atTop (𝓝 0) at hε
  change ∀ᶠ n in atTop, (∫ z in Metric.closedBall (0 : ℂ) (ρ n), e (u n) z) ≤
    (∫ z in Metric.closedBall (0 : ℂ) (ρ n), e (v n) z) + ε n at hle
  obtain ⟨ρ₀, hρ₀, σ, hσ, hρlim⟩ := isCompact_Icc.isSeqCompact hρ
  have hσlim : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have hsphere : μ (Metric.sphere (0 : ℂ) ρ₀) = 0 :=
    le_antisymm
      ((Measure.restrict_apply_le (μ := volume) (Metric.closedBall (0 : ℂ) b)
        (Metric.sphere (0 : ℂ) ρ₀)).trans_eq (Measure.addHaar_sphere volume (0 : ℂ) ρ₀)) bot_le
  have hpos (n : ℕ) : ∀ᵐ z ∂μ, ∀ w, 0 ≤ A (u (σ n) z) w w :=
    Eventually.of_forall fun z w =>
      (pullbackMetricCoefficients_isPosSemidef g r (u (σ n) z)).isNonneg.nonneg w
  have hcomp : ∀ᶠ n in atTop,
      (∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) (ρ (σ n)),
        A (u (σ n) z) (Gu j (σ n) z) (Gu j (σ n) z) ∂μ) ≤
      (∑ j : Fin 2, ∫ z in Metric.closedBall (0 : ℂ) (ρ (σ n)),
        A (v (σ n) z) (Hv j (σ n) z) (Hv j (σ n) z) ∂μ) + 2 * ε (σ n) := by
    filter_upwards [hσlim.eventually hle] with n hn
    rw [sum_integral_quadratic_lp_columns_eq (hρ (σ n)).2 _ (hAu (σ n)) (hCu (σ n))
      (u (σ n)) (fun j => Gu j (σ n)) (fun j => hGu j (σ n)),
      sum_integral_quadratic_lp_columns_eq (hρ (σ n)).2 _ (hAv (σ n)) (hCv (σ n))
        (v (σ n)) (fun j => Hv j (σ n)) (fun j => hHv j (σ n))]
    change 2 * (∫ z in Metric.closedBall (0 : ℂ) (ρ (σ n)), e (u (σ n)) z) ≤
      2 * (∫ z in Metric.closedBall (0 : ℂ) (ρ (σ n)), e (v (σ n)) z) + 2 * ε (σ n)
    linarith
  refine ⟨ρ₀, hρ₀, ?_⟩
  have hout := sum_integral_quadratic_closedBall_le_of_weak_of_tendsto_L2
    (fun n z => A (u (σ n) z)) (fun z => A (u₀ z))
    (fun n z => A (v (σ n) z)) (fun z => A (v₀ z))
    (fun n => hAu (σ n)) (fun n => hAv (σ n))
    (fun n => hCu (σ n)) (fun n => hCv (σ n)) hpos hρlim hsphere
    (hAulim.mono fun z hz => hz.comp hσlim) (hAvlim.mono fun z hz => hz.comp hσlim)
    (fun j n => Gu j (σ n)) G₀ (fun j n => Hv j (σ n)) H₀
    (fun j ℓ => (hweak j ℓ).comp hσlim) (fun j => (hstrong j).comp hσlim)
    (fun n => 2 * ε (σ n)) (by simpa using (hε.comp hσlim).const_mul 2) hcomp
  have hrestrict : μ.restrict (Metric.closedBall (0 : ℂ) ρ₀) =
      volume.restrict (Metric.closedBall (0 : ℂ) ρ₀) :=
    Measure.restrict_restrict_of_subset (Metric.closedBall_subset_closedBall hρ₀.2)
  simpa only [hrestrict, A] using hout

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakLocalComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakReplacement.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem integrable_quadratic_weakGrad_column
    {ι : Type*} [Finite ι] {Ω : Set V}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι →L[ℝ] ℝ) (hA : ContinuousOn A K)
    {f : V → EuclideanSpace ℝ ι}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K) (j : Fin 2) :
    IntegrableOn (fun x => A (f x) (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) Ω := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfm : MemLp f 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun i => (hf i).memLp
  have hAm : Measurable (K.piecewise A 0) :=
    hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hm : AEStronglyMeasurable (fun x => A (f x)) (volume.restrict Ω) := by
    apply (hAm.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hfK] with x hx
    exact Set.piecewise_eq_of_mem K A 0 hx
  have hn : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hn
  have hb : ∀ᵐ x ∂volume.restrict Ω, ‖A (f x)‖ ≤ C :=
    hfK.mono fun x hx => hC (mem_image_of_mem _ hx)
  have hG : MemLp (fun x => WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) 2
      (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hf i).weakGrad_component_memLp j
  exact integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (f x))
    (fun a b => (hm.apply_continuousLinearMap a).apply_continuousLinearMap b) hb hG hG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem weak_replacement_energy_le_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc1 : c < 1)
    (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 c))
    (hqK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) c), q x ∈ range Φ)
    (hqw : q =ᵐ[volume.restrict (Metric.ball (0 : V) c \ Metric.closedBall 0 a)] w) :
    (∑ j : Fin 2, ∫ x in Metric.closedBall (0 : V) a,
      pullbackMetricCoefficients g r (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.closedBall (0 : V) a,
        pullbackMetricCoefficients g r (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
  classical
  let b : ℝ := (a + c) / 2
  have hab : a < b := by dsimp only [b]; linarith
  have hbc : b < c := by dsimp only [b]; linarith
  let e := Complex.orthonormalBasisOneI.repr
  let un (n : ℕ) : ℂ → F := Φ ∘ diskExtension (u n)
  let K := range Φ
  let A := pullbackMetricCoefficients g r
  have hK : IsCompact K := isCompact_range hΦ.continuous
  have hA : ContinuousOn A K :=
    (contDiffOn_pullback_metric_coefficients g hU hr).continuousOn.mono hΦU
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ K :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hb1 : b < 1 := hbc.trans hc1
  have hbpos : 0 < b := ha.trans hab
  have hballbc : Metric.closedBall (0 : V) b ⊆ Metric.ball (0 : V) c :=
    Metric.closedBall_subset_ball hbc
  have hballb1 : Metric.closedBall (0 : V) b ⊆ Metric.ball (0 : V) 1 :=
    Metric.closedBall_subset_ball hb1
  have hcball1 : Metric.ball (0 : V) c ⊆ Metric.ball (0 : V) 1 :=
    Metric.ball_subset_ball hc1.le
  have hret : ContDiffOn ℝ ∞ (Φ ∘ r) U := (hΦ.comp_contMDiffOn hr).contDiffOn
  have hretK : MapsTo (Φ ∘ r) U K := fun y _ => mem_range_self _
  have hretfix : ∀ y ∈ K, (Φ ∘ r) y = y := by
    rintro y ⟨p, rfl⟩
    exact congrArg Φ (hleft p)
  obtain ⟨Vt, T, L, hVt, hKVt, _, _, hT, _, _, hTL, hTK, hTfix⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_retraction_extension_fderiv_bound
      hK hU hΦU (Φ ∘ r) hret hretK hretfix
  obtain ⟨Ku, τ, Bu, _, huLip, huK, hτ, htrace, huInt, huBound, _, _, huMin⟩ :=
    exists_embedded_minimizing_sequence_bounds g (hΦ.of_le (by simp)) hU
      (hr.of_le (by simp)) hΦU hleft u hu hmin
  obtain ⟨vn, Kv, Bv, _, hvLip, hvSmooth, hvK, hvL2, hvDer, hvae, hvBound, _⟩ :=
    exists_lipschitz_complex_target_approximation_tendsto_energy_on_ball
      hK hU hΦU (Φ ∘ r) hret hretK hretfix Metric.isOpen_ball hq hqK hballbc A hA
  obtain ⟨Gu, G₀, hGu, hG₀, hGuWeak⟩ :=
    exists_complex_lp_gradient_columns_of_tendsto_inner hballb1 un w hs hw Ku huLip hrep hweak
  let Gq (j : Fin 2) (x : V) : F := WithLp.toLp 2 (fun i => (hq i).weakGrad x j)
  have hGqm (j : Fin 2) : MemLp (Gq j) 2 (volume.restrict (Metric.closedBall (0 : V) b)) :=
    MemLp.of_eval_piLp fun i => ((hq i).weakGrad_component_memLp j).mono_measure
      (Measure.restrict_mono_set volume hballbc)
  have hGqC (j : Fin 2) : MemLp (Gq j ∘ e) 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (hGqm j).comp_measurePreserving (measurePreserving_complex_plane_repr_closedBall b)
  let H₀ (j : Fin 2) : Lp F 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (hGqC j).toLp (Gq j ∘ e)
  have hH₀ (j : Fin 2) : (H₀ j : ℂ → F) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) b)]
      (Gq j ∘ e) := (hGqC j).coeFn_toLp
  obtain ⟨Hv, hHv, hHvStrong⟩ := exists_complex_lp_columns_tendsto_of_tendsto_eLpNorm
    vn (fun j => Gq j ∘ e) Kv hvLip b H₀ hH₀ hvDer
  have hwm : MemLp w 2 (volume.restrict (Metric.ball (0 : V) 1)) :=
    MemLp.of_eval_piLp fun i => (hw i).memLp
  have hqm : MemLp q 2 (volume.restrict (Metric.ball (0 : V) c)) :=
    MemLp.of_eval_piLp fun i => (hq i).memLp
  have hwCm : MemLp (w ∘ e) 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (hwm.mono_measure (Measure.restrict_mono_set volume hballb1)).comp_measurePreserving
      (measurePreserving_complex_plane_repr_closedBall b)
  have hqCm : MemLp (q ∘ e) 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (hqm.mono_measure (Measure.restrict_mono_set volume hballbc)).comp_measurePreserving
      (measurePreserving_complex_plane_repr_closedBall b)
  have hunm (n : ℕ) : MemLp (un n) 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (huLip n).continuous.continuousOn.memLp_restrict_compact (isCompact_closedBall _ _) 2
  have hvnm (n : ℕ) : MemLp (vn n) 2 (volume.restrict (Metric.closedBall (0 : ℂ) b)) :=
    (hvLip n).continuous.continuousOn.memLp_restrict_compact (isCompact_closedBall _ _) 2
  have huL2C : Tendsto (fun n => eLpNorm (fun z => un n z - w (e z)) 2
      (volume.restrict (Metric.closedBall (0 : ℂ) b))) atTop (𝓝 0) := by
    have hlocal : Tendsto (fun n => eLpNorm (fun x =>
        Φ (diskExtension (u n) (e.symm x)) - w x) 2
        (volume.restrict (Metric.ball (0 : V) b))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2
        (fun _ => zero_le) (fun n => eLpNorm_mono_measure _
          (Measure.restrict_mono_set volume (Metric.ball_subset_ball hb1.le)))
    have heq (n : ℕ) : eLpNorm (fun z => un n z - w (e z)) 2
        (volume.restrict (Metric.ball (0 : ℂ) b)) =
        eLpNorm (fun x => Φ (diskExtension (u n) (e.symm x)) - w x) 2
          (volume.restrict (Metric.ball (0 : V) b)) := by
      simpa only [Function.comp_def, e, LinearIsometryEquiv.symm_apply_apply, un] using
        eLpNorm_comp_complex_plane_repr_ball
          (fun x => Φ (diskExtension (u n) (e.symm x)) - w x) 2 b
    rw [← restrict_ball_eq_restrict_closedBall_complex b]
    simpa only [heq] using hlocal
  have hvL2C : Tendsto (fun n => eLpNorm (fun z => vn n z - q (e z)) 2
      (volume.restrict (Metric.closedBall (0 : ℂ) b))) atTop (𝓝 0) := by
    rw [← restrict_ball_eq_restrict_closedBall_complex b]
    exact hvL2
  have huAec : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b),
      Tendsto (fun n => un n z) atTop (𝓝 (w (e z))) := by
    have h := (measurePreserving_complex_plane_repr_closedBall b).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono_set volume hballb1) hae)
    simpa only [un, Function.comp_apply, e, LinearIsometryEquiv.symm_apply_apply] using h
  have hvAec : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b),
      Tendsto (fun n => vn n z) atTop (𝓝 (q (e z))) := by
    rw [← restrict_ball_eq_restrict_closedBall_complex b]
    exact hvae
  have hwKc : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b), w (e z) ∈ K :=
    (measurePreserving_complex_plane_repr_closedBall b).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono_set volume hballb1) hwK)
  have hqKc : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) b), q (e z) ∈ K :=
    (measurePreserving_complex_plane_repr_closedBall b).quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_mono_set volume hballbc) hqK)
  let a' : ℝ := (a + b) / 2
  have haa' : a < a' := by dsimp only [a']; linarith
  have ha'b : a' < b := by dsimp only [a']; linarith
  let S : Set ℂ := {z | ‖z‖ ∈ Icc a' b}
  have hSb : S ⊆ Metric.closedBall (0 : ℂ) b := fun z hz => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hS1 : S ⊆ Metric.closedBall (0 : ℂ) 1 :=
    hSb.trans (Metric.closedBall_subset_closedBall hb1.le)
  have hmaps : MapsTo e S (Metric.ball (0 : V) c \ Metric.closedBall 0 a) := by
    intro z hz
    constructor
    · simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz.2.trans_lt hbc
    · simp only [Metric.mem_closedBall, dist_zero_right, e.norm_map, not_le]
      exact haa'.trans_le hz.1
  have hweq : (w ∘ e) =ᵐ[volume.restrict S] (q ∘ e) :=
    (e.measurePreserving.quasiMeasurePreserving.restrict hmaps).ae hqw.symm
  have hgap : Tendsto (fun n => ∫ z in S, ‖un n z - vn n z‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_norm_sub_sq_of_tendsto_eLpNorm_sub_of_ae_eq_of_measure_le
      (Measure.restrict_mono_set volume hSb) un vn (w ∘ e) (q ∘ e) hunm hvnm
      huL2C hvL2C hweq
  have hvInt (n : ℕ) : IntegrableOn (fun z => ‖fderiv ℝ (vn n) z‖ ^ 2)
      (Metric.closedBall (0 : ℂ) b) := by
    let μ := volume.restrict (Metric.closedBall (0 : ℂ) b)
    let _ : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    have hm : MemLp (fun z => ‖fderiv ℝ (vn n) z‖) 2 μ := by
      apply MemLp.of_bound (measurable_fderiv ℝ (vn n)).norm.aestronglyMeasurable (Kv n)
      exact Eventually.of_forall fun z => by
        simpa only [norm_norm] using norm_fderiv_le_of_lipschitz ℝ (hvLip n) (x₀ := z)
    exact hm.integrable_sq
  have henergy (n : ℕ) : (∫ z in S, ‖fderiv ℝ (un n) z‖ ^ 2 +
      ‖fderiv ℝ (vn n) z‖ ^ 2) ≤ Bu + Bv := by
    rw [integral_add ((huInt n).mono_set hS1) ((hvInt n).mono_set hSb)]
    apply add_le_add
    · exact (setIntegral_mono_set (huInt n) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hS1)).trans (huBound n)
    · have hbnd := hvBound n
      rw [restrict_ball_eq_restrict_closedBall_complex b] at hbnd
      exact (setIntegral_mono_set (hvInt n) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hSb)).trans hbnd
  obtain ⟨ρ, hρ, hcomp⟩ := exists_pullback_quadratic_weak_limit_comparison
    g hΦ.continuous hU hr hΦU hleft τ hτ un vn Ku Kv huLip hvLip
    (ha.trans haa') ha'b hb1.le huK hvK htrace hgap henergy hVt hKVt T
    (hT.differentiable (by simp)) hTL hTK hTfix huMin (w ∘ e) (q ∘ e)
    huAec hvAec hwKc hqKc Gu Hv G₀ H₀
    (by simpa only [Complex.coe_orthonormalBasisOneI] using hGu)
    (by simpa only [Complex.coe_orthonormalBasisOneI] using hHv) hGuWeak hHvStrong
  have haρ : a ≤ ρ := haa'.le.trans hρ.1
  have hρc : ρ < c := hρ.2.trans_lt hbc
  have hρ1 : ρ < 1 := hρc.trans hc1
  have hrestrictb : volume.restrict (Metric.closedBall (0 : ℂ) ρ) ≤
      volume.restrict (Metric.closedBall (0 : ℂ) b) :=
    Measure.restrict_mono_set volume (Metric.closedBall_subset_closedBall hρ.2)
  have heqW (j : Fin 2) :
      (∫ z in Metric.closedBall (0 : ℂ) ρ, A (w (e z)) (G₀ j z) (G₀ j z)) =
        ∫ x in Metric.closedBall (0 : V) ρ, A (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
    trans ∫ z in Metric.closedBall (0 : ℂ) ρ, A (w (e z))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad (e z) j))
      (WithLp.toLp 2 (fun i => (hw i).weakGrad (e z) j))
    · apply integral_congr_ae
      filter_upwards [ae_mono hrestrictb (hG₀ j)] with z hz
      rw [hz]
    · exact (measurePreserving_complex_plane_repr_closedBall ρ).integral_comp
        e.toMeasurableEquiv.measurableEmbedding (fun x => A (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)))
  have heqQ (j : Fin 2) :
      (∫ z in Metric.closedBall (0 : ℂ) ρ, A (q (e z)) (H₀ j z) (H₀ j z)) =
        ∫ x in Metric.closedBall (0 : V) ρ, A (q x) (Gq j x) (Gq j x) := by
    trans ∫ z in Metric.closedBall (0 : ℂ) ρ, A (q (e z)) (Gq j (e z)) (Gq j (e z))
    · apply integral_congr_ae
      filter_upwards [ae_mono hrestrictb (hH₀ j)] with z hz
      simp only [hz, Function.comp_apply]
    · exact (measurePreserving_complex_plane_repr_closedBall ρ).integral_comp
        e.toMeasurableEquiv.measurableEmbedding (fun x => A (q x) (Gq j x) (Gq j x))
  change (∑ j, ∫ z in Metric.closedBall (0 : ℂ) ρ, A (w (e z)) (G₀ j z) (G₀ j z)) ≤
    ∑ j, ∫ z in Metric.closedBall (0 : ℂ) ρ, A (q (e z)) (H₀ j z) (H₀ j z) at hcomp
  simp_rw [heqW, heqQ] at hcomp
  let hwc (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball (0 : V) c) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hcball1 (hw i)
  exact sum_integral_quadratic_weakGrad_closedBall_le_of_ae_eq_on_collar
    (by norm_num) Metric.isOpen_ball hwc hq (fun _ y => A y) haρ
    (Metric.closedBall_subset_ball hρc) hqw.symm
    (fun j => (integrable_quadratic_weakGrad_column hK A hA hw hwK j).mono_set
      (Metric.closedBall_subset_ball hρ1))
    (fun j => (integrable_quadratic_weakGrad_column hK A hA hq hqK j).mono_set
      (Metric.closedBall_subset_ball hρc)) hcomp

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem weak_replacement_energy_le_on_interior_ball_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    {b : V} {a c : ℝ} (ha : 0 < a) (hac : a < c) (hbc : ‖b‖ + c < 1)
    (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball b c))
    (hqK : ∀ᵐ x ∂volume.restrict (Metric.ball b c), q x ∈ range Φ)
    (hqw : q =ᵐ[volume.restrict (Metric.ball b c \ Metric.closedBall b a)] w) :
    (∑ j : Fin 2, ∫ x in Metric.closedBall b a,
      pullbackMetricCoefficients g r (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.closedBall b a,
        pullbackMetricCoefficients g r (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
  have hball : Metric.ball b c ⊆ Metric.ball (0 : V) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x - b‖ < c := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (x - b) b
    linarith
  obtain ⟨v, ⟨hv⟩, hvq, hvw⟩ := exists_weak_extension_of_eq_on_collar
    Metric.isOpen_ball ha.le hac hball hw hq hqw
  let K := range Φ
  let A := pullbackMetricCoefficients g r
  have hK : IsCompact K := isCompact_range hΦ.continuous
  have hA : ContinuousOn A K :=
    (contDiffOn_pullback_metric_coefficients g hU hr).continuousOn.mono hΦU
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ K :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hvK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), v x ∈ K := by
    have hqae := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hqK
    have hveq := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hvq
    have hvweq := (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.diff
      Metric.isClosed_closedBall.measurableSet)).mp hvw
    filter_upwards [hwK, ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae hqae, ae_restrict_of_ae hveq, ae_restrict_of_ae hvweq]
      with x hxK hx hxq hxvq hxvw
    by_cases hxc : x ∈ Metric.ball b c
    · rw [hxvq hxc]
      exact hxq hxc
    · rw [hxvw ⟨hx, fun hxa => hxc (Metric.closedBall_subset_ball hac hxa)⟩]
      exact hxK
  let a₀ := (‖b‖ + c + 1) / 2
  let c₀ := (a₀ + 1) / 2
  have hca₀ : ‖b‖ + c < a₀ := by dsimp only [a₀]; linarith
  have ha₀1 : a₀ < 1 := by dsimp only [a₀]; linarith
  have ha₀ : 0 < a₀ := by
    have hc := ha.trans hac
    have hn := norm_nonneg b
    dsimp only [a₀]
    linarith
  have ha₀c₀ : a₀ < c₀ := by dsimp only [c₀]; linarith
  have hc₀1 : c₀ < 1 := by dsimp only [c₀]; linarith
  have hinner : Metric.closedBall b a ⊆ Metric.closedBall (0 : V) a₀ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x - b‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (x - b) b
    linarith
  let hv₀ (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball
    (Metric.ball_subset_ball hc₀1.le) (hv i)
  have hvw₀ : v =ᵐ[volume.restrict
      (Metric.ball (0 : V) c₀ \ Metric.closedBall 0 a₀)] w :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff
      (Metric.ball_subset_ball hc₀1.le) hinner) hvw
  have hcomp := weak_replacement_energy_le_of_disk_energy_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha₀ ha₀c₀ hc₀1 v hv₀
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hc₀1.le) hvK) hvw₀
  let ew := fun x => ∑ j : Fin 2, A (w x)
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
  let ev := fun x => ∑ j : Fin 2, A (v x)
    (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
  have hiw (j : Fin 2) := integrable_quadratic_weakGrad_column hK A hA hw hwK j
  have hiv (j : Fin 2) := integrable_quadratic_weakGrad_column hK A hA hv hvK j
  have houter : Metric.closedBall (0 : V) a₀ ⊆ Metric.ball (0 : V) 1 :=
    Metric.closedBall_subset_ball ha₀1
  have hiw₀ : IntegrableOn ew (Metric.closedBall (0 : V) a₀) :=
    (integrable_sum_quadratic_weakGrad hw hK A hA hwK).mono_set houter
  have hiv₀ : IntegrableOn ev (Metric.closedBall (0 : V) a₀) :=
    (integrable_sum_quadratic_weakGrad hv hK A hA hvK).mono_set houter
  have hcomp' : (∫ x in Metric.closedBall (0 : V) a₀, ew x) ≤
      ∫ x in Metric.closedBall (0 : V) a₀, ev x := by
    rw [integral_finsetSum _ (fun j _ => (hiw j).mono_set houter),
      integral_finsetSum _ (fun j _ => (hiv j).mono_set houter)]
    exact hcomp
  have hcoll := quadratic_weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) sdiff_subset
    hw hv hvw.symm (fun _ y => A y)
  have hsum : ew =ᵐ[volume.restrict
      (Metric.closedBall (0 : V) a₀ \ Metric.closedBall b a)] ev :=
    (ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left houter) hcoll).mono
      fun x hx => Finset.sum_congr rfl fun j _ => hx j
  have hsmall := setIntegral_le_of_ae_eq_on_sdiff Metric.isClosed_closedBall.measurableSet
    hinner hiw₀ hiv₀ hsum hcomp'
  let hvB (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hball (hv i)
  have heq := quadratic_weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) Metric.isOpen_ball (Subset.rfl)
    hvB hq hvq (fun _ y => A y)
  have heq' : (∫ x in Metric.closedBall b a, ev x) =
      ∑ j : Fin 2, ∫ x in Metric.closedBall b a, A (q x)
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
    rw [integral_finsetSum _ (fun j _ => (hiv j).mono_set (hinner.trans houter))]
    apply Finset.sum_congr rfl
    intro j hj
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset (Metric.closedBall_subset_ball hac) heq).mono
      fun x hx => hx j
  rw [heq', integral_finsetSum _ (fun j _ => (hiw j).mono_set (hinner.trans houter))] at hsmall
  exact hsmall

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/WeakReplacement.lean ======
