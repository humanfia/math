import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Convolution limits and summable operator bounds

Written by session x0015 in o002; adapted here for its child o014.

The finite norm bound supplies measurability, so pointwise convergence can be
used with Fatou without a separate measurability assumption on the limit.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Submission.Obl.br3_dyadic_convolution_sum

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- A pointwise limit inherits a uniform finite `Lᵖ` bound. -/
theorem eLpNorm_le_of_pointwise_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {F : ℕ → α → ℂ} {g : α → ℂ}
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ n, eLpNorm (F n) p μ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    eLpNorm g p μ ≤ C := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((hbound n).trans_lt hC).ne
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    .of_forall hlim
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim') hlim'

/-- Uniformly bounded kernels that converge pointwise give convergent convolutions
against every integrable function. -/
theorem convolution_tendsto_of_bounded_kernels
    {P : ℕ → R3 → ℂ} {K : R3 → ℂ}
    (hP : ∀ n, AEStronglyMeasurable (P n) volume)
    {B : ℝ} (hbound : ∀ n x, ‖P n x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (K x)))
    {f : R3 → ℂ} (hf : Integrable f volume) (x : R3) :
    Tendsto (fun n => ∫ y, P n (x - y) * f y) atTop
      (𝓝 (∫ y, K (x - y) * f y)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => B * ‖f y‖)
  · intro n
    exact ((hP n).comp_measurePreserving (volume.measurePreserving_sub_left x)).mul
      hf.aestronglyMeasurable
  · exact hf.norm.const_mul B
  · intro n
    exact .of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound n (x - y)) (norm_nonneg _)
  · exact .of_forall fun y => (hlim (x - y)).mul tendsto_const_nhds

/-- Both signs of a geometric family of shells have a summable scalar bound. -/
theorem summable_dyadic_rpow {t : ℝ} (ht : t < 0) :
    Summable (fun n : ℕ => ((2 : ℝ) ^ (n + 1)) ^ t) := by
  have hgeo : Summable (fun n : ℕ => ((2 : ℝ) ^ t) ^ n) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht)
  have hs : Summable (fun n : ℕ => ((2 : ℝ) ^ t) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hgeo
  convert hs using 1
  funext n
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

/-- Triangle inequalities for a finite sum of the two signed shell families. -/
theorem signed_partial_sum_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F0 : α → ℂ) (F : Bool → ℕ → α → ℂ) (b : ℕ → ℝ≥0∞)
    (A B0 : ℝ≥0∞)
    (h0 : eLpNorm F0 3 μ ≤ B0 * A)
    (hF : ∀ s n, eLpNorm (F s n) 3 μ ≤ b n * A) (N : ℕ) :
    eLpNorm (F0 + ∑ n ∈ Finset.range N, (F true n + F false n)) 3 μ ≤
      (B0 + 2 * ∑' n, b n) * A := by
  calc
    _ ≤ eLpNorm F0 3 μ +
        eLpNorm (∑ n ∈ Finset.range N, (F true n + F false n)) 3 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ B0 * A + ∑ n ∈ Finset.range N, (b n * A + b n * A) := by
      apply add_le_add h0
      apply (eLpNorm_sum_le (by norm_num)).trans
      apply Finset.sum_le_sum
      intro n hn
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hF true n) (hF false n))
    _ = (B0 + 2 * ∑ n ∈ Finset.range N, b n) * A := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [two_mul, add_mul]
    _ ≤ (B0 + 2 * ∑' n, b n) * A := by
      gcongr
      exact ENNReal.sum_le_tsum (Finset.range N)

/-- Summable dyadic convolution bounds pass to a uniformly bounded pointwise
kernel limit. The assumption is the canonical complex Young estimate. -/
theorem dyadic_convolution_sum
    (hYoung : ∀ (K f : R3 → ℂ), Integrable K volume → MemLp f 3 volume →
      eLpNorm (fun x : R3 => ∫ y : R3, K (x - y) * f y) 3 volume ≤
        eLpNorm K 1 volume * eLpNorm f 3 volume)
    (δ ν : ℝ) (hν : 0 < ν) (hνδ : ν < δ)
    (K K0 : R3 → ℂ) (H : Bool → ℕ → R3 → ℂ)
    (hK0 : Integrable K0 volume)
    (hH : ∀ s n, Continuous (H s n) ∧ HasCompactSupport (H s n))
    (hlim : ∀ x : R3, Tendsto (fun N : ℕ =>
      K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x)) atTop (𝓝 (K x)))
    (hbounded : ∃ B : ℝ, ∀ N x,
      ‖K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x)‖ ≤ B)
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hest : ∀ s n (f : SchwartzMap R3 ℂ),
      eLpNorm (fun x : R3 => ∫ y : R3, H s n (x - y) * f y) 3 volume ≤
        ENNReal.ofReal (C0 * ((2 : ℝ) ^ (n + 1)) ^ (-δ + ν)) *
          eLpNorm (⇑f) 3 volume) :
    ∃ C : ℝ, ∀ f : SchwartzMap R3 ℂ,
      eLpNorm (fun x : R3 => ∫ y : R3, K (x - y) * f y) 3 volume ≤
        ENNReal.ofReal C * eLpNorm (⇑f) 3 volume := by
  let b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    (C0 * ((2 : ℝ) ^ (n + 1)) ^ (-δ + ν))
  have hb : (∑' n, b n) < ∞ := by
    exact ((summable_dyadic_rpow (by linarith : -δ + ν < 0)).mul_left C0).tsum_ofReal_lt_top
  let B : ℝ≥0∞ := eLpNorm K0 1 volume + 2 * ∑' n, b n
  have hB : B < ∞ := by
    apply ENNReal.add_lt_top.mpr
    exact ⟨memLp_one_iff_integrable.mpr hK0, ENNReal.mul_lt_top (by norm_num) hb⟩
  refine ⟨B.toReal, fun f => ?_⟩
  rw [ENNReal.ofReal_toReal hB.ne]
  let P : ℕ → R3 → ℂ := fun N x =>
    K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x)
  have hHi (s : Bool) (n : ℕ) : Integrable (H s n) volume :=
    (hH s n).1.integrable_of_hasCompactSupport (hH s n).2
  have hPi (N : ℕ) : Integrable (P N) volume :=
    hK0.add (integrable_finsetSum (Finset.range N) (fun n hn => (hHi true n).add (hHi false n)))
  have hi (J : R3 → ℂ) (hJ : Integrable J volume) (x : R3) :
      Integrable (fun y : R3 => J (x - y) * f y) volume :=
    (hJ.comp_sub_left x).mul_bdd f.continuous.aestronglyMeasurable
      (.of_forall (SchwartzMap.norm_le_seminorm ℝ f))
  have hsplit (N : ℕ) : (fun x : R3 => ∫ y : R3, P N (x - y) * f y) =
      (fun x : R3 => ∫ y : R3, K0 (x - y) * f y) +
        ∑ n ∈ Finset.range N,
          ((fun x : R3 => ∫ y : R3, H true n (x - y) * f y) +
            (fun x : R3 => ∫ y : R3, H false n (x - y) * f y)) := by
    funext x
    simp only [P, add_mul, Finset.sum_mul, Pi.add_apply, Finset.sum_apply]
    have his (n : ℕ) : Integrable (fun y : R3 =>
        H true n (x - y) * f y + H false n (x - y) * f y) volume :=
      (hi _ (hHi true n) x).add (hi _ (hHi false n) x)
    have hsum := integrable_finsetSum (Finset.range N)
      (f := fun n y => H true n (x - y) * f y + H false n (x - y) * f y)
      (fun n hn => his n)
    rw [integral_add (hi K0 hK0 x) hsum]
    congr 1
    rw [integral_finsetSum (Finset.range N)
      (f := fun n y => H true n (x - y) * f y + H false n (x - y) * f y)
      (fun n hn => his n)]
    apply Finset.sum_congr rfl
    intro n hn
    exact integral_add (hi _ (hHi true n) x) (hi _ (hHi false n) x)
  have hpartial (N : ℕ) :
      eLpNorm (fun x : R3 => ∫ y : R3, P N (x - y) * f y) 3 volume ≤
        B * eLpNorm (⇑f) 3 volume := by
    rw [hsplit]
    exact signed_partial_sum_bound _ _ b (eLpNorm (⇑f) 3 volume)
      (eLpNorm K0 1 volume) (hYoung K0 f hK0 (f.memLp 3))
      (fun s n => hest s n f) N
  obtain ⟨D, hD⟩ := hbounded
  exact eLpNorm_le_of_pointwise_limit
    (ENNReal.mul_lt_top hB (f.memLp 3 volume).eLpNorm_lt_top) hpartial
    (fun x => convolution_tendsto_of_bounded_kernels
      (fun N => (hPi N).aestronglyMeasurable) hD hlim f.integrable x)

end Submission.Obl.br3_dyadic_convolution_sum

theorem Submission.br3_dyadic_convolution_sum : (∀ (K f : EuclideanSpace ℝ (Fin 3) → ℂ), MeasureTheory.Integrable K MeasureTheory.volume → MeasureTheory.MemLp f 3 MeasureTheory.volume → MeasureTheory.eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) => ∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * f y) 3 MeasureTheory.volume ≤ MeasureTheory.eLpNorm K 1 MeasureTheory.volume * MeasureTheory.eLpNorm f 3 MeasureTheory.volume) → ∀ (δ ν : ℝ), 0 < ν → ν < δ → ∀ (K K0 : EuclideanSpace ℝ (Fin 3) → ℂ) (H : Bool → ℕ → EuclideanSpace ℝ (Fin 3) → ℂ), MeasureTheory.Integrable K0 MeasureTheory.volume → (∀ (s : Bool) (n : ℕ), Continuous (H s n) ∧ HasCompactSupport (H s n)) → (∀ x : EuclideanSpace ℝ (Fin 3), Filter.Tendsto (fun N : ℕ => (K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x))) Filter.atTop (nhds (K x))) → (∃ B : ℝ, ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)), ‖(K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x))‖ ≤ B) → ∀ C0 : ℝ, 0 ≤ C0 → (∀ (s : Bool) (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ), MeasureTheory.eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) => ∫ y : EuclideanSpace ℝ (Fin 3), (H s n) (x - y) * f y) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C0 * ((2 : ℝ) ^ (n + 1)) ^ (-δ + ν)) * MeasureTheory.eLpNorm (⇑f) 3 MeasureTheory.volume) → ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, MeasureTheory.eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) => ∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * f y) 3 MeasureTheory.volume ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (⇑f) 3 MeasureTheory.volume :=
  Submission.Obl.br3_dyadic_convolution_sum.dyadic_convolution_sum
