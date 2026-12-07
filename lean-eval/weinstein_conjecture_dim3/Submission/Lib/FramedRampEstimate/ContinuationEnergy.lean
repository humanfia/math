-- Adapted from: here:o019
import Submission.Lib.FramedExterior
import Submission.Lib.FramedWeitzenbock.SpinReaction
import Submission.Lib.SpinorFrame

/-! An action bound for continuation with a varying scale. The spinor used along
flow lines has the same physical normalization as the extended Hessian. -/

noncomputable section

namespace Submission.Lib.FramedRampEstimate

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedExterior Submission.Lib.FramedWeitzenbock
open Set MeasureTheory
open scoped Manifold ContDiff

theorem moment_contraction_le (p : Fin 3 → ℝ) (hp : ∑ j, p j ^ 2 = 1)
    (s : Spinor) : |∑ j, p j * moment j s| ≤ realPair s s := by
  have bound (v : Fin 3 → ℝ) (hv : ∑ j, v j ^ 2 = 1) :
      (∑ j, v j * moment j s) ≤ realPair s s := by
    have h := spinPair_nonneg (negativeSpin v s)
    rw [negativeSpin_square hv] at h
    linarith
  refine abs_le.mpr ⟨?_, bound p hp⟩
  have h := bound (-p) (by simpa only [Pi.neg_apply, neg_sq] using hp)
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h
  linarith

private theorem completed_square (p R : Fin 3 → ℝ) (hp : ∑ j, p j ^ 2 = 1) (v : ℝ) :
    -(∑ j, R j ^ 2) + v / 2 * (∑ j, p j * R j) ≤ v ^ 2 / 16 := by
  have h (j : Fin 3) : (R j - v / 4 * p j) ^ 2 =
      R j ^ 2 - v / 2 * (p j * R j) + (v ^ 2 / 16) * p j ^ 2 := by ring
  have hn : 0 ≤ ∑ j, (R j - v / 4 * p j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [h] at hn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp] at hn
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

theorem component_continuous (P : OneForm I (M := M)) (j : Fin 3) :
    Continuous (fun x => g.frame.components P x j) :=
  (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)).continuous

theorem magnetic_continuous (F : TwoForm I (M := M)) (j : Fin 3) :
    Continuous (fun x => g.frame.magnetic F x j) :=
  (Submission.Lib.ReebFlow.contMDiff_twoForm_apply F (g.frame.vec (j+1)) (g.frame.vec (j+2))).continuous

/-- The connection component of the gradient at physical spinor `Φ`. -/
def magneticResidual (dh : TwoForm I (M := M)) (r : ℝ) (u : Configuration I M)
    (Φ : M → Spinor) (x : M) (j : Fin 3) : ℝ :=
  g.frame.magnetic u.curvature x j - moment j (Φ x) / 2 +
    r * g.frame.components a x j - g.frame.magnetic dh x j

theorem magneticResidual_eq_zero {h : OneForm I (M := M)} {dh : TwoForm I (M := M)}
    (hh : IsExteriorDerivative I h dh) {r : ℝ} (hr : 0 ≤ r) {u : Configuration I M}
    (hu : Solves g h r u) (x : M) (j : Fin 3) :
    magneticResidual g dh r u (fun y => Real.sqrt (2 * r) • u.spinor y) x j = 0 := by
  rw [magneticResidual, hu.2.2.2, magnetic_eq_curl g.frame hh, moment_real_smul,
    Real.sq_sqrt (by positivity)]
  ring

private theorem action_rate_density_le (dh : TwoForm I (M := M)) (r v : ℝ) (u : Configuration I M)
    (Φ : M → Spinor) (x : M) {K : ℝ} (hK : realPair (Φ x) (Φ x) ≤ K) :
    -(∑ j, magneticResidual g dh r u Φ x j ^ 2) +
        v / 2 * (∑ j, g.frame.components a x j * g.frame.magnetic u.curvature x j) ≤
      v ^ 2 / 16 + |v| / 2 * (K / 2 + |r|) +
        v / 2 * ∑ j, g.frame.components a x j * g.frame.magnetic dh x j := by
  let p := g.frame.components a x
  let R := magneticResidual g dh r u Φ x
  let m := fun j => moment j (Φ x)
  let P := g.frame.magnetic dh x
  have hu : ∑ j, p j ^ 2 = 1 := g.unit x
  have hmag (j : Fin 3) : p j * g.frame.magnetic u.curvature x j =
      p j * R j + (1 / 2 : ℝ) * (p j * m j) - r * p j ^ 2 + p j * P j := by
    dsimp [p, R, m, P, magneticResidual]
    ring
  have hforce : |(∑ j, p j * m j) / 2 - r| ≤ K / 2 + |r| := calc
    _ ≤ |(∑ j, p j * m j) / 2| + |r| := abs_sub _ _
    _ ≤ K / 2 + |r| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add_left (div_le_div_of_nonneg_right ((moment_contraction_le p hu (Φ x)).trans hK) (by norm_num : (0 : ℝ) ≤ 2)) _
  have hprod : v / 2 * ((∑ j, p j * m j) / 2 - r) ≤ |v| / 2 * (K / 2 + |r|) := calc
    _ ≤ |v / 2 * ((∑ j, p j * m j) / 2 - r)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact mul_le_mul_of_nonneg_left hforce (by positivity)
  change -(∑ j, R j ^ 2) + v / 2 * (∑ j, p j * g.frame.magnetic u.curvature x j) ≤
    _ + v / 2 * ∑ j, p j * P j
  simp_rw [hmag]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hu]
  linarith only [completed_square p R hu v, hprod]

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

/-- A variation of scale at speed `v` costs a quantity of order `|v|`, uniformly
on bounded scales and bounded physical spinors. The nonpositive squared gradient
of the connection absorbs the uncontrolled curvature in the contact energy. -/
theorem continuation_rate_le (dh : TwoForm I (M := M)) (r v : ℝ) (u : Configuration I M)
    (Φ : M → Spinor) (hΦ : Continuous Φ) {K : ℝ} (hK : ∀ x, realPair (Φ x) (Φ x) ≤ K) :
    -(∫ x, ∑ j, magneticResidual g dh r u Φ x j ^ 2 ∂g.vol) - v / 2 * energy g 0 u ≤
      g.vol.real univ * (v ^ 2 / 16 + |v| / 2 * (K / 2 + |r|)) + v / 2 * pairing g a dh := by
  let R (x : M) := ∑ j, magneticResidual g dh r u Φ x j ^ 2
  let A (F : TwoForm I (M := M)) (x : M) := ∑ j, g.frame.components a x j * g.frame.magnetic F x j
  let C := v ^ 2 / 16 + |v| / 2 * (K / 2 + |r|)
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f g.vol :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (F) : Integrable (A F) g.vol := hint (continuous_finsetSum _ fun j _ =>
    (component_continuous g a j).mul (magnetic_continuous g F j))
  have hmoment (j : Fin 3) : Continuous (moment j) := by
    unfold moment realPair
    simp_rw [← cliffL_apply]
    fun_prop
  have hR : Integrable R g.vol := by
    apply hint (continuous_finsetSum _ fun j _ => ?_)
    exact (((((magnetic_continuous g u.curvature j).sub (((hmoment j).comp hΦ).div_const 2)).add
      ((component_continuous g a j).const_mul r)).sub (magnetic_continuous g dh j)).pow 2)
  have H := integral_mono (μ := g.vol) (hR.neg.add ((hA u.curvature).const_mul (v / 2)))
    ((integrable_const C).add ((hA dh).const_mul (v / 2))) (fun x => action_rate_density_le g dh r v u Φ x (hK x))
  simp only [Pi.add_apply, Pi.neg_apply] at H
  rw [integral_add (f := fun x => -R x) hR.neg ((hA u.curvature).const_mul (v / 2)), integral_neg,
      integral_add (integrable_const C) ((hA dh).const_mul (v / 2)),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at H
  change -(∫ x, R x ∂g.vol) - v / 2 * (0 - ∫ x, A u.curvature x ∂g.vol) ≤
    g.vol.real univ * C + v / 2 * ∫ x, A dh x ∂g.vol
  linarith only [H]

/-- Endpoint action gain along a unit-time continuation. Here `ρ` is the scale,
`δ` bounds its speed, and the differential inequality is the action identity
with spinor dissipation omitted. The bound tends to zero with `δ`. -/
theorem continuation_action_gain (dh : TwoForm I (M := M)) (ρ A : ℝ → ℝ)
    (u : ℝ → Configuration I M) (Φ : ℝ → M → Spinor) (K L δ : ℝ) (hK₀ : 0 ≤ K)
    (hA : ContinuousOn A (Icc 0 1))
    (hΦ : ∀ t ∈ Ioo (0 : ℝ) 1, Continuous (Φ t))
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, realPair (Φ t x) (Φ t x) ≤ K)
    (hρ : ∀ t ∈ Ioo (0 : ℝ) 1, |ρ t| ≤ L)
    (hδ : ∀ t ∈ Ioo (0 : ℝ) 1, |deriv ρ t| ≤ δ)
    (hflow : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ D, HasDerivAt A D t ∧
      D ≤ -(∫ x, ∑ j, magneticResidual g dh (ρ t) (u t) (Φ t) x j ^ 2 ∂g.vol) -
        deriv ρ t / 2 * energy g 0 (u t)) :
    A 1 - A 0 ≤ g.vol.real univ * (δ ^ 2 / 16 + δ / 2 * (K / 2 + L)) +
      δ / 2 * |pairing g a dh| := by
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope A (by norm_num : (0 : ℝ) < 1) hA
    (fun t ht => (hflow t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨D, hdA, hD⟩ := hflow t ht
  have hbound := (hD.trans (continuation_rate_le g dh (ρ t) (deriv ρ t) (u t) (Φ t) (hΦ t ht) (hK t ht)))
  rw [hdA.deriv, sub_zero, div_one] at hslope
  rw [← hslope]
  refine hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) ?_)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← sq_abs (deriv ρ t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδ t ht) 2
  · apply mul_le_mul (div_le_div_of_nonneg_right (hδ t ht) (by norm_num)) (by linarith [hρ t ht])
    · positivity
    · exact div_nonneg ((abs_nonneg _).trans (hδ t ht)) (by norm_num)
  · calc
      _ ≤ |deriv ρ t / 2 * pairing g a dh| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hδ t ht) (by norm_num)) (abs_nonneg _)

end Submission.Lib.FramedRampEstimate
