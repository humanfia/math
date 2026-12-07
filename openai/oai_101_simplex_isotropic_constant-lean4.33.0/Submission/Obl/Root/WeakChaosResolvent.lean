import Submission.Obl.Root.WeakChaosScalar
import Submission.Obl.Root.MeasurableMatrixCalculus
import Submission.Lib.EntropyRemainder.Interfaces

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakChaosResolvent

open Submission.Obl.Entropy__gaussian_chaos_resolvent

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- The matrix resolvent, with the gradient supplied through its coefficients.
The representative is chosen symmetrically entry by entry. -/
theorem matrix_of_coefficients {Y : E → Mat} {G : Fin m → E → Mat}
    (hY : ∀ x, (Y x).IsHermitian) (hGs : ∀ r x, (G r x).IsHermitian)
    (hYL : MatrixL2 Y) (hGL : ∀ r, MatrixL2 (G r))
    (hcoef : ∀ i j r a, gaussianCoeff ((hGL r i j).toLp (fun x => G r x i j)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff
        ((hYL i j).toLp (fun x => Y x i j)) (raiseIndex a r))
    (hmean : ∀ i j, (∫ x, Y x i j ∂γ) = 0)
    (hfirst : ∀ r i j, (∫ x, x r * Y x i j ∂γ) = 0) :
    ∃ g : Fin m → E → Mat,
      (∀ r x, (g r x).IsHermitian) ∧ (∀ r, MatrixL2 (g r)) ∧
      Submission.Lib.EntropyRemainder.WeakDivergence Y g ∧
      energy Y - (∑ r, energy (G r)) +
        (∫ x, ∑ r, ∑ i, ∑ j, quadratic (G r x i j)
          (g r x i j - G r x i j / 2) ∂γ) ≤ -(7/50) * energy Y := by
  classical
  have hex (i j : Fin m) := WeakChaosScalar.inverse_of_coefficients
    (hYL i j) (fun r => hGL r i j) (hcoef i j) (hmean i j) (fun r => hfirst r i j)
  choose v hvL hvDiv hvCross hvNorm hvGap using hex
  have hordered (i j : Fin m) (x : E) : Y x (min i j) (max i j) = Y x i j := by
    by_cases h : i ≤ j
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
      exact (hY x).apply i j
  have hgordered (i j : Fin m) (r : Fin m) (x : E) :
      G r x (min i j) (max i j) = G r x i j := by
    by_cases h : i ≤ j
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
      exact (hGs r x).apply i j
  let g : Fin m → E → Mat := fun r x => Matrix.of
    (fun i j => v (min i j) (max i j) r x)
  have hgL (r) : MatrixL2 (g r) := fun i j => hvL (min i j) (max i j) r
  refine ⟨g, ?_, hgL, ?_, ?_⟩
  · intro r x
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [g, Matrix.of_apply, star_trivial, min_comm j i, max_comm j i]
  · intro i j z hz hzc
    have hh := hvDiv (min i j) (max i j) z hz hzc
    simp only [hordered i j] at hh
    exact hh
  · have hcross (i j) : (∑ r, ∫ x, g r x i j * G r x i j ∂γ) =
        (∫ x, (Y x i j)^2 ∂γ) := by
      have hh := hvCross (min i j) (max i j)
      simp only [hordered i j, hgordered i j] at hh
      exact hh
    have hnorm (i j) : (∑ r, ∫ x, (g r x i j)^2 ∂γ) ≤
        (∫ x, (Y x i j)^2 ∂γ) / 2 := by
      have hh := hvNorm (min i j) (max i j)
      simp only [hordered i j] at hh
      exact hh
    have hclose (i j) := scalar_closing (fun r => hGL r i j) (fun r => hgL r i j)
      (hvGap i j) (hcross i j) (hnorm i j)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hclose i j))
    have hderiv : (∑ r, energy (G r)) =
        ∑ i, ∑ j, ∑ r, ∫ x, (G r x i j)^2 ∂γ := by
      simp_rw [energy_eq_sum (hGL _)]
      rw [Finset.sum_comm]
      congr 1
      funext i
      exact Finset.sum_comm
    rw [energy_eq_sum hYL, hderiv, quadratic_energy_eq_sum hGL hgL]
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum

open Submission.Lib.EntropyRemainder in
/-- Gaussian chaos estimate for an essentially bounded matrix field with an
L2 distributional derivative. All derivatives in the conclusion are weak. -/
theorem chaos_estimate {A : E → Mat} {Z : Fin m → E → Mat}
    (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hAb : ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R)
    (hmean : ∀ i j, (∫ x, A x i j ∂γ) = 0)
    (hZ : ∀ r, SquareIntegrable (Z r)) (hZs : ∀ r x, (Z r x).IsHermitian)
    (hw : ∀ i j, GaussianH1Duality.HasWeakGradient (fun x => A x i j)
      (fun r x => Z r x i j)) :
    ∃ g : Fin m → E → Mat,
      (∀ r x, (g r x).IsHermitian) ∧ (∀ r, SquareIntegrable (g r)) ∧
      WeakDivergence (nonlinearPart A) g ∧
      fieldEnergy A - (∑ r, fieldEnergy (Z r)) +
        (∫ x, ∑ r, ∑ i, ∑ j, Submission.Lib.EntropyTools.chaosQuadratic
          ((Z r x - Submission.Lib.EntropyRemainder.firstCoeff A r) i j)
          (g r x i j - (Z r x - Submission.Lib.EntropyRemainder.firstCoeff A r) i j / 2) ∂γ) ≤
        -(7/50) * fieldEnergy (nonlinearPart A) := by
  have hATop (i j) := MeasurableMatrixCalculus.memLp_top_entries hAm hAb i j
  have hAL (i j) : MemLp (fun x => A x i j) 2 γ := (hATop i j).mono_exponent le_top
  have hcoef (i j) := GaussianH1Duality.gradient_coefficients (hAL i j)
    (fun r => hZ r i j) (GaussianH1Duality.coordinate_mul_memLp (hATop i j)) (hw i j)
  have hprojection (i j) := WeakChaosScalar.projection (hAL i j)
    (fun r => hZ r i j) (hcoef i j)
  let G := fun r x => Z r x - Submission.Lib.EntropyRemainder.firstCoeff A r
  have hYL : MatrixL2 (nonlinearPart A) := nonlinearPart_memLp hAL
  have hGL (r) : MatrixL2 (G r) := fun i j => (hZ r i j).sub (memLp_const _)
  have hYeq (i j) : (fun x => nonlinearPart A x i j) = secondRemainder (fun x => A x i j) := by
    funext x
    simp only [nonlinearPart, linearPart, Submission.Lib.EntropyRemainder.firstCoeff,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      secondRemainder, linearChaos, Submission.Obl.Entropy__gaussian_chaos_resolvent.firstCoeff]
  have hcoeffG (i j r a) : gaussianCoeff ((hGL r i j).toLp (fun x => G r x i j)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff
        ((hYL i j).toLp (fun x => nonlinearPart A x i j)) (raiseIndex a r) := by
    obtain ⟨hY, hG, hh, _⟩ := hprojection i j
    simpa only [← hYeq i j, G, Matrix.sub_apply, Submission.Lib.EntropyRemainder.firstCoeff,
      Matrix.of_apply, Submission.Obl.Entropy__gaussian_chaos_resolvent.firstCoeff] using hh r a
  obtain ⟨g, hgs, hgL, hgDiv, hgBound⟩ := matrix_of_coefficients
    (nonlinearPart_isHermitian hA)
    (fun r x => (hZs r x).sub (firstCoeff_isHermitian hA r)) hYL hGL hcoeffG
    (nonlinearPart_mean hAL hmean) (nonlinearPart_coord hAL)
  have hcancel : energy A - (∑ r, energy (Z r)) =
      energy (nonlinearPart A) - (∑ r, energy (G r)) := by
    have hswap (b : Fin m → Fin m → Fin m → ℝ) :
        (∑ r, ∑ i, ∑ j, b r i j) = ∑ i, ∑ j, ∑ r, b r i j := by
      rw [Finset.sum_comm]
      congr 1
      funext i
      exact Finset.sum_comm
    rw [energy_eq_sum hAL, energy_eq_sum hYL]
    simp_rw [energy_eq_sum (hZ _), energy_eq_sum (hGL _)]
    rw [hswap (fun r i j => ∫ x, (Z r x i j)^2 ∂γ),
      hswap (fun r i j => ∫ x, (G r x i j)^2 ∂γ),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_, _, _, hh⟩ := hprojection i j
    simpa only [← hYeq i j, G, Matrix.sub_apply, Submission.Lib.EntropyRemainder.firstCoeff,
      Matrix.of_apply, Submission.Obl.Entropy__gaussian_chaos_resolvent.firstCoeff] using hh
  refine ⟨g, hgs, hgL, hgDiv, ?_⟩
  change energy A - (∑ r, energy (Z r)) + _ ≤ -(7/50) * energy (nonlinearPart A)
  rw [hcancel]
  exact hgBound

end Submission.Obl.Root.WeakChaosResolvent
