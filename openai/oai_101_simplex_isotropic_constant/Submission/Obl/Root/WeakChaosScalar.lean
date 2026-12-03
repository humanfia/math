import Submission.Obl.Root.GaussianWeakGradient
import Submission.Obl.Entropy__gaussian_chaos_resolvent.ProjectionScalar

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakChaosScalar

open Submission.Obl.Entropy__gaussian_chaos_resolvent

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- The second-chaos inverse and its sharp estimates depend only on the
Hermite coefficient identity for the derivative. -/
theorem inverse_of_coefficients {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ)
    (hcoef : ∀ r a, gaussianCoeff ((hD r).toLp (D r)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hf.toLp f) (raiseIndex a r))
    (hmean : (∫ x, f x ∂γ) = 0)
    (hfirst : ∀ r, (∫ x, x r * f x ∂γ) = 0) :
    ∃ v : Fin m → E → ℝ,
      (∀ r, MemLp (v r) 2 γ) ∧
      (∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
        (∫ x, f x * z x ∂γ) = ∑ r, ∫ x, v r x * coordDeriv z r x ∂γ) ∧
      (∑ r, ∫ x, v r x * D r x ∂γ) = (∫ x, (f x)^2 ∂γ) ∧
      (∑ r, ∫ x, (v r x)^2 ∂γ) ≤ (∫ x, (f x)^2 ∂γ) / 2 ∧
      2 * (∫ x, (f x)^2 ∂γ) ≤ ∑ r, ∫ x, (D r x)^2 ∂γ := by
  let F := hf.toLp f
  let Z := fun r => (hD r).toLp (D r)
  let V := fun r => resolventComponent (Z r)
  have hF0 : gaussianCoeff F 0 = 0 := by
    simpa only [F, gaussianCoeff_toLp, hermiteEuclidean_zero, mul_one] using hmean
  have hZ0 (r) : gaussianCoeff (Z r) 0 = 0 := by
    rw [hcoef]
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_mul,
      gaussianCoeff_toLp, hermiteEuclidean_raise_zero, mul_comm] using hfirst r
  have hcross : (∑ r, inner ℝ (V r) (Z r)) = ‖F‖^2 := by
    exact (sum_resolvent_inner_eq F F Z Z hF0 hcoef hcoef).trans
      (real_inner_self_eq_norm_sq F)
  have hnorm : (∑ r, ‖V r‖^2) ≤ (1/2 : ℝ) * ‖F‖^2 := by
    have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
      resolvent_norm_sq_le (Z r) (hZ0 r))
    change (∑ r, ‖V r‖^2) ≤ ∑ r, (1/2 : ℝ) * inner ℝ (V r) (Z r) at hh
    simpa only [← Finset.mul_sum, hcross] using hh
  have hgap : 2 * ‖F‖^2 ≤ ∑ r, ‖Z r‖^2 := by
    have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
      resolvent_inner_le (Z r) (hZ0 r))
    rw [hcross, ← Finset.mul_sum] at hh
    linarith
  refine ⟨fun r x => V r x, fun r => Lp.memLp (V r), ?_, ?_, ?_, ?_⟩
  · intro z hz hzc
    have hzL := hz.continuous.memLp_of_hasCompactSupport hzc (p := 2) (μ := γ)
    have hzD := memLp_compact_coord_deriv hz hzc
    have hh := sum_resolvent_inner_eq F (hzL.toLp z) Z
      (fun r => (hzD r).toLp _) hF0 hcoef
      (fun r a => gaussianCoeff_deriv r (hz.differentiable (by simp)) hzL (hzD r) a)
    simpa only [F, V, coordDeriv, inner_toLp_real, inner_Lp_toLp_real] using hh.symm
  · simpa only [F, Z, norm_toLp_sq, inner_Lp_toLp_real] using hcross
  · rw [show ‖F‖^2 = ∫ x, (f x)^2 ∂γ from norm_toLp_sq hf] at hnorm
    simpa only [norm_Lp_sq, one_div_mul_eq_div] using hnorm
  · simpa only [F, Z, norm_toLp_sq] using hgap

/-- The mean of a weak derivative is the first Gaussian coefficient. -/
theorem derivative_mean {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ)
    (hcoef : ∀ r a, gaussianCoeff ((hD r).toLp (D r)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hf.toLp f) (raiseIndex a r))
    (r : Fin m) : (∫ x, D r x ∂γ) = firstCoeff f r := by
  simpa only [gaussianCoeff_toLp, hermiteEuclidean_zero, hermiteEuclidean_raise_zero,
    Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_mul, mul_one,
    firstCoeff, mul_comm] using hcoef r 0

/-- Removing the linear chaos preserves the weak derivative coefficient
identity and the difference between function energy and derivative energy. -/
theorem projection {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ)
    (hcoef : ∀ r a, gaussianCoeff ((hD r).toLp (D r)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hf.toLp f) (raiseIndex a r)) :
    let Y := secondRemainder f
    let G := fun r x => D r x - firstCoeff f r
    ∃ hY : MemLp Y 2 γ, ∃ hG : ∀ r, MemLp (G r) 2 γ,
      (∀ r a, gaussianCoeff ((hG r).toLp (G r)) a =
        Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hY.toLp Y) (raiseIndex a r)) ∧
      (∫ x, (f x)^2 ∂γ) - (∑ r, ∫ x, (D r x)^2 ∂γ) =
        (∫ x, (Y x)^2 ∂γ) - (∑ r, ∫ x, (G r x)^2 ∂γ) := by
  dsimp only
  let L := linearChaos (firstCoeff f)
  have hL : MemLp L 2 γ := memLp_linearChaos _
  have hY : MemLp (secondRemainder f) 2 γ := memLp_secondRemainder hf
  have hG (r) : MemLp (fun x => D r x - firstCoeff f r) 2 γ :=
    (hD r).sub (memLp_const _)
  refine ⟨hY, hG, ?_, ?_⟩
  · intro r a
    have hd (x : E) : fderiv ℝ L x (PiLp.single 2 r (1 : ℝ)) = firstCoeff f r :=
      coordDeriv_linearChaos _ r x
    have hLc := gaussianCoeff_deriv r ((contDiff_linearChaos (firstCoeff f)).differentiable
      (by simp)) hL
      (show MemLp (fun x => fderiv ℝ L x (PiLp.single 2 r (1 : ℝ))) 2 γ from by
        simpa only [hd] using
          (memLp_const (firstCoeff f r) (p := 2) (μ := γ))) a
    simp only [gaussianCoeff_toLp] at hLc
    change (∫ x, fderiv ℝ L x (PiLp.single 2 r (1 : ℝ)) * hermiteEuclidean a x ∂γ) =
      Real.sqrt (a r + 1 : ℝ) * ∫ x, L x * hermiteEuclidean (raiseIndex a r) x ∂γ at hLc
    simp only [hd] at hLc
    have hfc := hcoef r a
    simp only [gaussianCoeff_toLp] at hfc ⊢
    change (∫ x, (D r x - firstCoeff f r) * hermiteEuclidean a x ∂γ) =
      Real.sqrt (a r + 1 : ℝ) *
        ∫ x, (f x - L x) * hermiteEuclidean (raiseIndex a r) x ∂γ
    simp only [sub_mul]
    erw [integral_sub ((hD r).integrable_mul (memLp_hermiteEuclidean a))
      ((memLp_hermiteEuclidean a).integrable (by norm_num) |>.const_mul _),
      integral_sub (hf.integrable_mul (memLp_hermiteEuclidean (raiseIndex a r)))
        (hL.integrable_mul (memLp_hermiteEuclidean (raiseIndex a r)))]
    simp only [Pi.mul_apply] at hLc hfc ⊢
    linarith
  · have hsq (r) : (∫ x, (D r x - firstCoeff f r)^2 ∂γ) =
        (∫ x, (D r x)^2 ∂γ) - (firstCoeff f r)^2 := by
      rw [integral_sub_square (hD r) (memLp_const _), integral_mul_const,
        derivative_mean hf hD hcoef]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [integral_secondRemainder_sq hf]
    simp_rw [hsq, Finset.sum_sub_distrib]
    ring

end Submission.Obl.Root.WeakChaosScalar
