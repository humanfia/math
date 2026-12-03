import Submission.Obl.k4_profile_adapted_degree_reduction.BranchLines
import Submission.Obl.k4_profile_adapted_degree_reduction.ConicCover

/-!
# Shared definitions of the steep-sheet (conic) part of the broad engine

* `qformPoly M zc`: the quadratic polynomial `z ↦ (z - zc)ᵀ M (z - zc)`.
* `cubicJet d p`: the third directional derivative `D³p[d,d,d]` as a polynomial.
* `shearB`, `shearG`: the hidden equation `a w² + b w + g = 0` after the 4D shear
  `w = w̃ + ℓ(z)`, with `ℓ` affine.
* `hiddenLift`: a base polynomial viewed in the four native variables.
* `slopeTest`: the steep-sheet test
  `P_new = r - T₂ - H L - λ₀ H² - c₀`, where `H := (w - L'')/S₀`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-- The quadratic polynomial `z ↦ (z - zc)ᵀ M (z - zc)`. -/
def qformPoly (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C (M a b) * (X a - C (zc a)) * (X b - C (zc b))

theorem eval_qformPoly (M : Matrix (Fin 3) (Fin 3) ℝ) (zc z : Fin 3 → ℝ) :
    eval z (qformPoly M zc) = ∑ a : Fin 3, ∑ b : Fin 3, M a b * (z a - zc a) * (z b - zc b) := by
  simp [qformPoly, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]

/-- The third directional derivative `D³p[d,d,d]`. -/
def cubicJet (d : Fin 3 → ℝ) (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  Dd d (Dd d (Dd d p))

/-- The hidden-linear coefficient after the shear `w = w̃ + ℓ`. -/
def shearB (a : ℝ) (b ℓ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  b + C (2 * a) * ℓ

/-- The hidden-constant coefficient after the shear `w = w̃ + ℓ`. -/
def shearG (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  g + b * ℓ + C a * ℓ ^ 2

theorem shear_equation (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    a * w ^ 2 + eval z (shearB a b ℓ) * w + eval z (shearG a b g ℓ) =
      a * (w + eval z ℓ) ^ 2 + eval z b * (w + eval z ℓ) + eval z g := by
  simp only [shearB, shearG, eval_add, eval_mul, eval_C, eval_pow]
  ring

theorem disc_shear (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) :
    disc a (shearB a b ℓ) (shearG a b g ℓ) = disc a b g := by
  simp only [disc, shearB, shearG]
  have h4 : (C (4 * a) : MvPolynomial (Fin 3) ℝ) = 4 * C a := by
    rw [C_mul, map_ofNat C]
  have h2 : (C (2 * a) : MvPolynomial (Fin 3) ℝ) = 2 * C a := by
    rw [C_mul, map_ofNat C]
  rw [h4, h2]
  ring

/-- A base polynomial viewed in the four native variables (the hidden one last). -/
def hiddenLift (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 4) ℝ :=
  rename Fin.castSucc P

theorem eval_hiddenLift (P : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (hiddenLift P) = eval z P := by
  simp [hiddenLift, eval_rename, Function.comp_def]

/-- The normalized hidden height `H = (w - L'')/S₀`. -/
def heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ) : MvPolynomial (Fin 4) ℝ :=
  C S₀⁻¹ * (X (Fin.last 3) - hiddenLift L'')

/-- **The steep-sheet test** `P_new = r - T₂ - H L - λ₀ H² - c₀`. -/
def slopeTest (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) : MvPolynomial (Fin 4) ℝ :=
  r - hiddenLift T₂ - heightPoly L'' S₀ * hiddenLift L - C lam₀ * heightPoly L'' S₀ ^ 2 - C c₀

theorem eval_heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (heightPoly L'' S₀) = (w - eval z L'') / S₀ := by
  simp only [heightPoly, eval_mul, eval_C, eval_sub, eval_X, Fin.snoc_last, eval_hiddenLift]
  ring

theorem eval_slopeTest (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀) =
      eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z T₂ - (w - eval z L'') / S₀ * eval z L -
        lam₀ * ((w - eval z L'') / S₀) ^ 2 - c₀ := by
  simp only [slopeTest, eval_sub, eval_mul, eval_C, eval_pow, eval_hiddenLift, eval_heightPoly]

/-- The quadratic test built from its hidden coefficients. -/
def quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 4) ℝ :=
  C a * X (Fin.last 3) ^ 2 + hiddenLift b * X (Fin.last 3) + hiddenLift Q₀

/-- The hidden residual along a 4D line `t ↦ (z₀ + t d, x₀ + t x₁)`. -/
def lineResidual (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (z₀ d : Fin 3 → ℝ) (x₀ x₁ t : ℝ) : ℝ :=
  a * (x₀ + t * x₁) ^ 2 + eval (fun i => z₀ i + t * d i) b * (x₀ + t * x₁) +
    eval (fun i => z₀ i + t * d i) g

/-- The hidden derivative along the line. -/
def lineSlope (a : ℝ) (b : MvPolynomial (Fin 3) ℝ) (z₀ d : Fin 3 → ℝ) (x₀ x₁ t : ℝ) : ℝ :=
  2 * a * (x₀ + t * x₁) + eval (fun i => z₀ i + t * d i) b

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
