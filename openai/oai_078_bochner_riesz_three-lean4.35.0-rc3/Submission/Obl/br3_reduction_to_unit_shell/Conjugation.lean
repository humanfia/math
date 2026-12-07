import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The two signs of a unit shell estimate

Conjugation preserves support, all derivative norms, and the `L³` norm.
-/

open MeasureTheory

namespace Submission.Obl.br3_reduction_to_unit_shell

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The positive oscillatory unit shell operator in the frozen hypothesis. -/
noncomputable def unitShell (lam : ℝ) (a f : R3 → ℂ) (z : R3) : ℂ :=
  ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) *
    a (z - y) * f y

/-- The same unit shell operator with the negative phase. -/
noncomputable def negativeUnitShell (lam : ℝ) (a f : R3 → ℂ) (z : R3) : ℂ :=
  ∫ y, Complex.exp (-(2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ))) *
    a (z - y) * f y

/-- A unit shell estimate with fixed loss, derivative bounds, and constant. -/
def UnitShellBound (ν : ℝ) (M : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ lam : ℝ, 2 ≤ lam → ∀ a : R3 → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
    tsupport a ⊆ {z : R3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} →
    (∀ (k : ℕ) (z : R3), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
    ∀ f : R3 → ℂ, MemLp f 3 volume →
      eLpNorm (unitShell lam a f) 3 volume ≤
        ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm f 3 volume

/-- Conjugation interchanges the two phases, including for nonintegrable functions. -/
theorem negativeUnitShell_eq_conj (lam : ℝ) (a f : R3 → ℂ) (z : R3) :
    negativeUnitShell lam a f z =
      starRingEnd ℂ (unitShell lam (fun x => starRingEnd ℂ (a x))
        (fun x => starRingEnd ℂ (f x)) z) := by
  rw [negativeUnitShell, unitShell, ← integral_conj]
  congr 1
  funext y
  rw [map_mul, map_mul, ← Complex.exp_conj]
  simp [map_ofNat]

/-- A bound for the positive phase gives the same bound for the negative phase. -/
theorem UnitShellBound.negative {ν : ℝ} {M : ℕ → ℝ} {C : ℝ}
    (h : UnitShellBound ν M C) {lam : ℝ} (hlam : 2 ≤ lam)
    {a : R3 → ℂ} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hsupp : tsupport a ⊆ {z : R3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hderiv : ∀ (k : ℕ) (z : R3), ‖iteratedFDeriv ℝ k a z‖ ≤ M k)
    {f : R3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (negativeUnitShell lam a f) 3 volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm f 3 volume := by
  have hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => starRingEnd ℂ (a x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp ha
  have hsc : tsupport (fun x => starRingEnd ℂ (a x)) ⊆
      {z : R3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    (tsupport_comp_subset (map_zero (starRingEnd ℂ)) a).trans hsupp
  have hdc : ∀ (k : ℕ) (z : R3),
      ‖iteratedFDeriv ℝ k (fun x => starRingEnd ℂ (a x)) z‖ ≤ M k := by
    intro k z
    rw [show (fun x => starRingEnd ℂ (a x)) = Complex.conjLIE ∘ a from rfl,
      Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hderiv k z
  have hfc : MemLp (fun x => starRingEnd ℂ (f x)) 3 volume := hf.star
  have hest := h lam hlam _ hac hsc hdc _ hfc
  have heq : negativeUnitShell lam a f = fun z =>
      starRingEnd ℂ (unitShell lam (fun x => starRingEnd ℂ (a x))
        (fun x => starRingEnd ℂ (f x)) z) := funext (negativeUnitShell_eq_conj lam a f)
  have hnorm (g : R3 → ℂ) :
      eLpNorm (fun x => starRingEnd ℂ (g x)) 3 volume = eLpNorm g 3 volume :=
    show eLpNorm (star g) 3 volume = eLpNorm g 3 volume from eLpNorm_star
  rw [heq, hnorm]
  simpa only [hnorm] using hest

end Submission.Obl.br3_reduction_to_unit_shell
