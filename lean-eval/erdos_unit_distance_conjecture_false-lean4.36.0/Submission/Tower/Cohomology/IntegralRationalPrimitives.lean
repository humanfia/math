import Submission.Tower.Cohomology.ProfiniteRationalAcyclicity
import Submission.Tower.Cohomology.IntegralCoefficientSequence
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Rational primitives in the integral cochain model

This file connects the product-coordinate averaging theorems to the exact
`Fin n -> G` integral cochains used by `IntegralCoefficientSequence`.
In degrees two and three, every integral cocycle becomes the coboundary of a
locally constant rational cochain.
-/

set_option linter.unusedSectionVars false

namespace Submission.Tower.IntegralRationalPrimitives

open IntegralCoefficientSequence
open ProfiniteRationalAcyclicity

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Regard an integral two-cochain in `Fin` coordinates as a function on a
product. -/
def toProd2 (f : IntegralCochain G 2) : C(G × G, ℤ) :=
  f.comp ⟨(Homeomorph.finTwoArrow (X := G)).symm,
    (Homeomorph.finTwoArrow (X := G)).symm.continuous⟩

@[simp]
theorem toProd2_apply (f : IntegralCochain G 2) (g h : G) :
    toProd2 G f (g, h) = f ![g, h] := rfl

/-- Regard an integral three-cochain in `Fin` coordinates as a function on a
triple product. -/
def toProd3 (f : IntegralCochain G 3) : C(G × G × G, ℤ) :=
  f.comp
    { toFun := fun ghk => ![ghk.1, ghk.2.1, ghk.2.2]
      continuous_toFun := by
        fun_prop }

@[simp]
theorem toProd3_apply (f : IntegralCochain G 3) (g h k : G) :
    toProd3 G f (g, h, k) = f ![g, h, k] := rfl

/-- The equation `integralD f = 0` in degree two is exactly the usual
product-coordinate cocycle equation. -/
theorem isIntegralCocycle2_of_integralD_eq_zero
    (f : IntegralCochain G 2) (hf : integralD G 2 f = 0) :
    IsIntegralCocycle2 G (toProd2 G f) := by
  intro g h k
  have hv := DFunLike.congr_fun hf ![g, h, k]
  change integralD G 2 f ![g, h, k] = 0 at hv
  have hshift : (fun i => ![g, h, k] i.succ) = ![h, k] := by
    funext i
    fin_cases i <;> rfl
  have hzero : Fin.contractNth 0 (· * ·) ![g, h, k] = ![g * h, k] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have hone : Fin.contractNth 1 (· * ·) ![g, h, k] = ![g, h * k] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
  have htwo : Fin.contractNth 2 (· * ·) ![g, h, k] = ![g, h] := by
    funext i
    fin_cases i <;>
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)] <;> rfl
  rw [integralD_apply, integralDAux.toFun, Fin.sum_univ_three,
    hshift, hzero, hone, htwo] at hv
  simp at hv
  simpa only [toProd2_apply, sub_eq_add_neg, add_assoc] using hv

/-- The equation `integralD f = 0` in degree three is exactly the usual
product-coordinate cocycle equation. -/
theorem isIntegralCocycle3_of_integralD_eq_zero
    (f : IntegralCochain G 3) (hf : integralD G 3 f = 0) :
    IsIntegralCocycle3 G (toProd3 G f) := by
  intro g h k l
  have hv := DFunLike.congr_fun hf ![g, h, k, l]
  change integralD G 3 f ![g, h, k, l] = 0 at hv
  have hshift : (fun i => ![g, h, k, l] i.succ) = ![h, k, l] := by
    funext i
    fin_cases i <;> rfl
  have hzero :
      Fin.contractNth 0 (· * ·) ![g, h, k, l] = ![g * h, k, l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have hone :
      Fin.contractNth 1 (· * ·) ![g, h, k, l] = ![g, h * k, l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have htwo :
      Fin.contractNth 2 (· * ·) ![g, h, k, l] = ![g, h, k * l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
  have hthree :
      Fin.contractNth 3 (· * ·) ![g, h, k, l] = ![g, h, k] := by
    funext i
    fin_cases i <;>
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)] <;> rfl
  rw [integralD_apply, integralDAux.toFun, Fin.sum_univ_four,
    hshift, hzero, hone, htwo, hthree] at hv
  simp at hv
  simpa only [toProd3_apply, sub_eq_add_neg, add_assoc] using hv

section Profinite

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A degree-two integral cocycle has a locally constant rational
one-cochain primitive. -/
theorem exists_rational_primitive1_of_integralD_eq_zero
    (f : IntegralCochain G 2) (hf : integralD G 2 f = 0) :
    ∃ b : C(G, ℚ), IsLocallyConstant b ∧ ∀ g h : G,
      (f ![g, h] : ℚ) = b h - b (g * h) + b g := by
  simpa only [toProd2_apply] using
    exists_rational_primitive1 G (toProd2 G f)
      (isIntegralCocycle2_of_integralD_eq_zero G f hf)

/-- A degree-three integral cocycle has a locally constant rational
two-cochain primitive. -/
theorem exists_rational_primitive2_of_integralD_eq_zero
    (f : IntegralCochain G 3) (hf : integralD G 3 f = 0) :
    ∃ b : C(G × G, ℚ), IsLocallyConstant b ∧ ∀ g h k : G,
      (f ![g, h, k] : ℚ) =
        b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) := by
  simpa only [toProd3_apply] using
    exists_rational_primitive2 G (toProd3 G f)
      (isIntegralCocycle3_of_integralD_eq_zero G f hf)

end Profinite

end Submission.Tower.IntegralRationalPrimitives
