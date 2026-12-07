/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
The period pair and Eisenstein-series comparison are adapted from
LeanPool.Chudnovsky, Basic.lean and Fourier.lean.
-/
import Submission.Lib.PrimeModularPolynomial
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open Complex ModularForm EisensteinSeries UpperHalfPlane
open Submission.Lib.PrimeModularPolynomial
open scoped Real
noncomputable section
/-- The period pair `(1, τ)` generating the lattice `L_τ = ℤ + ℤτ` for `τ` in the upper
half-plane. -/
def upperPeriodPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := (LinearIndependent.pair_iff' one_ne_zero).mpr fun a ha ↦ by
    have h := congrArg Complex.im ha
    simp only [Complex.smul_im, Complex.one_im, smul_zero, coe_im] at h
    exact τ.im_pos.ne' h.symm
lemma upperPeriodPair_ω₁ (τ : ℍ) : (upperPeriodPair τ).ω₁ = 1 := rfl
lemma upperPeriodPair_ω₂ (τ : ℍ) : (upperPeriodPair τ).ω₂ = τ := rfl
/-- Reindexing equivalence `ℤ × ℤ ≃ (Fin 2 → ℤ)`, `(m, n) ↦ ![n, m]`, used to match the
lattice sum defining `PeriodPair.G` with Mathlib's `eisSummand` summation over `Fin 2 → ℤ`. -/
private def pairArrowEquiv : ℤ × ℤ ≃ (Fin 2 → ℤ) :=
  (Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm
private lemma pairArrowEquiv_apply (x : ℤ × ℤ) : pairArrowEquiv x = ![x.2, x.1] := rfl
/-- `ζ(k) = 1` bridge: the lattice Eisenstein series `G k` of `L_τ` equals
`ζ(k)·eisensteinSeries` for `k ≥ 3`. -/
private lemma G_upperPeriodPair_eq (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (upperPeriodPair τ).G k = riemannZeta k * eisensteinSeries (N := 1) 0 k τ := by
  rw [← tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ, PeriodPair.G,
    ← ((upperPeriodPair τ).latticeEquivProd.symm.toEquiv).tsum_eq
        (fun l : (upperPeriodPair τ).lattice => ((l : ℂ) ^ k)⁻¹),
    ← pairArrowEquiv.tsum_eq (fun v => eisSummand (k : ℤ) v τ)]
  refine tsum_congr fun x => ?_
  have hbase : (((upperPeriodPair τ).latticeEquivProd.symm.toEquiv x : (upperPeriodPair τ).lattice) : ℂ)
      = (x.1 : ℂ) + (x.2 : ℂ) * (τ : ℂ) := by
    have h := (upperPeriodPair τ).latticeEquiv_symm_apply x
    change (((upperPeriodPair τ).latticeEquivProd.symm x : (upperPeriodPair τ).lattice) : ℂ) = _
    simpa [upperPeriodPair] using h
  rw [hbase, eisSummand, pairArrowEquiv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zpow_neg, zpow_natCast, add_comm]
/-- `eisensteinSeries 0 k = 2·E k` (the normalisation `E = (1/2)·eisensteinSeries`). -/
private lemma eisensteinSeries_eq_two_E (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    eisensteinSeries (N := 1) 0 k τ = 2 * (E hk) τ := by
  rw [show (E hk) τ = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k τ from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring
/-- `ζ(6) = π⁶/945`. -/
private lemma riemannZeta_six : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel] at h
  rw [h]; ring
/-- `g₂(L_τ) = (4/3)·π⁴·E₄(τ)` (paper Thm. `fouriertheorem`). -/
theorem g₂_upperPeriodPair (τ : ℍ) : (upperPeriodPair τ).g₂ = 4 / 3 * (π : ℂ) ^ 4 * E₄ τ := by
  rw [PeriodPair.g₂, G_upperPeriodPair_eq τ (by norm_num), eisensteinSeries_eq_two_E τ (by norm_num)]
  rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
  ring
/-- `g₃(L_τ) = (8/27)·π⁶·E₆(τ)` (paper Thm. `fouriertheorem`). -/
theorem g₃_upperPeriodPair (τ : ℍ) : (upperPeriodPair τ).g₃ = 8 / 27 * (π : ℂ) ^ 6 * E₆ τ := by
  rw [PeriodPair.g₃, G_upperPeriodPair_eq τ (by norm_num), eisensteinSeries_eq_two_E τ (by norm_num)]
  rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, riemannZeta_six]
  ring
/-- The algebraic curve corresponding to y=℘′/2 and x=℘ for a period pair. -/
def latticeModel (L : PeriodPair) : WeierstrassCurve ℂ := ⟨0, 0, 0, -L.g₂/4, -L.g₃/4⟩
theorem latticeModel_delta (L : PeriodPair) :
    (latticeModel L).Δ = L.g₂^3-27*L.g₃^2 := by
  simp [latticeModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
theorem latticeModel_c4 (L : PeriodPair) : (latticeModel L).c₄ = 12*L.g₂ := by
  simp [latticeModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring
theorem upperPeriodPair_delta (τ : ℍ) :
    (latticeModel (upperPeriodPair τ)).Δ =
      (2*(Real.pi : ℂ))^12/1728 * (E₄ τ^3 - E₆ τ^2) := by
  rw [latticeModel_delta, g₂_upperPeriodPair, g₃_upperPeriodPair]
  ring
theorem upperPeriodPair_elliptic (τ : ℍ) : (latticeModel (upperPeriodPair τ)).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, upperPeriodPair_delta]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hpi)) (by norm_num)) (E₄_cube_sub_E₆_sq_ne_zero τ)
theorem upperPeriodPair_j (τ : ℍ) [h : (latticeModel (upperPeriodPair τ)).IsElliptic] :
    (latticeModel (upperPeriodPair τ)).j = j τ := by
  have hd := E₄_cube_sub_E₆_sq_ne_zero τ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', latticeModel_c4,
    upperPeriodPair_delta, g₂_upperPeriodPair, j, Submission.Lib.PrimeModularPolynomial.J]
  field_simp
  ring
/-- Any complex elliptic Weierstrass equation is obtained by a change of variables
from a period-lattice equation, with the prescribed modular parameter. -/
theorem exists_latticeModel (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    ∃ (τ : ℍ) (C : WeierstrassCurve.VariableChange ℂ),
      j τ = E.j ∧ C • E = latticeModel (upperPeriodPair τ) := by
  obtain ⟨τ,hτ⟩ := j_surjective E.j
  let := upperPeriodPair_elliptic τ
  obtain ⟨C,hC⟩ := E.exists_variableChange_of_j_eq (E' := latticeModel (upperPeriodPair τ))
    (hτ.symm.trans (upperPeriodPair_j τ).symm)
  exact ⟨τ,C,hτ,hC⟩
end
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
