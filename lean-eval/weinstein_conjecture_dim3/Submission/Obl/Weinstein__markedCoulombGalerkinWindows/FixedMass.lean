-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedMass.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FixedMass.lean.
import Mathlib

/-! A small scalar spinor mass separates finitely many fixed Hessians from zero. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace FixedMass

open Function Module Set Filter
open scoped Topology ContDiff

variable {c : ℕ}

abbrev Spin (c : ℕ) := Fin c → ℂ

private def reCoord (j : Fin c) : Spin c →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj j)

private def imCoord (j : Fin c) : Spin c →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj j)

/-- The real Euclidean bilinear form on the finite spinor coordinates.
The ambient norm used by the frozen representation is the supremum norm. -/
def dot (c : ℕ) : Spin c →L[ℝ] (Spin c →L[ℝ] ℝ) := ∑ j : Fin c,
  ((reCoord j).smulRight (reCoord j) + (imCoord j).smulRight (imCoord j))

theorem dot_apply (z w : Spin c) :
    dot c z w = ∑ j, ((z j).re * (w j).re + (z j).im * (w j).im) := by
  simp [dot,reCoord,imCoord]

theorem dot_comm (z w : Spin c) : dot c z w = dot c w z := by
  simp only [dot_apply,mul_comm]

theorem dot_diag (z : Spin c) : dot c z z = ∑ j, Complex.normSq (z j) := by
  simp [dot_apply,Complex.normSq_apply]

theorem dot_injective : Injective (dot c) := by
  apply (dot c).toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hz : ∑ j, Complex.normSq (v j) = 0 := (dot_diag v).symm.trans
    (congrArg (fun l : Spin c →L[ℝ] ℝ => l v) hv)
  funext i
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).mp hz i
      (Finset.mem_univ _))

def mass (z : Spin c) := (1/2 : ℝ) * dot c z z

theorem smooth_mass : ContDiff ℝ ∞ (@mass c) :=
  contDiff_const.mul ((dot c).contDiff.clm_apply contDiff_id)

theorem mass_rotate (a : ℂ) (ha : ‖a‖ = 1) (v : Spin c) : mass (a • v) = mass v := by
  simp [mass,dot_diag,Complex.normSq_eq_norm_sq,ha]

theorem mass_derivative (z : Spin c) : HasFDerivAt mass (dot c z) z := by
  have h := ((dot c).hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_smul (1/2 : ℝ)
  have heq : (1/2 : ℝ) • ((dot c z).comp (ContinuousLinearMap.id ℝ (Spin c)) + (dot c).flip z) =
      dot c z := by
    apply ContinuousLinearMap.ext
    intro w
    change (1/2 : ℝ) * (dot c z w + dot c w z) = dot c z w
    rw [dot_comm w z]
    ring
  exact heq ▸ h

theorem hessian_mass (z : Spin c) :
    fderiv ℝ (fderiv ℝ mass) z = dot c := by
  rw [show fderiv ℝ (@mass c) = dot c from funext (fun x => (mass_derivative x).fderiv),
    (dot c).fderiv]

theorem dot_surjective : Surjective (dot c) := by
  let e := (LinearMap.toContinuousLinearMap : (Spin c →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Spin c →L[ℝ] ℝ))
  have hd : finrank ℝ (Spin c) = finrank ℝ (Spin c →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans e.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := (dot c).toLinearMap)).mp
    dot_injective

/-- A common positive shift of arbitrarily small size regularizes all the
given (possibly singular) real bilinear forms on the finite spinor space. -/
theorem exists_shift {Q : Type*} [Finite Q] (T : Q → Spin c →L[ℝ] Spin c →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0:ℝ) ε, ∀ q, Injective (T q + δ • dot c) := by
  let J := LinearEquiv.ofBijective (dot c).toLinearMap ⟨dot_injective,dot_surjective⟩
  let A (q : Q) : End ℝ (Spin c) := -(J.symm.toLinearMap.comp (T q).toLinearMap)
  have hfin : (⋃ q, {r | (A q).HasEigenvalue r}).Finite :=
    finite_iUnion (fun q => (A q).finite_hasEigenvalue)
  obtain ⟨δ,hδε,hgood⟩ := (Ioo_infinite hε).exists_notMem_finite hfin
  refine ⟨δ,hδε,fun q => ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hn
  apply hgood
  refine mem_iUnion.mpr ⟨q, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_⟩
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
  apply J.injective
  change J (-(J.symm (T q v))) = J (δ • v)
  rw [map_neg, J.apply_symm_apply, map_smul]
  exact neg_eq_of_add_eq_zero_right hv

end FixedMass
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
