-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/CommonColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section

variable {Ω A B : Type*} {P Q : Ω → Prop}

/-- Two labels on either side of a matrix entry describe the same
port coloring precisely on the intersection of their allowed colorings. -/
def commonColorEquiv (a : A ≃ Subtype P) (b : B ≃ Subtype Q) :
    {p : A × B // (a p.1).val = (b p.2).val} ≃ {u : Ω // P u ∧ Q u} where
  toFun p := ⟨(a p.val.1).val,(a p.val.1).property,p.property ▸ (b p.val.2).property⟩
  invFun u := ⟨(a.symm ⟨u.val,u.property.1⟩, b.symm ⟨u.val,u.property.2⟩),by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact a.symm_apply_apply _
    · apply b.injective
      apply Subtype.ext
      simpa using p.property
  right_inv u := by simp

theorem sum_common_colors [Fintype A] [Fintype B] [Fintype Ω] [DecidableEq Ω]
    [DecidablePred (fun u => P u ∧ Q u)]
    (a : A ≃ Subtype P) (b : B ≃ Subtype Q) (v : A → B → ℂ) :
    (∑ s, ∑ t, if (a s).val = (b t).val then v s t else 0) =
      ∑ u : {u : Ω // P u ∧ Q u}, v (a.symm ⟨u.val,u.property.1⟩) (b.symm ⟨u.val,u.property.2⟩) := by
  let R (p : A × B) := (a p.1).val = (b p.2).val
  let f (p : A × B) := v p.1 p.2
  calc
    _ = ∑ p : A × B, if R p then f p else 0 := (Fintype.sum_prod_type' _).symm
    _ = ∑ p : Subtype R, f p.val := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      simp [R]
    _ = _ := (commonColorEquiv a b).symm.sum_comp (fun p => f p.val) |>.symm

/-- Fourier conjugation of a map diagonal in the common boundary colors
is a single sum over those colors. -/
theorem common_fourier {I O : Type*} [Fintype I] [Fintype O] [Fintype Ω]
    [DecidableEq I] [DecidableEq O] [DecidableEq Ω] [DecidablePred (fun u => Q u ∧ P u)]
    (ia : (I → Bool) ≃ Subtype P) (oa : (O → Bool) ≃ Subtype Q)
    (weight : Ω → ℂ) (y : O → Bool) (x : I → Bool) :
    (Fourier.basis O * (Matrix.of (fun c d => if (oa c).val = (ia d).val then weight (oa c).val else 0)) *
      Fourier.dual I) y x =
      ∑ u : {u : Ω // Q u ∧ P u},
        tensorCoeff (oa.symm ⟨u.val,u.property.1⟩) y * weight u.val *
        dualTensorCoeff (ia.symm ⟨u.val,u.property.2⟩) x := by
  simp only [Matrix.mul_apply, Fourier.basis, Fourier.dual, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]
  rw [sum_common_colors oa ia]
  simp

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
