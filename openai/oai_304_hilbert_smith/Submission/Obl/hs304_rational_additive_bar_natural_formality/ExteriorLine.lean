import Submission.Obl.hs304_rational_additive_bar_natural_formality.RankInduction

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The exterior powers of the rational line, placed in their own degrees. -/
def rationalExteriorLine : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (⋀[ℚ]^n ℚ))
    (fun _ => 0) (fun _ => by simp)

/-- The standard exterior model of the line discharges all dimension inputs
in the finite-rank induction. -/
theorem finiteRankHomology_of_exterior_line_formality
    (f : rationalNerveChains ℚ ⟶ rationalExteriorLine) [QuasiIso f] :
    ∀ d, HasBinomialHomology (nerve (SingleObj (Multiplicative (Fin d → ℚ)))) d := by
  let : ∀ n, Module.Finite ℚ (rationalExteriorLine.X n) := by
    intro n
    change Module.Finite ℚ (⋀[ℚ]^n ℚ)
    infer_instance
  exact finiteRankHomology_of_line_formality rationalExteriorLine f
    (by intro i j; simp [rationalExteriorLine, ChainComplex.of.d])
    (by intro n; simp [rationalExteriorLine, exteriorPower.finrank_eq])

/-- The finite-rank dimension formula holds in arbitrary linear coordinates. -/
theorem finiteDimensionalHomology_of_exterior_line_formality
    (f : rationalNerveChains ℚ ⟶ rationalExteriorLine) [QuasiIso f]
    (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (q : ℕ) :
    Module.Finite ℚ ((rationalNerveChains V).homology q) ∧
      Module.finrank ℚ ((rationalNerveChains V).homology q) = (Module.finrank ℚ V).choose q := by
  let e := (Module.finBasis ℚ V).equivFun
  let E : (rationalNerveChains V).homology q ≃ₗ[ℚ]
      (rationalNerveChains (Fin (Module.finrank ℚ V) → ℚ)).homology q :=
    rationalNerveHomologyCongr e q
  have h := finiteRankHomology_of_exterior_line_formality f (Module.finrank ℚ V) q
  let : Module.Finite ℚ ((rationalNerveChains (Fin (Module.finrank ℚ V) → ℚ)).homology q) := h.1
  exact ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans h.2⟩

end Submission.Obl.hs304_rational_additive_bar_natural_formality
