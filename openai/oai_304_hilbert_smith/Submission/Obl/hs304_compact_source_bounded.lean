import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_source_bounded.SourceBoundReduction
import Submission.Obl.hs304_compact_source_bounded.SectionDimension
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compact_source_bounded`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compact_source_bounded`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compact_source_bounded/`
belong to this obligation.

The categorical reduction (thick closure, derived direct image of an injective resolution,
local exactness, proper fibres) is `compact_source_bounded_of_sectionDimension`
(`SourceBoundReduction.lean`); its section-level premise is `coboundary_near_compact`
(`SectionDimension.lean`).
-/

namespace Submission.Obl.hs304_compact_source_bounded

open CategoryTheory TopologicalSpace Opposite

/-- The section-dimension premise of `compact_source_bounded_of_sectionDimension`, from
`coboundary_near_compact`. -/
theorem sectionDimension (N : ℕ) (Z : TopCat.{0}) (φ : Z → (Fin N → ℝ))
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (Submission.Lib.HS304SheafWitt.RealSheaf Z) ℤ)
    (hfl : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (I.X n))
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (p q : ℤ) (hpq : p + 1 = q) (hq : (N : ℤ) < q) : CompactPrimitives I p q := by
  intro U s hs C hC hCU
  have hcoc : IsCocycle I s := by
    intro q'
    by_cases h : q + 1 = q'
    · subst h
      exact hs
    · exact d_shape h s
  have hloc : ∀ p q : ℤ, p + 1 = q → 1 ≤ q → LocallyExactAt I p q := by
    intro p q hpq hq W s hs z hz
    exact cochain_local_lifting_of_exactAt I p q hpq (hex q (by omega)) W s (hs (q + 1)) z hz
  exact coboundary_near_compact φ hφ hinj hfl hloc C hC p q hpq hq U hCU s hcoc

end Submission.Obl.hs304_compact_source_bounded

theorem Submission.hs304_compact_source_bounded : ∀ (X : Submission.Lib.HS304SheafWitt.TestSpace) (A : Submission.Lib.HS304SheafWitt.TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r) :=
  Submission.Obl.hs304_compact_source_bounded.compact_source_bounded_of_sectionDimension
    Submission.Obl.hs304_compact_source_bounded.sectionDimension
