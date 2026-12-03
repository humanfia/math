-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/PointLocalization.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.ReducedLocalization

set_option autoImplicit false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304CharacterLattice

noncomputable section

universe u

namespace ComparisonEquiv

variable {a b c : Comparison.{u}}

/-- Reverse an integral change of comparison presentations. -/
def symm (e : ComparisonEquiv a b) : ComparisonEquiv b a where
  sourceEquiv := e.sourceEquiv.symm
  targetEquiv := e.targetEquiv.symm
  comm x := (e.inv_comm x).symm

/-- Compose integral presentation changes, retaining the actual comparison. -/
def trans (e : ComparisonEquiv a b) (f : ComparisonEquiv b c) : ComparisonEquiv a c where
  sourceEquiv := e.sourceEquiv.trans f.sourceEquiv
  targetEquiv := e.targetEquiv.trans f.targetEquiv
  comm x := (f.comm (e.sourceEquiv x)).trans (congrArg f.targetEquiv (e.comm x))

end ComparisonEquiv

variable (c : Comparison.{u}) {P Q₁ Q₂ : Type u}
    [AddCommGroup P] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (p : c.target →+ P) (i₁ : P →+ c.source) (i₂ : P →+ c.target)
    (q₁ : c.source →+ Q₁) (q₂ : c.target →+ Q₂) (f : Q₁ →+ Q₂)

/-- A geometric point section may project to an automorphism of the point
Witt group. Normalize it by that automorphism's inverse, on both native
presentations, without changing the actual quotient maps or augmentations. -/
def reducedLocalizationComparisonEquiv_of_pointComposite
    (pointComm : ∀ x, c.map (i₁ x) = i₂ x)
    (pointBijective : Function.Bijective (p.comp i₂))
    (exact₁ : Function.Exact i₁ q₁) (exact₂ : Function.Exact i₂ q₂)
    (surj₁ : Function.Surjective q₁) (surj₂ : Function.Surjective q₂)
    (comm : ∀ x, f (q₁ x) = q₂ (c.map x)) :
    ComparisonEquiv (reducedComparison c p)
      ⟨AddCommGrpCat.of Q₁, AddCommGrpCat.of Q₂, f⟩ := by
  let e := AddEquiv.ofBijective (p.comp i₂) pointBijective
  let s₁ := i₁.comp e.symm.toAddMonoidHom
  let s₂ := i₂.comp e.symm.toAddMonoidHom
  have split₁ : ∀ x, (p.comp c.map) (s₁ x) = x := by
    intro x
    change p (c.map (i₁ (e.symm x))) = x
    rw [pointComm]
    exact e.apply_symm_apply x
  have split₂ : ∀ x, p (s₂ x) = x := by
    intro x
    exact e.apply_symm_apply x
  have hex₁ : Function.Exact s₁ q₁ := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (exact₁ x).mp hx
      refine ⟨e a, ?_⟩
      change i₁ (e.symm (e a)) = x
      rw [e.symm_apply_apply]
      exact ha
    · rintro ⟨a, rfl⟩
      exact exact₁.apply_apply_eq_zero (e.symm a)
  have hex₂ : Function.Exact s₂ q₂ := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (exact₂ x).mp hx
      refine ⟨e a, ?_⟩
      change i₂ (e.symm (e a)) = x
      rw [e.symm_apply_apply]
      exact ha
    · rintro ⟨a, rfl⟩
      exact exact₂.apply_apply_eq_zero (e.symm a)
  exact reducedLocalizationComparisonEquiv c p s₁ s₂ q₁ q₂ f split₁ split₂
    hex₁ hex₂ surj₁ surj₂ comm

end
end Submission.Obl.hs304_hemisphere_two_region_base
