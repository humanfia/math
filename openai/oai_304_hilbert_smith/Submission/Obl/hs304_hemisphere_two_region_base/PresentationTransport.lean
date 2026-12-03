-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/PresentationTransport.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/PresentationTransport.lean.
import Submission.Lib.HS304CharacterLattice

set_option autoImplicit false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304CharacterLattice Submission.Lib.HS304FiniteAlgebra

noncomputable section

universe u

section Groups

variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']

/-- Change both native presentations of a homomorphism. -/
def transportHom (a : A ≃+ A') (b : B ≃+ B') (f : A →+ B) : A' →+ B' :=
  b.toAddMonoidHom.comp (f.comp a.symm.toAddMonoidHom)

@[simp] theorem transportHom_apply (a : A ≃+ A') (b : B ≃+ B')
    (f : A →+ B) (x : A') : transportHom a b f x = b (f (a.symm x)) := rfl

/-- Changing integral presentations preserves the same kernel and cokernel
bound, with no extra factor in the exponent. -/
theorem transportHom_bound (a : A ≃+ A') (b : B ≃+ B') (f : A →+ B)
    (q : ℕ) (h : HasExponentBound f q) : HasExponentBound (transportHom a b f) q := by
  constructor
  · intro x hx
    have hfx : f (a.symm x) = 0 := b.injective (by simpa using hx)
    simpa using congrArg a (h.1 _ hfx)
  · intro y
    obtain ⟨x, hx⟩ := h.2 (b.symm y)
    exact ⟨a x, by simp [hx]⟩

/-- The actual image-kernel equality transports through the three
presentation equivalences. -/
theorem transportHom_exact (a : A ≃+ A') (b : B ≃+ B') (c : C ≃+ C')
    (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) :
    Function.Exact (transportHom a b f) (transportHom b c g) := by
  intro y
  constructor
  · intro hy
    have hgy : g (b.symm y) = 0 := c.injective (by simpa using hy)
    obtain ⟨x, hx⟩ := (h (b.symm y)).mp hgy
    exact ⟨a x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    simp [h.apply_apply_eq_zero]

end Groups

/-- A change of integral presentations that commutes with the fixed
comparison map. -/
structure ComparisonEquiv (c d : Comparison.{u}) where
  sourceEquiv : c.source ≃+ d.source
  targetEquiv : c.target ≃+ d.target
  comm : ∀ x, d.map (sourceEquiv x) = targetEquiv (c.map x)

namespace ComparisonEquiv

variable {c d : Comparison.{u}}

theorem inv_comm (e : ComparisonEquiv c d) (x : d.source) :
    e.targetEquiv.symm (d.map x) = c.map (e.sourceEquiv.symm x) := by
  apply e.targetEquiv.injective
  simpa using e.comm (e.sourceEquiv.symm x)

/-- Bounds belong to the comparison, independently of its presentation. -/
theorem bound (e : ComparisonEquiv c d) (q : ℕ) (h : HasExponentBound c.map q) :
    HasExponentBound d.map q := by
  have heq : transportHom e.sourceEquiv e.targetEquiv c.map = d.map := by
    ext x
    symm
    simpa using e.comm (e.sourceEquiv.symm x)
  rw [← heq]
  exact transportHom_bound _ _ _ _ h

end ComparisonEquiv

section Diagrams

variable {c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅ : Comparison.{u}}

/-- Change all ten group presentations in a natural exact localization
diagram, retaining every arrow and its three exact positions. -/
def transportFiveTerm
    (e₁ : ComparisonEquiv c₁ d₁) (e₂ : ComparisonEquiv c₂ d₂)
    (e₃ : ComparisonEquiv c₃ d₃) (e₄ : ComparisonEquiv c₄ d₄)
    (e₅ : ComparisonEquiv c₅ d₅) (D : FiveTerm c₁ c₂ c₃ c₄ c₅) :
    FiveTerm d₁ d₂ d₃ d₄ d₅ where
  a₁ := transportHom e₁.sourceEquiv e₂.sourceEquiv D.a₁
  a₂ := transportHom e₂.sourceEquiv e₃.sourceEquiv D.a₂
  a₃ := transportHom e₃.sourceEquiv e₄.sourceEquiv D.a₃
  a₄ := transportHom e₄.sourceEquiv e₅.sourceEquiv D.a₄
  b₁ := transportHom e₁.targetEquiv e₂.targetEquiv D.b₁
  b₂ := transportHom e₂.targetEquiv e₃.targetEquiv D.b₂
  b₃ := transportHom e₃.targetEquiv e₄.targetEquiv D.b₃
  b₄ := transportHom e₄.targetEquiv e₅.targetEquiv D.b₄
  comm₁ x := by simp only [transportHom_apply, e₁.inv_comm, D.comm₁, e₂.comm]
  comm₂ x := by simp only [transportHom_apply, e₂.inv_comm, D.comm₂, e₃.comm]
  comm₃ x := by simp only [transportHom_apply, e₃.inv_comm, D.comm₃, e₄.comm]
  comm₄ x := by simp only [transportHom_apply, e₄.inv_comm, D.comm₄, e₅.comm]
  exactA₁ := transportHom_exact _ _ _ _ _ D.exactA₁
  exactA₂ := transportHom_exact _ _ _ _ _ D.exactA₂
  exactA₃ := transportHom_exact _ _ _ _ _ D.exactA₃
  exactB₁ := transportHom_exact _ _ _ _ _ D.exactB₁
  exactB₂ := transportHom_exact _ _ _ _ _ D.exactB₂
  exactB₃ := transportHom_exact _ _ _ _ _ D.exactB₃

/-- Presentation changes preserve the two exact exponent-two bounds of a
native dense square. -/
def transportDenseSquare (e₁ : ComparisonEquiv c₁ d₁) (e₂ : ComparisonEquiv c₂ d₂)
    (D : DenseSquare c₁ c₂) : DenseSquare d₁ d₂ where
  sourceMap := transportHom e₁.sourceEquiv e₂.sourceEquiv D.sourceMap
  targetMap := transportHom e₁.targetEquiv e₂.targetEquiv D.targetMap
  comm x := by simp only [transportHom_apply, e₁.inv_comm, ← D.comm, e₂.comm]
  sourceBound := transportHom_bound _ _ _ _ D.sourceBound
  targetBound := transportHom_bound _ _ _ _ D.targetBound

end Diagrams

end
end Submission.Obl.hs304_hemisphere_two_region_base
