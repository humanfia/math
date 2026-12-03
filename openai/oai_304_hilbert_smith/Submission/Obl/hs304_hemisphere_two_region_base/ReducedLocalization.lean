-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/ReducedLocalization.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/ReducedLocalization.lean.
import Submission.Obl.hs304_hemisphere_two_region_base.ReducedComparison

set_option autoImplicit false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304CharacterLattice

noncomputable section

universe u

section SplitLocalization

variable {P B Q : Type u} [AddCommGroup P] [AddCommGroup B] [AddCommGroup Q]
    (i : P →+ B) (p : B →+ P) (q : B →+ Q)
    (split : ∀ x, p (i x) = x) (exact : Function.Exact i q)
    (surj : Function.Surjective q)

/-- An exact quotient by a split point summand is the reduced group.
Its underlying map remains the original localization map. -/
def splitLocalizationEquiv : p.ker ≃+ Q :=
  AddEquiv.ofBijective (q.comp p.ker.subtype) (by
    constructor
    · intro x y hxy
      have hq : q (x.val - y.val) = 0 := by
        change q x.val = q y.val at hxy
        rw [map_sub, hxy, sub_self]
      obtain ⟨a, ha⟩ := (exact (x.val - y.val)).mp hq
      have hp : p (x.val - y.val) = 0 := by
        rw [map_sub, x.property, y.property, sub_self]
      have hazero : a = 0 := by
        rw [← split a, ha, hp]
      apply Subtype.ext
      apply sub_eq_zero.mp
      rw [← ha, hazero, map_zero]
    · intro z
      obtain ⟨b, hb⟩ := surj z
      refine ⟨⟨b - i (p b), ?_⟩, ?_⟩
      · change p (b - i (p b)) = 0
        rw [map_sub, split, sub_self]
      · change q (b - i (p b)) = z
        rw [map_sub, exact.apply_apply_eq_zero, sub_zero, hb])

theorem splitLocalizationEquiv_apply (x : p.ker) :
    splitLocalizationEquiv i p q split exact surj x = q x.val := rfl

end SplitLocalization

section Boundary

variable {A B Q K L : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q] [AddCommGroup K] [AddCommGroup L]
    (i : A →+ B) (q : B →+ Q) (boundary : Q →+ K) (next : K →+ L)
    (surj : Function.Surjective i) (exactB : Function.Exact i q)
    (exactQ : Function.Exact q boundary) (exactK : Function.Exact boundary next)

/-- When the preceding point map is onto, the actual localization boundary
identifies the quotient with the kernel of the next point map. -/
def boundaryKernelEquiv : Q ≃+ next.ker :=
  AddEquiv.ofBijective
    ({ toFun := fun x => ⟨boundary x, exactK.apply_apply_eq_zero x⟩
       map_zero' := Subtype.ext boundary.map_zero
       map_add' := fun x y => Subtype.ext (boundary.map_add x y) } : Q →+ next.ker) (by
    have hker : ∀ z, boundary z = 0 → z = 0 := by
      intro z hz
      obtain ⟨b, hb⟩ := (exactQ z).mp hz
      obtain ⟨a, rfl⟩ := surj b
      exact hb.symm.trans (exactB.apply_apply_eq_zero a)
    constructor
    · intro x y hxy
      have hboundary : boundary x = boundary y := congrArg Subtype.val hxy
      apply sub_eq_zero.mp
      apply hker
      rw [map_sub, hboundary, sub_self]
    · intro x
      obtain ⟨z, hz⟩ := (exactK x.val).mp x.property
      exact ⟨z, Subtype.ext hz⟩)

theorem boundaryKernelEquiv_apply (x : Q) :
    (boundaryKernelEquiv i q boundary next surj exactB exactQ exactK x).val =
      boundary x := rfl

end Boundary

section Naturality

variable (c : Comparison.{u}) {P Q₁ Q₂ : Type u}
    [AddCommGroup P] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (p : c.target →+ P) (i₁ : P →+ c.source) (i₂ : P →+ c.target)
    (q₁ : c.source →+ Q₁) (q₂ : c.target →+ Q₂) (f : Q₁ →+ Q₂)
    (split₁ : ∀ x, (p.comp c.map) (i₁ x) = x) (split₂ : ∀ x, p (i₂ x) = x)
    (exact₁ : Function.Exact i₁ q₁) (exact₂ : Function.Exact i₂ q₂)
    (surj₁ : Function.Surjective q₁) (surj₂ : Function.Surjective q₂)
    (comm : ∀ x, f (q₁ x) = q₂ (c.map x))

/-- Naturality of the two localization maps gives an integral comparison
equivalence between the reduced native groups and the quotient groups. -/
def reducedLocalizationComparisonEquiv :
    ComparisonEquiv (reducedComparison c p)
      ⟨AddCommGrpCat.of Q₁, AddCommGrpCat.of Q₂, f⟩ where
  sourceEquiv := splitLocalizationEquiv i₁ (p.comp c.map) q₁ split₁ exact₁ surj₁
  targetEquiv := splitLocalizationEquiv i₂ p q₂ split₂ exact₂ surj₂
  comm x := comm x.val

end Naturality

section BoundaryNaturality

variable (b c : Comparison.{u}) {P A₁ B₁ A₂ B₂ : Type u}
    [AddCommGroup P] [AddCommGroup A₁] [AddCommGroup B₁]
    [AddCommGroup A₂] [AddCommGroup B₂]
    (p : c.target →+ P)
    (i₁ : A₁ →+ B₁) (q₁ : B₁ →+ b.source) (δ₁ : b.source →+ c.source)
    (i₂ : A₂ →+ B₂) (q₂ : B₂ →+ b.target) (δ₂ : b.target →+ c.target)
    (surj₁ : Function.Surjective i₁) (surj₂ : Function.Surjective i₂)
    (exactB₁ : Function.Exact i₁ q₁) (exactB₂ : Function.Exact i₂ q₂)
    (exactQ₁ : Function.Exact q₁ δ₁) (exactQ₂ : Function.Exact q₂ δ₂)
    (exactK₁ : Function.Exact δ₁ (p.comp c.map)) (exactK₂ : Function.Exact δ₂ p)
    (comm : ∀ x, c.map (δ₁ x) = δ₂ (b.map x))

/-- The two actual boundary maps give the comparison equivalence with the
lower reduced groups. The commuting square is retained on the nose. -/
def boundaryReducedComparisonEquiv : ComparisonEquiv b (reducedComparison c p) where
  sourceEquiv := boundaryKernelEquiv i₁ q₁ δ₁ (p.comp c.map) surj₁
    exactB₁ exactQ₁ exactK₁
  targetEquiv := boundaryKernelEquiv i₂ q₂ δ₂ p surj₂ exactB₂ exactQ₂ exactK₂
  comm x := Subtype.ext (comm x)

end BoundaryNaturality

end
end Submission.Obl.hs304_hemisphere_two_region_base
