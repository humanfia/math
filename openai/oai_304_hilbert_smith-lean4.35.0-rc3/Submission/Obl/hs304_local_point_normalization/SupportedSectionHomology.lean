import Submission.Obl.hs304_local_point_normalization.SupportedSectionLinear
import Submission.Obl.hs304_local_point_normalization.SupportedHomologyCoordinate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization.SupportedHom

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Obl.hs304_compact_source_bounded
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_point_normalization
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable (X : TopCat.{0}) [T1Space X] (z : X)
  (I : CochainComplex (RealSheaf X) ℤ)

local instance : (supportedSectionFunctor X z).Additive :=
  supportedSectionFunctor_additive X z

/-- The actual complex of sections supported at a closed point. -/
abbrev pointSupportedComplex : CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  ((supportedSectionFunctor X z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

/-- Supported cocycles, represented as ordinary global sections. -/
def pointSupportedCocycles (q : ℤ) : Submodule ℝ ((I.X q).obj.obj (op ⊤)) where
  carrier := {s | s ∈ supportedSectionModule X z (I.X q) ∧ IsCocycle I s}
  zero_mem' := ⟨map_zero _, fun r => map_zero _⟩
  add_mem' hs ht := ⟨(supportedSectionModule X z (I.X q)).add_mem hs.1 ht.1,
    fun r => by rw [map_add, hs.2 r, ht.2 r, add_zero]⟩
  smul_mem' c s hs := ⟨(supportedSectionModule X z (I.X q)).smul_mem c hs.1,
    fun r => by rw [map_smul, hs.2 r, smul_zero]⟩

/-- Cycles of the supported-section complex are the literal supported
cocycles of the sheaf complex. -/
def pointSupportedCycleEquiv (q : ℤ) :
    ((pointSupportedComplex X z I).d q (q + 1)).hom.ker ≃ₗ[ℝ]
      pointSupportedCocycles X z I q where
  toFun s := ⟨s.val.val, s.val.property, fun r => by
    by_cases hr : q + 1 = r
    · subst hr
      have hd := congrArg Subtype.val s.property
      change ((supportedSectionFunctor X z).map (I.d q (q + 1)) s.val).val = 0 at hd
      rw [supportedSectionFunctor_map_val] at hd
      exact hd
    · exact d_shape hr s.val.val⟩
  invFun s := ⟨⟨s.val, s.property.1⟩, by
    apply Subtype.ext
    change ((supportedSectionFunctor X z).map (I.d q (q + 1))
      ⟨s.val, s.property.1⟩).val = 0
    rw [supportedSectionFunctor_map_val]
    exact s.property.2 (q + 1)⟩
  left_inv s := rfl
  right_inv s := rfl
  map_add' s t := rfl
  map_smul' c s := rfl

/-- A raw coordinate with precisely the supported boundaries as kernel
identifies the actual homology of supported sections with the real line. -/
def pointSupportedHomologyEquiv (q : ℤ)
    (c : pointSupportedCocycles X z I q →ₗ[ℝ] ℝ) (hc : Function.Surjective c)
    (hex : ∀ s, c s = 0 ↔ ∃ t : (I.X (q - 1)).obj.obj (op ⊤),
      t ∈ supportedSectionModule X z (I.X (q - 1)) ∧
      (I.d (q - 1) q).hom.app (op ⊤) t = s.val) :
    (pointSupportedComplex X z I).homology q ≃ₗ[ℝ] ℝ := by
  let e := pointSupportedCycleEquiv X z I q
  apply homologyLinearEquivOfCoordinate (pointSupportedComplex X z I) q
    (c.comp e.toLinearMap) (hc.comp e.surjective)
  intro s
  change c (e s) = 0 ↔ _
  rw [hex]
  constructor
  · rintro ⟨t, ht, hd⟩
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    change ((supportedSectionFunctor X z).map (I.d (q - 1) q) ⟨t, ht⟩).val = s.val.val
    rw [supportedSectionFunctor_map_val]
    exact hd
  · rintro ⟨t, ht⟩
    refine ⟨t.val, t.property, ?_⟩
    have h := congrArg Subtype.val ht
    change ((supportedSectionFunctor X z).map (I.d (q - 1) q) t).val = s.val.val at h
    rw [supportedSectionFunctor_map_val] at h
    exact h

/-- Supported primitive lifting implies exactness of the actual
supported-section complex. -/
theorem pointSupportedComplex_exactAt_of_lifting (q : ℤ)
    (h : ∀ s : pointSupportedCocycles X z I q,
      ∃ t : (I.X (q - 1)).obj.obj (op ⊤),
        t ∈ supportedSectionModule X z (I.X (q - 1)) ∧
        (I.d (q - 1) q).hom.app (op ⊤) t = s.val) :
    (pointSupportedComplex X z I).ExactAt q := by
  apply (HomologicalComplex.exactAt_iff' (pointSupportedComplex X z I)
    (q - 1) q (q + 1) (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro s hs
  obtain ⟨t, ht, hd⟩ := h (pointSupportedCycleEquiv X z I q ⟨s, hs⟩)
  refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
  change ((supportedSectionFunctor X z).map (I.d (q - 1) q) ⟨t, ht⟩).val = s.val
  rw [supportedSectionFunctor_map_val]
  exact hd

end

end Submission.Obl.hs304_local_point_normalization.SupportedHom
