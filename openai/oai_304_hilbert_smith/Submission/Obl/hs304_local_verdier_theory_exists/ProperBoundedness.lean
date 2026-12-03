-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/ProperBoundedness.lean.
import Submission.Obl.hs304_compact_source_bounded
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedDevissage

/-! Proper direct image preserves boundedness on finite-dimensional test spaces. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance properBoundDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Finite Euclidean dimension gives a single upper cohomology bound for
proper direct images of arbitrary degree-zero real sheaves. -/
theorem properPush_singles_uniform_bound (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    ∃ N : ℕ, ∀ A : RealSheaf X.top,
      ((derivedPush (TopCat.ofHom f)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj A)).IsLE (N : ℤ) := by
  obtain ⟨N, s, hs, ⟨e⟩⟩ := X.euclidean
  let c := PiLp.homeomorph (2 : ENNReal) (fun _ : Fin N => ℝ)
  let φ : X.top → (Fin N → ℝ) := fun x => c (e x).val
  have hφ : Continuous φ :=
    c.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hinj : Function.Injective φ :=
    c.injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨N, fun A => ?_⟩
  let I := injectiveResolution A
  apply Submission.Obl.hs304_compact_source_bounded.derived_single_isLE_of_compactPrimitives
    (TopCat.ofHom f) hf.isClosedMap (fun y => hf.isCompact_preimage isCompact_singleton)
    A I (N : ℤ)
  intro q hq
  apply Submission.Obl.hs304_compact_source_bounded.sectionDimension
    N X.top φ hφ hinj I.cochainComplex
  · intro n
    exact Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _
  · intro q hq
    exact I.cochainComplex.exactAt_of_isLE 0 q hq
  · omega
  · exact hq


/-- Actual proper direct image preserves upper-bounded objects, not only
the compact-source core. -/
theorem properPush_boundedAbove (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) (A : Ambient X.top)
    (hA : Submission.Obl.hs304_compact_source_bounded.boundedAbove X.top A) :
    Submission.Obl.hs304_compact_source_bounded.boundedAbove Y.top
      ((derivedPush (TopCat.ofHom f)).obj A) := by
  let P : ObjectProperty (Ambient X.top) :=
    (Submission.Obl.hs304_compact_source_bounded.boundedAbove Y.top).inverseImage
      (derivedPush (TopCat.ofHom f))
  have : P.IsTriangulated := by
    dsimp [P, Submission.Obl.hs304_compact_source_bounded.boundedAbove, derivedPush]
    infer_instance
  have : P.IsClosedUnderIsomorphisms := by
    dsimp [P, Submission.Obl.hs304_compact_source_bounded.boundedAbove]
    infer_instance
  obtain ⟨b, hb⟩ := hA
  change P A
  apply boundedPlus_mem_of_singles P _ A b hb
  obtain ⟨N, hN⟩ := properPush_singles_uniform_bound X Y f hf
  intro F n
  have hzero : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj F) :=
    ⟨N, hN F⟩
  exact P.prop_of_iso
    (((DerivedCategory.Plus.singleFunctors (RealSheaf X.top)).shiftIso
      (-n) n 0 (by omega)).app F)
    (P.le_shift (-n) _ hzero)

/-- Literal bounded cohomology is preserved by every proper map of test spaces. -/
theorem properPush_cohomology_bounded (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) (A : Ambient X.top)
    (hA : ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A r)) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
      IsZero (cohomologySheaf Y.top ((derivedPush (TopCat.ofHom f)).obj A) r) := by
  apply Submission.Obl.hs304_compact_source_bounded.cohomology_bounded_of_boundedAbove
  apply properPush_boundedAbove X Y f hf A
  apply (Submission.Obl.hs304_compact_source_bounded.boundedAbove_iff X.top A).mpr
  obtain ⟨a, b, h⟩ := hA
  exact ⟨b, fun r hr => h r (Or.inr hr)⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
