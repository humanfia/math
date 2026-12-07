import Submission.Obl.hs304_compact_source_bounded.BoundedClosure
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology
import Submission.Obl.hs304_compact_source_bounded.LocalExactness
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

/-!
The connection from section-level cohomological dimension to boundedness
of the literal compact-source generators and their fixed thick closure.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance pushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intro F G a b; rfl

/-- Every cocycle section has a primitive on a neighborhood of each
compact subset of its domain. -/
def CompactPrimitives {X : TopCat.{0}} (I : CochainComplex (RealSheaf X) ℤ)
    (p q : ℤ) : Prop :=
  ∀ (U : Opens X) (s : (I.X q).obj.obj (op U)),
    (I.d q (q + 1)).hom.app (op U) s = 0 →
    ∀ (C : Set X), IsCompact C → C ⊆ U →
    ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      ∃ t : (I.X p).obj.obj (op V),
        (I.d p q).hom.app (op V) t = (I.X q).obj.map (homOfLE hVU).op s

/-- Near-compact primitives in a chosen injective resolution imply an
upper bound for the actual derived direct image of its degree-zero object. -/
theorem derived_single_isLE_of_compactPrimitives {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsClosedMap f)
    (hcompact : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (A : RealSheaf X) (I : InjectiveResolution A) (b : ℤ)
    (hI : ∀ q : ℤ, b < q → CompactPrimitives I.cochainComplex (q - 1) q) :
    ((derivedPush f).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A)).IsLE b := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f
  let L := (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro q hq
  have hS : ((I.cochainComplex.sc' (q - 1) q (q + 1)).map P).Exact :=
    closed_pushforward_exact_of_compact_lifting f hf hcompact _ (hI q hq)
  have hL : L.ExactAt q :=
    (HomologicalComplex.exactAt_iff' L (q - 1) q (q + 1)
      (by simp) (by simp)).mpr hS
  exact hL.isZero_homology.of_iso (derivedSingleHomologyIso P A I q)

/-- All of the categorical and proper-map work needed by the frozen
theorem follows from the concrete section-level dimension assertion. -/
theorem compact_source_bounded_of_sectionDimension
    (hdim : ∀ (N : ℕ) (Z : TopCat.{0}) (φ : Z → (Fin N → ℝ)),
      Continuous φ → Function.Injective φ →
      ∀ (I : CochainComplex (RealSheaf Z) ℤ),
        (∀ n : ℤ, TopCat.Sheaf.IsFlasque (I.X n)) →
        (∀ q : ℤ, 0 < q → I.ExactAt q) →
        ∀ p q : ℤ, p + 1 = q → (N : ℤ) < q → CompactPrimitives I p q) :
    ∀ (X : TestSpace) (A : TestCategory X.top),
      ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r) := by
  intro X A
  apply test_bounded_of_sourceImages X.top _ A
  intro N K hK f
  let Z := TopCat.of ↥K.space
  let I := injectiveResolution (realConstant Z)
  have hf : IsProperMap f :=
    Submission.Lib.HS304CompactSourceFunctors.generatorMap_isProper X N K hK f
  refine ⟨(N : ℤ), ?_⟩
  apply derived_single_isLE_of_compactPrimitives (TopCat.ofHom f) hf.isClosedMap
    (fun y ↦ hf.isCompact_preimage isCompact_singleton) (realConstant Z) I (N : ℤ)
  intro q hq
  apply hdim N Z Subtype.val continuous_subtype_val Subtype.val_injective I.cochainComplex
  · intro n
    exact injective_moduleSheaf_isFlasque _
  · intro q hq
    exact I.cochainComplex.exactAt_of_isLE 0 q hq
  · omega
  · exact hq

end

end Submission.Obl.hs304_compact_source_bounded
