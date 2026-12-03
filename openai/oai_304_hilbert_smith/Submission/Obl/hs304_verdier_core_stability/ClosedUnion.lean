import Submission.Obl.hs304_verdier_core_stability.ClosedCover
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants

set_option autoImplicit false

/-!
# Closed-union descent for direct images of constants

For closed subsets `A`, `B` of any space `X`, the actual derived direct image of
the constant complex of `A ∪ B` lies in every triangulated, isomorphism-closed
property containing those of `A`, `B` and `A ∩ B`; that of the empty set is zero.
-/

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance closedUnionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance closedUnionPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance

local instance closedUnionPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

local instance closedUnionPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- The actual constant complex of a subset, directly imaged to the ambient space. -/
abbrev subsetImage (X : TopCat.{0}) (A : Set X) : Ambient X :=
  (derivedPush (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
    C(TopCat.of A, X)))).obj (realConstantComplex (TopCat.of A))

/-- Direct images of constants only depend on the source up to homeomorphism. -/
def constantImageIsoOfIso {S S' X : TopCat.{0}} (f : S ⟶ X) (h : S' ≅ S) (g : S' ⟶ X)
    (hg : g = h.hom ≫ f) :
    (derivedPush g).obj (realConstantComplex S') ≅ (derivedPush f).obj (realConstantComplex S) := by
  haveI : IsIso (canonicalConstantPush h.hom) := canonicalConstantPush_isIso_of_iso h
  exact eqToIso (by rw [hg]; rfl) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ) h.hom f).app _ ≪≫
    (derivedPush f).mapIso (asIso (canonicalConstantPush h.hom)).symm

/-- The constant complex of an empty space is zero. -/
theorem realConstantComplex_isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] :
    IsZero (realConstantComplex X) := by
  apply Functor.map_isZero
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact isEmptyElim x

theorem subsetImage_empty_isZero (X : TopCat.{0}) : IsZero (subsetImage X ∅) :=
  Functor.map_isZero _ (realConstantComplex_isZero_of_isEmpty (TopCat.of (∅ : Set X)))

section Union

variable {X : TopCat.{0}}

/-- A subset of `X`, seen inside the union `A ∪ B`. -/
def unionPart (A B S : Set X) : Set (TopCat.of ↥(A ∪ B)) := Subtype.val ⁻¹' S

theorem unionPart_cover (A B : Set X) : unionPart A B A ∪ unionPart A B B = Set.univ :=
  Set.eq_univ_of_forall (fun x => x.2)

/-- A subset of the union, seen inside the union, is the subset itself. -/
def unionPartHomeo (A B S : Set X) (hS : S ⊆ A ∪ B) : unionPart A B S ≃ₜ S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hS y.2⟩, y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The trace of `A` on `B`, inside the union, is `A ∩ B`. -/
def unionTraceHomeo (A B : Set X) :
    traceOn (unionPart A B A) (unionPart A B B) ≃ₜ ↥(A ∩ B) where
  toFun x := ⟨x.1.1.1, x.2, x.1.2⟩
  invFun y := ⟨⟨⟨y.1, Or.inl y.2.1⟩, y.2.2⟩, y.2.1⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Union

/-- Closed-union descent: in a triangulated, isomorphism-closed property, the
direct image of the constant of the empty set holds, and that of `A ∪ B` follows
from those of `A`, `B` and `A ∩ B`, for closed `A` and `B`. -/
theorem closed_union_constant_descent (X : TopCat.{0}) (Q : ObjectProperty (Ambient X))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] :
    Q (subsetImage X ∅) ∧ ∀ A B : Set X, IsClosed A → IsClosed B →
      Q (subsetImage X A) → Q (subsetImage X B) → Q (subsetImage X (A ∩ B)) →
        Q (subsetImage X (A ∪ B)) := by
  refine ⟨Q.prop_of_isZero (subsetImage_empty_isZero X), ?_⟩
  intro A B hA hB h₁ h₂ h₃
  have hS : IsClosed (A ∪ B) := hA.union hB
  let ι : TopCat.of ↥(A ∪ B) ⟶ X := TopCat.closedIncl hS
  let P := Q.inverseImage (derivedPush ι)
  have hA' : IsClosed (unionPart A B A) := hA.preimage continuous_subtype_val
  have hB' : IsClosed (unionPart A B B) := hB.preimage continuous_subtype_val
  have hC' : IsClosed (traceOn (unionPart A B A) (unionPart A B B)) := traceOn_isClosed hA'
  let incl : ∀ S : Set X, TopCat.of S ⟶ X := fun S =>
    TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of S, X))
  have key : ∀ (S : Set X) (T : TopCat.{0}) (g : T ⟶ TopCat.of ↥(A ∪ B)) (h : T ≅ TopCat.of S),
      g ≫ ι = h.hom ≫ incl S → Q (subsetImage X S) →
        P ((derivedPush g).obj (realConstantComplex T)) := by
    intro S T g h hgh hQ
    change Q ((derivedPush ι).obj ((derivedPush g).obj (realConstantComplex T)))
    exact Q.prop_of_iso ((constantImageIsoOfIso (incl S) h (g ≫ ι) hgh).symm ≪≫
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ) g ι).app _) hQ
  have hY := constant_prop_of_closedCover hA' hB' (unionPart_cover A B) P
    (key A _ _ (TopCat.isoOfHomeo (unionPartHomeo A B A Set.subset_union_left)) rfl h₁)
    (key B _ _ (TopCat.isoOfHomeo (unionPartHomeo A B B Set.subset_union_right)) rfl h₂)
    (key (A ∩ B) _ _ (TopCat.isoOfHomeo (unionTraceHomeo A B)) rfl h₃)
  exact hY

end

end Submission.Obl.hs304_verdier_core_stability
