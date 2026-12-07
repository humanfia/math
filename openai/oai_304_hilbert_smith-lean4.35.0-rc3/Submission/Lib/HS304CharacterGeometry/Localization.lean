-- Adapted from: here:o166
import Submission.Lib.HS304CharacterGeometry.Model
import Mathlib.CategoryTheory.Localization.Triangulated

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

/-!
Data for the concrete Verdier quotient, its integral Witt localization and
its punctured morphism germs. Existence is not asserted in this module.
-/

namespace Submission.Lib.HS304CharacterGeometry

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The fixed support subcategory: both the object and its actual dual
vanish outside one compact subset of the given open set. -/
def supportIn {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :
    ObjectProperty (TestCategory X.top) := fun A =>
  ∃ K : Set X.top, IsCompact K ∧ K ⊆ U ∧ ∀ x : X.top, x ∉ K → ∀ r : ℤ,
    IsZero (sheafStalk X.top (cohomologySheaf X.top A.obj r) x) ∧
    IsZero (sheafStalk X.top (cohomologySheaf X.top ((T.duality X).obj A).obj r) x)

/-- The literal Mathlib Verdier localization at cones with this support. -/
abbrev QuotientCategory {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :=
  (supportIn T X U).trW.Localization

/-- Its actual localization functor. -/
abbrev quotientFunctor {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :=
  (supportIn T X U).trW.Q

/-- The concrete localization data. The carrier and its localization functor
are fixed above; the class map is pinned on every native form generator. -/
structure LocalizedTheory {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) where
  supportTriangulated : (supportIn T X U).IsTriangulated
  duality : letI := supportTriangulated
    HS304SheafWitt.Duality (QuotientCategory T X U)
  exact : letI := supportTriangulated
    duality.IsExact
  projection : letI := supportTriangulated
    ExactDualityFunctor (T.duality X) duality
  projection_eq : letI := supportTriangulated
    projection.functor = quotientFunctor T X U
  wittMap : letI := supportTriangulated
    HS304SheafWitt.WittGroup (T.duality X) →+ HS304SheafWitt.WittGroup duality
  wittMap_class : letI := supportTriangulated
    ∀ A : (T.duality X).Form,
      wittMap (wittClass (T.duality X) A) =
        wittClass duality (projection.toDualityFunctor.mapForm A)
  bijective : letI := supportTriangulated
    Function.Bijective wittMap

/-- Restriction of core objects through the specified local theory. -/
def coreRestriction {j : ℕ} (T : Geometry j) (X : TestSpace) (b : X.top) :
    TestCategory X.top ⥤ LocalCategory (T.localData (puncture X b)) :=
  (T.inclusionDuality X).functor ⋙
    (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).functor

namespace LocalizedTheory

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
  (L : LocalizedTheory T X U)

variable [hs : (supportIn T X U).IsTriangulated]

/-- The integral equivalence is the actual localization class map. -/
def equivalence : HS304SheafWitt.WittGroup (T.duality X) ≃+
    HS304SheafWitt.WittGroup L.duality :=
  AddEquiv.ofBijective L.wittMap L.bijective

/-- A quotient arrow has the indicated punctured germ when an actual
localization roof represents it and its numerator equals the restricted
denominator followed by that morphism after shrinking around the closed complement. -/
def HasGerm (b : X.top) {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (q : L.projection.functor.obj A ⟶ L.projection.functor.obj B) : Prop :=
  ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B),
    (supportIn T X U).trW s ∧ ∃ hs : IsIso (L.projection.functor.map s),
      (letI := hs; q = inv (L.projection.functor.map s) ≫ L.projection.functor.map t) ∧
      ∃ (V : TestSpace) (l : C(V.top, (puncture X b).top))
        (hl : Topology.IsOpenEmbedding l),
        (U : Set X.top)ᶜ ⊆ Set.range ((punctureInclusion X b).comp l) ∧
        (T.localTheory.restrict (puncture X b) V l hl).functor.map
            ((coreRestriction T X b).map s ≫ f) =
          (T.localTheory.restrict (puncture X b) V l hl).functor.map
            ((coreRestriction T X b).map t)

/-- Germ lifting is on actual restricted core objects. No restricted object
is asserted to have compact support in the punctured space. -/
structure Germs where
  hom : ∀ (b : X.top) (_hb : b ∈ U) (A B : TestCategory X.top),
    ((coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) →+
      (L.projection.functor.obj A ⟶ L.projection.functor.obj B)
  identity : ∀ (b : X.top) (hb : b ∈ U) (A : TestCategory X.top),
    hom b hb A A (𝟙 _) = 𝟙 _
  composition : ∀ (b : X.top) (hb : b ∈ U) (A B C : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (g : (coreRestriction T X b).obj B ⟶ (coreRestriction T X b).obj C),
    hom b hb A C (f ≫ g) = hom b hb A B f ≫ hom b hb B C g
  on_map : ∀ (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top) (f : A ⟶ B),
    hom b hb A B ((coreRestriction T X b).map f) = L.projection.functor.map f
  represents : ∀ (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B),
    L.HasGerm b f (hom b hb A B f)
  unique : ∀ (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (q : L.projection.functor.obj A ⟶ L.projection.functor.obj B),
    L.HasGerm b f q → q = hom b hb A B f
  selfAdjoint : ∀ (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (e : (restrictedForm T X b A).obj ⟶ (restrictedForm T X b A).obj),
    (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)).SelfAdjoint e →
    (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)).SelfAdjoint
      (hom b hb A.obj A.obj e)
  isometry : ∀ (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (f : (elementaryForm (T.localTheory.duality (puncture X b))
      (restrictedForm T X b A)).Isometry
        (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A))),
    ∃ g : (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)).Isometry
        (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)),
      g.iso.hom = hom b hb A.obj A.obj f.iso.hom

end LocalizedTheory

/-- An action-free localization system on the fixed compact test categories.
Only nonempty contractible opens are used to invert the integral class map. -/
structure LocalizationSystem {j : ℕ} (T : Geometry j) where
  localize : ∀ (X : CompactTest) (U : Opens X.space.top),
    (U : Set X.space.top).Nonempty → ContractibleSpace U → LocalizedTheory T X.space U
  germs : ∀ (X : CompactTest) (U : Opens X.space.top)
    (hne : (U : Set X.space.top).Nonempty) (hc : ContractibleSpace U),
    letI := (localize X U hne hc).supportTriangulated
    (localize X U hne hc).Germs

/-- A chosen member of the actual contractible neighborhood basis. -/
def neighborhood (X : CompactTest) (b : X.space.top) : Opens X.space.top :=
  ⟨Classical.choose (X.basis b Set.univ isOpen_univ (Set.mem_univ b)),
    (Classical.choose_spec (X.basis b Set.univ isOpen_univ (Set.mem_univ b))).1⟩

theorem mem_neighborhood (X : CompactTest) (b : X.space.top) : b ∈ neighborhood X b :=
  (Classical.choose_spec (X.basis b Set.univ isOpen_univ (Set.mem_univ b))).2.1

theorem neighborhood_nonempty (X : CompactTest) (b : X.space.top) :
    (neighborhood X b : Set X.space.top).Nonempty :=
  ⟨b, mem_neighborhood X b⟩

theorem neighborhood_contractible (X : CompactTest) (b : X.space.top) :
    ContractibleSpace (neighborhood X b) :=
  (Classical.choose_spec (X.basis b Set.univ isOpen_univ (Set.mem_univ b))).2.2.2

namespace LocalizationSystem

variable {j : ℕ} {T : Geometry j} (L : LocalizationSystem T)

def atPoint (X : CompactTest) (b : X.space.top) : LocalizedTheory T X.space (neighborhood X b) :=
  L.localize X (neighborhood X b) (neighborhood_nonempty X b) (neighborhood_contractible X b)

def pointGerms (X : CompactTest) (b : X.space.top) :
    letI := (L.atPoint X b).supportTriangulated
    (L.atPoint X b).Germs :=
  L.germs X (neighborhood X b) (neighborhood_nonempty X b) (neighborhood_contractible X b)

end LocalizationSystem

end
end Submission.Lib.HS304CharacterGeometry
