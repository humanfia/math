import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_normalized_reflexive_verdier.ExactReflection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_normalized_reflexive_verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X

variable {X : TestSpace} (L : LocalCategoryData X)

/-- The literal core inclusion is fully faithful. -/
def coreToLocalFullyFaithful : (coreToLocal L).FullyFaithful := by
  exact ObjectProperty.fullyFaithfulιOfLE L.containsTest

local instance : (coreToLocal L).Full := (coreToLocalFullyFaithful L).full
local instance : (coreToLocal L).Faithful := (coreToLocalFullyFaithful L).faithful

/-- Its additive structure comes from the actual full-subcategory inclusions. -/
theorem coreToLocal_additive : (coreToLocal L).Additive := by
  constructor
  intro A B f g
  rfl

local instance : (coreToLocal L).Additive := coreToLocal_additive L

/-- The core inclusion carries the canonical inherited shift comparison. -/
@[instance_reducible] def coreToLocalCommShift : (coreToLocal L).CommShift ℤ := by
  change (L.objects.lift (testInclusion X.top)
    (fun A => L.containsTest A.obj A.property)).CommShift ℤ
  exact ObjectProperty.commShiftLift L.objects (testInclusion X.top) _

local instance : (coreToLocal L).CommShift ℤ := coreToLocalCommShift L

/-- The core inclusion is an exact functor of the actual derived categories. -/
theorem coreToLocal_triangulated : (coreToLocal L).IsTriangulated := by
  change (L.objects.lift (testInclusion X.top)
    (fun A => L.containsTest A.obj A.property)).IsTriangulated
  exact ObjectProperty.isTriangulated_lift L.objects (testInclusion X.top) _

local instance : (coreToLocal L).IsTriangulated := coreToLocal_triangulated L

variable (D : Duality (LocalCategory L))
  (hD : ∀ A : TestCategory X.top, testObjects X.top ((D.obj ((coreToLocal L).obj A)).obj))

local instance : D.functor.Additive := D.additive
local instance : D.functor.CommShift ℤ := D.commShift

/-- Restrict a local duality that preserves the literal compact-source objects. -/
def coreDualFunctor : (TestCategory X.top)ᵒᵖ ⥤ TestCategory X.top :=
  (testObjects X.top).lift
    ((coreToLocal L).op ⋙ D.functor ⋙ localInclusion L)
    (fun A => hD A.unop)

/-- The local comparison is the identity on the actual underlying derived objects. -/
def coreDualComparison :
    coreDualFunctor L D hD ⋙ coreToLocal L ≅ (coreToLocal L).op ⋙ D.functor :=
  Iso.refl _

/-- Choose the restricted shifts through the fully faithful local inclusion. -/
@[instance_reducible] def coreDualCommShift : (coreDualFunctor L D hD).CommShift ℤ :=
  Functor.CommShift.ofComp (coreDualComparison L D hD) ℤ

/-- Biduality on the compact core is the actual local biduality. -/
def coreDualBidual :
    𝟭 (TestCategory X.top) ≅ (coreDualFunctor L D hD).rightOp ⋙ coreDualFunctor L D hD :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk (testObjects X.top)
    ((localInclusion L).mapIso (D.eta ((coreToLocal L).obj A)))) (by
      intro A B f
      apply ObjectProperty.hom_ext
      exact congrArg (fun a => a.hom) (D.bidual.hom.naturality ((coreToLocal L).map f)))

/-- The compact-source duality inherits every chosen local evaluation map. -/
def coreDuality : Duality (TestCategory X.top) where
  functor := coreDualFunctor L D hD
  bidual := coreDualBidual L D hD
  coherence := by
    intro A
    apply ObjectProperty.hom_ext
    exact congrArg (fun a => a.hom) (D.coherence ((coreToLocal L).obj A))
  additive := by
    change ((testObjects X.top).lift
      ((coreToLocal L).op ⋙ D.functor ⋙ localInclusion L) _).Additive
    infer_instance
  commShift := coreDualCommShift L D hD

/-- The specified compact-core inclusion, with its inherited exact duality comparison. -/
def coreRestrictionFunctor : ExactDualityFunctor (coreDuality L D hD) D where
  functor := coreToLocal L
  comparison := coreDualComparison L D hD
  coherent := by
    intro A
    change (D.eta ((coreToLocal L).obj A)).hom ≫ 𝟙 _ =
      (D.eta ((coreToLocal L).obj A)).hom ≫ D.map (𝟙 _)
    rw [D.map_id]
  additive := coreToLocal_additive L
  commShift := coreToLocalCommShift L
  distinguished := fun T hT => (coreToLocal L).map_distinguished T hT
  comparisonShift := by
    exact Functor.CommShift.ofComp_compatibility (coreDualComparison L D hD) ℤ

/-- Exact local biduality restricts to exact compact-core biduality. -/
theorem coreDuality_isExact (hExact : D.IsExact) : (coreDuality L D hD).IsExact := by
  let : (coreRestrictionFunctor L D hD).functor.Faithful :=
    (coreToLocalFullyFaithful L).faithful
  apply duality_isExact_of_faithful (coreRestrictionFunctor L D hD) hExact
  intro T hT
  exact ((coreToLocal L).map_distinguished_iff T).1 hT

/-- Scalar linearity is inherited on the actual compact-core morphisms. -/
theorem coreDuality_map_smul
    (hLinear : ∀ (A B : LocalCategory L) (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B) :
    (coreDuality L D hD).map (r • f) = r • (coreDuality L D hD).map f := by
  apply ObjectProperty.hom_ext
  change (D.map (r • (coreToLocal L).map f)).hom =
    (r • D.map ((coreToLocal L).map f)).hom
  exact congrArg (fun a => a.hom) (hLinear _ _ r ((coreToLocal L).map f))

end
end Submission.Obl.hs304_normalized_reflexive_verdier
