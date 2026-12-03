import Submission.Obl.hs304_compact_cylinder_neutral.InteriorSheaves
import Submission.Obl.hs304_compact_cylinder_neutral.PrismBall
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderSheaves
import Submission.Obl.hs304_verdier_core_stability.Concentration
import Submission.Obl.hs304_ball_dual_constant_envelope.BallDual

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral.BallPrism

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_ball_dual_constant_envelope
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance prismDualityDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y

local instance prismDualityCoreTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y

variable (n : ℕ)
local notation "X" => TestSpace.closedBall n
local notation "Z" => TestSpace.closedBall (n + 1)
local notation "e" => intervalBallHomeomorph n
local notation "U" => cylinderInterior X Z e
local notation "i" => cylinderInteriorInclusion X Z e
local notation "hi" => cylinderInteriorInclusion_isOpenEmbedding X Z e
local notation "j" => TopCat.ofHom i
local notation "p" => TopCat.ofHom (cylinderProjection e)

/-- In the ball coordinates, intersecting the vertical and horizontal
interiors gives exactly the ordinary open ball. -/
theorem fullInterior :
    (Opens.map p).obj (ballInteriorOpen n) ⊓ ⟨Set.range j, (hi).isOpen_range⟩ =
      ballInteriorOpen (n + 1) := by
  have hr : Set.range j = (cylinderInteriorOpen e : Set (Z).top) := by ext z; exact ⟨fun ⟨u, hu⟩ => hu ▸ u.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  ext z
  change (((e).symm z).2.val ∈ Metric.ball 0 1 ∧ z ∈ Set.range j) ↔
    z.val ∈ Metric.ball 0 1
  rw [hr]
  change (((e).symm z).2.val ∈ Metric.ball 0 1 ∧
    (0 : ℝ) < ((e).symm z).1.val ∧ ((e).symm z).1.val < 1) ↔
      z.val ∈ Metric.ball 0 1
  have h := intervalBallHomeomorph_interior_iff n ((e).symm z)
  rw [(e).apply_symm_apply] at h
  tauto

/-- The actual ordinary relative-interval operation on the ball prism. -/
def relativeSheaf (H : RealSheaf (X).top) : RealSheaf (Z).top :=
  (cylinderSheafExtension Z U i hi).obj
    ((openSheafRestriction i hi).obj ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) p).obj H))

/-- The relative interval applied to vertical-relative constants is the
constant sheaf relative to the entire prism boundary. -/
def relativeSheafInterior {H : RealSheaf (X).top}
    (D : InteriorIdentification (X).top (ballInteriorOpen n) H) :
    InteriorIdentification (Z).top (ballInteriorOpen (n + 1)) (relativeSheaf n H) := by
  have h := openRelativeInteriorIdentification j hi (pullbackInteriorIdentification p D)
  rw [fullInterior n] at h
  exact h

/-- Any two normalized ball coefficient sheaves give the same full-prism
relative coefficient sheaf, without selecting a trace or its scalar. -/
def relativeSheafIso {H : RealSheaf (X).top} {G : RealSheaf (Z).top}
    (D : InteriorIdentification (X).top (ballInteriorOpen n) H)
    (E : InteriorIdentification (Z).top (ballInteriorOpen (n + 1)) G) :
    relativeSheaf n H ≅ G :=
  interiorSheafIso (relativeSheafInterior n D) E

/-- The three exact sheaf functors computing the actual interval operation
retain their literal single-sheaf calculation in every degre(e). -/
def relativeSingleIso (H : RealSheaf (X).top) (q : ℤ) :
    (ambientRelativeInterval X Z e).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (X).top) q).obj H) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (Z).top) q).obj (relativeSheaf n H) := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) p
  let G := openSheafRestriction i hi
  let E := cylinderSheafExtension Z U i hi
  letI : G.Additive := ⟨by intros; rfl⟩
  letI : G.PreservesHomology := Submission.Lib.HS304TestTopology.openRestriction_exact ℝ j hi
  letI : PreservesFiniteLimits E :=
    Submission.Lib.HS304TestTopology.openExtensionByZero_preservesFiniteLimits ℝ j hi
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  letI : E.PreservesHomology := Submission.Lib.HS304TestTopology.openExtensionByZero_exact ℝ j hi
  change E.rightDerivedFunctorPlus.obj
    (G.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj _)) ≅ _
  exact E.rightDerivedFunctorPlus.mapIso
      (G.rightDerivedFunctorPlus.mapIso
        (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso F q H) ≪≫
        Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso G q (F.obj H)) ≪≫
      Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso E q (G.obj (F.obj H))

/-- The actual relative interval sends a normalized n-ball dual to the
normalized (n+1)-ball dual. These hypotheses are just concentration and the
pinned interior/boundary coefficient identifications, before any core or
right-adjunction construction. -/
def relativeModelIso (A : Ambient (X).top) (B : Ambient (Z).top) (q : ℤ)
    (hA : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf (X).top A r))
    (hB : ∀ r : ℤ, r ≠ q - 1 → IsZero (cohomologySheaf (Z).top B r))
    (DA : InteriorIdentification (X).top (ballInteriorOpen n) (cohomologySheaf (X).top A q))
    (DB : InteriorIdentification (Z).top (ballInteriorOpen (n + 1))
      (cohomologySheaf (Z).top B (q - 1))) :
    ((ambientRelativeInterval X Z e).obj A)⟦(1 : ℤ)⟧ ≅ B :=
  (shiftFunctor _ (1 : ℤ)).mapIso
      ((ambientRelativeInterval X Z e).mapIso
        (Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle (X).top A q hA) ≪≫
        relativeSingleIso n _ q) ≪≫
    ((DerivedCategory.Plus.singleFunctors (RealSheaf (Z).top)).shiftIso
      (1 : ℤ) (q - 1) q (by omega)).app _ ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (Z).top) (q - 1)).mapIso
      (relativeSheafIso n DA DB) ≪≫
    (Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle (Z).top B (q - 1) hB).symm


/-- The frozen interior and boundary hypotheses give an actual relative
constant identification; no Geometry record is needed. -/
def ballInteriorOfModels (H : RealSheaf (X).top)
    (hI : Nonempty (onBallInterior n H ≅ onBallInterior n (realConstant (X).top)))
    (hB : ∀ x : (X).top, x.val ∈ Metric.sphere 0 1 → IsZero (sheafStalk (X).top H x)) :
    InteriorIdentification (X).top (ballInteriorOpen n) H where
  iso := Classical.choice hI ≪≫ Functor.isoWhiskerLeft (Over.forget (ballInteriorOpen n)).op
    ((sheafToPresheaf _ _).mapIso
      (Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ (X).top))
  boundary x hx := hB x ((not_mem_ballInterior_iff n x).mp hx)

/-- The frozen ball computations directly identify the relative interval
on the n-ball dual with the (n+1)-ball dual, including all shifts. -/
def normalizedDualBallModelIso (d : ℤ)
    (dual : ∀ m : ℕ, Duality (TestCategory (TestSpace.closedBall m).top))
    (v : ∀ m : ℕ, TestCategory (TestSpace.closedBall m).top)
    (hc : ∀ (m : ℕ) (r : ℤ), r ≠ d - m →
      IsZero (dualCohomology (TestSpace.closedBall m).top (dual m) (v m) r))
    (hI : ∀ m : ℕ, Nonempty
      (onBallInterior m (dualCohomology (TestSpace.closedBall m).top (dual m) (v m) (d - m)) ≅
        onBallInterior m (realConstant (TestSpace.closedBall m).top)))
    (hB : ∀ (m : ℕ) (x : (TestSpace.closedBall m).top), x.val ∈ Metric.sphere 0 1 →
      IsZero (sheafStalk (TestSpace.closedBall m).top
        (dualCohomology (TestSpace.closedBall m).top (dual m) (v m) (d - m)) x)) :
    ((ambientRelativeInterval X Z e).obj ((dual n).obj (v n)).obj)⟦(1 : ℤ)⟧ ≅
      ((dual (n + 1)).obj (v (n + 1))).obj := by
  have hq : d - (n : ℤ) - 1 = d - ((n + 1 : ℕ) : ℤ) := by omega
  apply relativeModelIso n _ _ (d - n) (hc n)
  · intro r hr
    apply hc (n + 1) r
    omega
  · exact ballInteriorOfModels n _ (hI n) (hB n)
  · rw [hq]
    exact ballInteriorOfModels (n + 1) _ (hI (n + 1)) (hB (n + 1))

end
end Submission.Obl.hs304_compact_cylinder_neutral.BallPrism
