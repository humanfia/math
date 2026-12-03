-- Adapted from: here:o166
import Submission.Lib.HS304CharacterGeometry.GermProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Submission.Lib.HS304CharacterGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- Retain exactly the same form in the native translated presentation. -/
def nativeForm {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : HS304SheafWitt.Duality C) (A : (elementaryDuality D).Form) : D.Form :=
  ⟨A.obj, A.pairing, A.symmetric⟩

/-- The two integral form classes defining a projector class. -/
def nativeProjectorClass {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasBinaryBiproducts C] (D : HS304SheafWitt.Duality C) (A : D.Form)
    {Γ : Type*} (P : HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (E : Set Γ) : HS304SheafWitt.WittGroup D := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  exact wittClass D (nativeForm D ((elementaryForm D A).projectorForm
      (P.projector E) (P.idempotent E) (P.selfAdjoint E))) + wittClass D A

/-- Apply the actual germ lift to every canonical punctured projector. -/
def quotientProjectors {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (L : LocalizationSystem T) (C : Chart j p) (X : CompactTest)
    (t : C(C.Orbit, X.space.top)) (S : SpectralData T C X.space t) :
    letI := (L.atPoint X (t C.infinity)).supportTriangulated
    HS304CategoricalForms.SpectralProjectors
      (elementaryForm (L.atPoint X (t C.infinity)).duality
        ((L.atPoint X (t C.infinity)).projection.toDualityFunctor.mapForm
          (totalForm T C X.space t))) (CommGroup.primaryComponent Circle p) := by
  letI := (L.atPoint X (t C.infinity)).supportTriangulated
  exact (L.pointGerms X (t C.infinity)).mapProjectors (L.atPoint X (t C.infinity))
    (t C.infinity) (mem_neighborhood X (t C.infinity)) (totalForm T C X.space t) S.projectors

/-- The character class in the fixed integral target group, obtained by
inverting the actual Verdier localization map on the two projector forms. -/
def liftedClass {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
    (C : Chart j p) (X : CompactTest) (t : C(C.Orbit, X.space.top))
    (S : SpectralData T C X.space t) (E : Set (CommGroup.primaryComponent Circle p)) :
    HS304SheafWitt.WittGroup (T.duality X.space) := by
  letI := (L.atPoint X (t C.infinity)).supportTriangulated
  exact (L.atPoint X (t C.infinity)).equivalence.symm
    (nativeProjectorClass (L.atPoint X (t C.infinity)).duality
      ((L.atPoint X (t C.infinity)).projection.toDualityFunctor.mapForm (totalForm T C X.space t))
      (quotientProjectors T L C X t S) E)

/-- The geometric spectral existence assertion, without a localization,
coefficient, measure, homotopy law or sheet law. -/
def SpectralExistence {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X : CompactTest) (t : C(C.Orbit, X.space.top)), Nonempty (SpectralData T C X.space t)

/-- Integral covariance on compact test targets, for the canonical projectors
and the fixed Verdier lifts. Choice/refinement independence is part of this law. -/
def CompactCovariance {j : ℕ} (T : Geometry j) (L : LocalizationSystem T) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X X' : CompactTest) (t : C(C.Orbit, X.space.top)) (g : C(X.space.top, X'.space.top))
    (S : SpectralData T C X.space t) (S' : SpectralData T C X'.space (g.comp t))
    (E : Set (CommGroup.primaryComponent Circle p)),
    T.wittPush X.space X'.space g (liftedClass T L C X t S E) =
      liftedClass T L C X' (g.comp t) S' E

/-- The sheet law is an actual isometry conjugating the canonical punctured
projectors, before passing to any integral Witt group. -/
def SheetConjugacy {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (k : ℕ), 0 < k → ∀ (V : Set C.Orbit)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
    C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
    ∀ (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
      (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ k)),
    let A := elementaryForm
      (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E

end
end Submission.Lib.HS304CharacterGeometry
