-- Adapted from this LOT tree, o247/x1187, commit 2a791557,
-- Submission/Obl/hs304_punctured_square_deck_isometry/SquareLine.lean.
-- Adapted from this LOT tree, o239/x0976, 72ce43f0,
-- Submission/Obl/hs304_native_orbit_generator_isometry/SquareLine.lean.
import Submission.Lib.HS304CharacterGeometry
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantTransport
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars
import Submission.Obl.hs304_local_orientation_underlying_normalization.FormCalculus

/-! Square homeomorphisms preserve every real constant-line form through
the coefficient-one transport fixed by the local theory. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_connected_open_square_plane_transport

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_orientation_underlying_normalization

noncomputable section

local instance squareLineDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance squareLineAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance squareLineLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The canonical square transport preserves any form on a presentation of
the actual real constant line, including a restricted sphere orientation. -/
theorem square_constantTransport_preserves (O : OrientationTransport j L M)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (r : U ≃ₜ U) (hr : IsProperMap ((r.trans r) : C(U, U)))
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (e : (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))).obj A.obj ≅
      realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    let X := TestSpace.euclideanOpen (2 * j + 3) U
    let f : C(X.top, X.top) := ((r.trans r) : C(U, U))
    let t := constantTransport M f hr (M.homeoConstantIso X X (r.trans r))
      A.obj A.obj e e
    t.hom ≫ A.pairing.hom ≫ (M.duality X).map t.hom =
      ((M.proper X X f hr).toDualityFunctor.mapForm A).pairing.hom := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let f : C(X.top, X.top) := ((r.trans r) : C(U, U))
  let P := (M.proper X X f hr).toDualityFunctor
  let A₀ := (O.line U).toForm
  let e₀ := finiteRealIso M U
  let θ := constantChangeIso A₀.obj A.obj e₀ e
  let t₀ := constantTransport M f hr (M.homeoConstantIso X X (r.trans r))
    A₀.obj A₀.obj e₀ e₀
  let t := constantTransport M f hr (M.homeoConstantIso X X (r.trans r))
    A.obj A.obj e e
  have : ConnectedSpace X.top := isConnected_iff_connectedSpace.mp hU
  have hA₀ : IsScalarObject A₀.obj :=
    fun g => localConstant_end_scalar (L X) A₀.obj e₀ g
  have h₀ : mapPairing P A₀ = (1 : ℝ) • formConj A₀ t₀ := by
    have hh := (O.square U hU r hr).symm
    rw [canonicalHomeoIso_eq_constantTransport] at hh
    simpa only [one_smul, mapPairing, formConj, P, t₀, A₀, e₀, X, f,
      DualityFunctor.mapForm, LocalLineForm.toForm, Iso.trans_hom,
      CategoryTheory.Functor.mapIso_hom] using hh
  have ht : t.hom = P.functor.map θ.inv ≫ t₀.hom ≫ θ.hom := by
    have hn := constantTransport_naturality M f hr
      (M.homeoConstantIso X X (r.trans r)) A₀.obj A.obj e₀ e
    calc t.hom = P.functor.map θ.inv ≫ (P.functor.map θ.hom ≫ t.hom) := by
          rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
      _ = P.functor.map θ.inv ≫ t₀.hom ≫ θ.hom := by rw [hn]
  have h := mapPairing_transport P (M.properLinear X X f hr) A₀ A θ t₀ t ht
    hA₀ 1 h₀
  simpa only [one_smul, mapPairing, formConj, P, X, f, t,
    DualityFunctor.mapForm, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] using h.symm

end
end Submission.Obl.hs304_connected_open_square_plane_transport
