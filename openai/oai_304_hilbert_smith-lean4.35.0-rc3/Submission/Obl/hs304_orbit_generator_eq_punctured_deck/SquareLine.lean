-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 4c56fded (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/SquareLine.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304CharacterGeometry
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantTransport
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars
import Submission.Obl.hs304_local_orientation_underlying_normalization.FormCalculus

/-! Square homeomorphisms preserve every real constant-line form through
the coefficient-one transport fixed by the local theory. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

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

section Chart

variable {p : ℕ} [Fact p.Prime] (C : Submission.Lib.HS304CharacterGeometry.Chart j p)

local instance squareLineChartAction : AddAction (PadicInt p) C.W := C.action
local instance squareLineChartContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction

/-- The actual chart translation preserves every constant-line form through
its fixed coefficient-one transport. -/
theorem chart_constantTransport_preserves (O : OrientationTransport j L M)
    (b : PadicInt p)
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) C.W)).Form)
    (e : (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) C.W))).obj A.obj ≅
      realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) C.W).top) :
    let X := TestSpace.euclideanOpen (2 * j + 3) C.W
    let g := Homeomorph.vadd (α := C.W) b
    let f : C(X.top, X.top) := (g : C(C.W, C.W))
    let t := constantTransport M f g.isProperMap (M.homeoConstantIso X X g)
      A.obj A.obj e e
    t.hom ≫ A.pairing.hom ≫ (M.duality X).map t.hom =
      ((M.proper X X f g.isProperMap).toDualityFunctor.mapForm A).pairing.hom := by
  obtain ⟨r, hr⟩ := C.square b
  have heq : r.trans r = Homeomorph.vadd (α := C.W) b := by
    apply Homeomorph.ext
    intro x
    exact hr x
  have h := square_constantTransport_preserves M O C.W C.connected r
    (r.trans r).isProperMap A e
  dsimp only at h ⊢
  rw [heq] at h
  exact h

end Chart

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
