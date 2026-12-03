import Submission.Obl.hs304_local_orientation_underlying_normalization.Assembly
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantTransport
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars
import Submission.Obl.hs304_local_orientation_underlying_normalization.FormCalculus

/-!
# The square scalar family

For every proper self-map datum we choose, when it exists, a nonzero real `c`
such that the transported pairing of every symmetric form on a presentation of
the actual real constant complex is `c * c` times the pairing conjugated by the
canonical constant transport. For a square `r ∘ r` of a homeomorphism of a
connected space such a `c` exists: the scalar of `r ∘ r` is the square of the
scalar of `r` times the square of the discrepancy between the composite
transport and the canonical one, and it does not depend on the presentation.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304FiniteConstantForms

noncomputable section

local instance squareDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance squareAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance squareLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The scalar normalization at a self-map datum, required uniformly for every
symmetric form whose object is a presentation of the actual constant complex. -/
def EndoGood (X : TestSpace) (f : C(X.top, X.top)) (hf : IsProperMap f) (c : ℝ) : Prop :=
  ∀ (hconst : IsIso (canonicalConstantPush (TopCat.ofHom f))) (π : (M.duality X).Form)
    (e : (localInclusion (L X)).obj π.obj ≅ realConstantComplex X.top),
    mapPairing (M.proper X X f hf).toDualityFunctor π =
      (c * c) • formConj π (constantTransport M f hf hconst π.obj π.obj e e)

/-- A nonzero scalar normalizing a self-map datum, when one exists, and `1` otherwise. -/
def endoScalar (X : TestSpace) (f : C(X.top, X.top)) (hf : IsProperMap f) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, c ≠ 0 ∧ EndoGood M X f hf c then h.choose else 1

theorem endoScalar_ne_zero (X : TestSpace) (f : C(X.top, X.top)) (hf : IsProperMap f) :
    endoScalar M X f hf ≠ 0 := by
  unfold endoScalar
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_ne_zero

theorem endoScalar_spec (X : TestSpace) (f : C(X.top, X.top)) (hf : IsProperMap f)
    (h : ∃ c : ℝ, c ≠ 0 ∧ EndoGood M X f hf c) :
    EndoGood M X f hf (endoScalar M X f hf) := by
  unfold endoScalar
  rw [dite_eq_left h]
  exact h.choose_spec.2

/-- For the square of a homeomorphism of a connected space, one nonzero scalar
normalizes every presentation of the actual constant complex at once. -/
theorem exists_endoGood_square {X : TestSpace} [ConnectedSpace X.top] (r : X.top ≃ₜ X.top)
    (f : C(X.top, X.top)) (hf : IsProperMap f)
    (hfr : f = (r : C(X.top, X.top)).comp (r : C(X.top, X.top)))
    (hconst : IsIso (canonicalConstantPush (TopCat.ofHom f))) :
    ∃ c : ℝ, c ≠ 0 ∧ EndoGood M X f hf c := by
  classical
  by_cases hex : ∃ π : (M.duality X).Form,
      Nonempty ((localInclusion (L X)).obj π.obj ≅ realConstantComplex X.top)
  swap
  · refine ⟨1, one_ne_zero, ?_⟩
    intro hconst' π e
    exact absurd ⟨π, ⟨e⟩⟩ hex
  obtain ⟨π₀, ⟨e₀⟩⟩ := hex
  have hA : IsScalarObject π₀.obj := fun g => localConstant_end_scalar (L X) π₀.obj e₀ g
  have hr : IsProperMap (r : C(X.top, X.top)) := r.isProperMap
  have hconst_r : IsIso (canonicalConstantPush (TopCat.ofHom (r : C(X.top, X.top)))) :=
    M.homeoConstantIso X X r
  subst hfr
  obtain ⟨ψ⟩ := M.properComposition X X X r r hr hr hf
  let tr := constantTransport M (r : C(X.top, X.top)) hr hconst_r π₀.obj π₀.obj e₀ e₀
  let tf := constantTransport M _ hf hconst π₀.obj π₀.obj e₀ e₀
  obtain ⟨c, hc⟩ := exists_square_scalar (M.linear X) (M.proper X X r hr).toDualityFunctor
    (M.proper X X _ hf).toDualityFunctor (M.properLinear X X r hr) ψ π₀ tr tf hA
  have hc0 : c ≠ 0 := by
    intro h0
    apply localConstant_id_ne_zero (L X) π₀.obj e₀
    have hz : ((M.proper X X _ hf).toDualityFunctor.mapForm π₀).pairing.hom = 0 := by
      rw [mapForm_pairing_hom, hc, h0, zero_mul, zero_smul]
    have h1 : (𝟙 ((M.proper X X _ hf).functor.obj π₀.obj) : _ ⟶ _) = 0 := by
      have h := ((M.proper X X _ hf).toDualityFunctor.mapForm π₀).pairing.hom_inv_id
      rw [hz, zero_comp] at h
      exact h.symm
    calc 𝟙 π₀.obj = tf.inv ≫ 𝟙 _ ≫ tf.hom := by simp
      _ = 0 := by rw [h1]; simp
  refine ⟨c, hc0, ?_⟩
  intro hconst' π e
  let θ := constantChangeIso π₀.obj π.obj e₀ e
  have hnat := constantTransport_naturality M _ hf hconst' π₀.obj π.obj e₀ e
  refine mapPairing_transport (M.proper X X _ hf).toDualityFunctor (M.properLinear X X _ hf)
    π₀ π θ tf _ ?_ hA (c * c) hc
  calc (constantTransport M _ hf hconst' π.obj π.obj e e).hom
      = (M.proper X X _ hf).functor.map θ.inv ≫ ((M.proper X X _ hf).functor.map θ.hom ≫
          (constantTransport M _ hf hconst' π.obj π.obj e e).hom) := by
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
    _ = (M.proper X X _ hf).functor.map θ.inv ≫ tf.hom ≫ θ.hom := by
        rw [hnat]

/-- The scalar family on all proper-map data: the self-map scalar on self-maps,
and `1` between distinct test spaces. -/
def squareScalar (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f) : ℝ := by
  classical
  exact if h : X = Y then
    endoScalar M X (cast (congrArg (fun Z : TestSpace => C(X.top, Z.top)) h.symm) f)
      (by subst h; exact hf)
  else 1

theorem squareScalar_ne_zero (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    squareScalar M X Y f hf ≠ 0 := by
  unfold squareScalar
  split_ifs with h
  · exact endoScalar_ne_zero M _ _ _
  · exact one_ne_zero

theorem squareScalar_self (X : TestSpace) (f : C(X.top, X.top)) (hf : IsProperMap f) :
    squareScalar M X X f hf = endoScalar M X f hf := by
  unfold squareScalar
  rw [dite_eq_left rfl]
  rfl

/-- The square scalar family satisfies the normalization required by
`orientationTransport_of_scalar_family`. -/
theorem squareScalar_condition : SquareScalarCondition M (squareScalar M) := by
  intro U hU r hr
  have : ConnectedSpace (TestSpace.euclideanOpen (2 * j + 3) U).top :=
    isConnected_iff_connectedSpace.mp hU
  have hconst := M.homeoConstantIso (TestSpace.euclideanOpen (2 * j + 3) U)
    (TestSpace.euclideanOpen (2 * j + 3) U) (r.trans r)
  have hex := exists_endoGood_square M (X := TestSpace.euclideanOpen (2 * j + 3) U) r
    ((r.trans r : U ≃ₜ U) : C(U, U)) hr (by ext x; rfl) hconst
  have hspec := endoScalar_spec M _ _ hr hex hconst (localPositiveLine M U).toForm
    (finiteRealIso M U)
  rw [squareScalar_self, pow_two, canonicalHomeoIso_eq_constantTransport]
  exact hspec.symm

/-- The normalized proper underlying comparisons: each one is the given one
multiplied by its square scalar. -/
def normalizedUnderlying (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (M.proper X Y f hf).functor ⋙ localInclusion (L Y) ≅
      localInclusion (L X) ⋙ derivedPush (TopCat.ofHom f) :=
  rescaleIso (squareScalar M X Y f hf) (squareScalar_ne_zero M X Y f hf)
    (M.properUnderlying X Y f hf)

/-- Orientation transport for the literal update of `properUnderlying` by the
normalized comparisons. -/
theorem normalizedUnderlying_orientationTransport :
    Nonempty (OrientationTransport j L
      (rescaledTheory M (squareScalar M) (squareScalar_ne_zero M))) :=
  orientationTransport_of_scalar_family M (squareScalar M) (squareScalar_ne_zero M)
    (squareScalar_condition M)

end
end Submission.Obl.hs304_local_orientation_underlying_normalization
