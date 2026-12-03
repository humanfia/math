import Submission.Obl.hs304_regular_ball_global_form_normalization.FiniteGlobalModels
import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction

/-! Finite middle and three-part model realization for the actual sphere chart. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

local instance sphereFiniteDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sphereFiniteTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sphereFiniteLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sphereFiniteRestrictionAdditive {j : ℕ} (T : Geometry j) (U : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) :
    (restriction T U k hk).functor.Additive := by
  letI := (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).additive
  letI := (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).additive
  change ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor ⋙
    (T.localTheory.restrict (TestSpace.sphere (2 * j + 3)) U k hk).functor).Additive
  infer_instance

local instance sphereFiniteConstantsFull {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    [PreconnectedSpace U] [Nonempty U] : (T.localTheory.finiteConstants U).Full := by
  constructor
  intro V W f
  exact Submission.Obl.hs304_regular_ball_middle_duality.finiteConstants_map_surjective
    T.localTheory U (Classical.choice inferInstance) f

local instance sphereFiniteConstantsFaithful {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) [Nonempty U] :
    (T.localTheory.finiteConstants U).Faithful :=
  Functor.Faithful.of_comp_iso (Submission.Lib.HS304MiddleDuality.finiteConstantsMiddleStalkIso
    T.localTheory U (Classical.choice (inferInstance : Nonempty U) : U))

/-- The actual restricted orientation has exactly the actual finite constant
line as its underlying object. Its pairing is retained for signed comparison. -/
def sphereOrientationFiniteLineIso {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) :
    (T.localTheory.finiteConstants U).obj realLine ≅
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm T.orientation).obj := by
  let X := TestSpace.sphere (2 * j + 3)
  let V := TestSpace.euclideanOpen (2 * j + 3) U
  let R := Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X V k hk
  let e : ((restriction T V k hk).functor.obj T.orientation.obj).obj ≅
      realConstantComplex V.top :=
    ((Submission.Obl.hs304_compact_source_germ_calculus.germFunctorIso T X V k hk).app
      T.orientation.obj) ≪≫ R.functor.mapIso T.orientationIso ≪≫
      Submission.Obl.hs304_verdier_sphere_line.restrictionConstantIso k hk R
  exact (localInclusion (T.localData V)).preimageIso
    (finiteRealIso T.localTheory U ≪≫ e.symm)

/-- Any actual finite middle form on a nonempty connected sphere chart is
isometric to the restriction of an actual global sphere model. -/
theorem finite_middle_sphere_global_model {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) [PreconnectedSpace U] (x : U)
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (V : FGModuleCat.{0} ℝ) (eA : (T.localTheory.finiteConstants U).obj V ≅ A.obj) :
    ∃ B : Model (TestCategory (TestSpace.sphere (2 * j + 3)).top),
      Nonempty (A.Isometry ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm
        (B.form _ T.orientation))) := by
  letI : Nonempty U := ⟨x⟩
  exact finite_constant_global_model T.localTheory U
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk) T.orientation
    (sphereOrientationFiniteLineIso T U k hk) A V eA

/-- The precise actual decomposition left by graded local formality and
vanishing of the noncomplementary graded pairing blocks. -/
structure SphereThreePartPresentation {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form) where
  negative : TestCategory (TestSpace.sphere (2 * j + 3)).top
  positive : LocalCategory (T.localData (TestSpace.euclideanOpen (2 * j + 3) U))
  middle : FGModuleCat.{0} ℝ
  splitting : (((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj
    negative) ⊞ positive) ⊞ (T.localTheory.finiteConstants U).obj middle ≅ A.obj
  middle_cross_left : biprod.inl ≫ (Form.transport A splitting).pairing.hom ≫
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map biprod.inr = 0
  middle_cross_right : biprod.inr ≫ (Form.transport A splitting).pairing.hom ≫
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map biprod.inl = 0
  negative_isotropic : (biprod.inl ≫ biprod.inl :
      (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj negative ⟶ _) ≫
    (Form.transport A splitting).pairing.hom ≫
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
      (biprod.inl ≫ biprod.inl) = 0
  positive_isotropic : (biprod.inr ≫ biprod.inl : positive ⟶ _) ≫
    (Form.transport A splitting).pairing.hom ≫
    (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
      (biprod.inr ≫ biprod.inl) = 0

/-- An actual three-part presentation on a connected chart gives the actual
global model and a pairing-preserving local isomorphism to its restriction. -/
theorem sphere_model_of_three_part {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) [PreconnectedSpace U] (x : U)
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (P : SphereThreePartPresentation T U k hk A) :
    ∃ B : Model (TestCategory (TestSpace.sphere (2 * j + 3)).top),
      Nonempty (A.Isometry ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm
        (B.form _ T.orientation))) := by
  letI : Nonempty U := ⟨x⟩
  exact three_part_global_model T.localTheory U
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk) T.orientation
    (sphereOrientationFiniteLineIso T U k hk) A P.negative P.positive P.middle
    P.splitting P.middle_cross_left P.middle_cross_right P.negative_isotropic P.positive_isotropic

/-- The actual global sphere model supplies both the global integral Witt
coordinate and the actual local isometry required in normalization. -/
theorem normalization_on_chart_of_three_part {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) [PreconnectedSpace U] (x : U)
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (P : SphereThreePartPresentation T U k hk
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A)) :
    ∃ (B : (T.duality (TestSpace.sphere (2 * j + 3))).Form) (s : ℤ),
      wittClass _ B = s • sphereUnit T ∧
      Nonempty (((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A).Isometry
        ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm B)) := by
  obtain ⟨B, hB⟩ := sphere_model_of_three_part T U x k hk _ P
  exact witnesses_of_model_isometry T _ k hk A B hB

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
