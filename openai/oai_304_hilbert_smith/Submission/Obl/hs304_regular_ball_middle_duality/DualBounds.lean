import Submission.Obl.hs304_regular_ball_middle_duality.Pure

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance boundsDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance boundsLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance boundsLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- Exact local duality reverses the cohomological interval of every regular
object. The induction uses its canonical finite Postnikov tower. -/
theorem dual_regular_interval (a : ℤ) (n : ℕ)
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    [A.obj.IsGE a] [A.obj.IsLE (a + n - 1)] (hA : Regular _ A.obj) :
    let DA := (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A
    DA.obj.IsGE (-(a + n - 1)) ∧ DA.obj.IsLE (-a) ∧ Regular _ DA.obj := by
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  let t := DerivedCategory.Plus.TStructure.t (C := RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top)
  let I := localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))
  letI : D.functor.Additive := D.additive
  change (D.obj A).obj.IsGE (-(a + n - 1)) ∧ (D.obj A).obj.IsLE (-a) ∧
    Regular _ (D.obj A).obj
  induction n generalizing A with
  | zero =>
      have hz : IsZero A.obj := by
        rw [IsZero.iff_id_eq_zero]
        exact t.zero (𝟙 A.obj) (a + (0 : ℕ) - 1) a (by omega)
      have hzA : IsZero A := IsZero.of_full_of_faithful_of_isZero I A hz
      have hzD : IsZero (D.obj A).obj := I.map_isZero (D.functor.map_isZero hzA.op)
      exact ⟨t.isGE_of_isZero hzD _, t.isLE_of_isZero hzD _,
        fun r => finiteConstant_of_isZero
          ((DerivedCategory.Plus.homologyFunctor _ r).map_isZero hzD)⟩
  | succ n ih =>
      let b : ℤ := a + n
      have hb : a + (n + 1 : ℕ) - 1 = b := by dsimp [b]; omega
      have : A.obj.IsLE b := by simpa only [hb] using (inferInstance : A.obj.IsLE (a + (n + 1 : ℕ) - 1))
      rw [hb]
      let A' : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory :=
        ⟨A, hA⟩
      let Y := (localTruncLT M U b).obj A'
      let Z := (localTruncGE M U b).obj A'
      have : Y.obj.IsGE a := by change t.IsGE ((t.truncLT b).obj A.obj) a; infer_instance
      have : Y.obj.IsLE (a + n - 1) := by
        change t.IsLE ((t.truncLT b).obj A.obj) (a + n - 1)
        exact t.isLE_truncLT_obj _ b _ (by dsimp [b]; omega)
      have : Z.obj.IsGE b := by change t.IsGE ((t.truncGE b).obj A.obj) b; infer_instance
      have : Z.obj.IsLE b := by change t.IsLE ((t.truncGE b).obj A.obj) b; infer_instance
      have hY : Regular _ Y.obj := regular_truncLT hA b
      have hZ : Regular _ Z.obj := regular_truncGE hA b
      obtain ⟨hYDGE, hYDLE, hYD⟩ := ih Y hY
      have hYDGE' : (D.obj Y).obj.IsGE (-(b - 1)) := by simpa only [b] using hYDGE
      obtain ⟨hZDGE, hZDLE, hZD⟩ := dual_pure_regular M U Z b hZ
      let T := localTruncTriangle M U b A'
      have hT := localTruncTriangle_distinguished M U b A'
      let TD := D.dualTriangle T
      have hTD : TD ∈ distTriang _ := (M.exact _).1 T hT
      let E := I.mapTriangle.obj TD
      have hE : E ∈ distTriang _ := I.map_distinguished TD hTD
      have hE₁LE : t.IsLE E.obj₁ (-b) := hZDLE
      have hE₃GE : t.IsGE E.obj₃ (-(b - 1)) := hYDGE'
      have hGE : (D.obj A).obj.IsGE (-b) :=
        t.isGE₂ E hE (-b) hZDGE
          (t.isGE_of_ge _ (-b) (-(b - 1)) (by omega))
      have hLE : (D.obj A).obj.IsLE (-a) :=
        t.isLE₂ E hE (-a)
          (t.isLE_of_le _ (-b) (-a) (by dsimp [b]; omega)) hYDLE
      refine ⟨hGE, hLE, ?_⟩
      intro r
      by_cases hr : r ≤ -b
      · have hf := homology_mor₁_isIso E hE r
          (DerivedCategory.Plus.isZero_homology_of_isGE (D.obj Y).obj (-(b - 1))
            (r - 1) (by omega))
          (DerivedCategory.Plus.isZero_homology_of_isGE (D.obj Y).obj (-(b - 1))
            r (by omega))
        exact finiteConstant_of_iso
          (@asIso _ _ _ _ ((DerivedCategory.Plus.homologyFunctor _ r).map E.mor₁) hf)
          (hZD r)
      · have hf := homology_mor₂_isIso E hE r
          (DerivedCategory.Plus.isZero_homology_of_isLE (D.obj Z).obj (-b) r (by omega))
          (DerivedCategory.Plus.isZero_homology_of_isLE (D.obj Z).obj (-b) (r + 1) (by omega))
        exact finiteConstant_of_iso
          (@asIso _ _ _ _ ((DerivedCategory.Plus.homologyFunctor _ r).map E.mor₂) hf).symm
          (hYD r)

/-- The interval form with arbitrary integer endpoints. -/
theorem dual_regular_bounded
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (hA : Regular _ A.obj) (a b : ℤ) (hab : a ≤ b)
    [A.obj.IsGE a] [A.obj.IsLE b] :
    let DA := (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A
    DA.obj.IsGE (-b) ∧ DA.obj.IsLE (-a) ∧ Regular _ DA.obj := by
  let n := (b - a + 1).toNat
  have hn : a + n - 1 = b := by dsimp [n]; omega
  have : A.obj.IsLE (a + n - 1) := by rw [hn]; infer_instance
  simpa only [hn] using dual_regular_interval M U a n A hA

/-- On regular objects, local duality sends a lower cohomological bound to
the opposite upper bound. -/
theorem dual_isLE_of_isGE
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (hA : Regular _ A.obj) (a : ℤ) [A.obj.IsGE a] :
    ((M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A).obj.IsLE (-a) := by
  obtain ⟨c, b, hc, hb⟩ := local_bounds _ A
  have : A.obj.IsLE (max a b) :=
    DerivedCategory.Plus.TStructure.t.isLE_of_le A.obj b (max a b) (le_max_right _ _)
  exact (dual_regular_bounded M U A hA a (max a b) (le_max_left _ _)).2.1

/-- On regular objects, local duality sends an upper cohomological bound to
the opposite lower bound. -/
theorem dual_isGE_of_isLE
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (hA : Regular _ A.obj) (b : ℤ) [A.obj.IsLE b] :
    ((M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A).obj.IsGE (-b) := by
  obtain ⟨a, c, ha, hc⟩ := local_bounds _ A
  have : A.obj.IsGE (min a b) :=
    DerivedCategory.Plus.TStructure.t.isGE_of_ge A.obj (min a b) a (min_le_left _ _)
  exact (dual_regular_bounded M U A hA (min a b) b (min_le_right _ _)).1

/-- The regular local domain is stable under the supplied actual duality. -/
theorem dual_regular
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (hA : Regular _ A.obj) :
    Regular _ ((M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A).obj := by
  obtain ⟨a, b, ha, hb⟩ := local_bounds _ A
  have : A.obj.IsLE (max a b) :=
    DerivedCategory.Plus.TStructure.t.isLE_of_le A.obj b (max a b) (le_max_right _ _)
  exact (dual_regular_bounded M U A hA a (max a b) (le_max_left _ _)).2.2

end
end Submission.Obl.hs304_regular_ball_middle_duality
