import Submission.Obl.hs304_regular_ball_global_form_normalization.RegularChart
import Submission.Obl.hs304_regular_ball_global_form_normalization.ChartTopology
import Submission.Obl.hs304_regular_ball_global_form_normalization.ConstantGradedRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping
import Submission.Lib.HS304CompactSourceFunctors.OpenComparisons

/-! Finite graded local formality on an actual smaller Euclidean chart ball. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Lib.HS304TestTopology Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance chartFormalityDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartFormalityDerivedSite (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{0} ℝ)) := derivedChoice (TopCat.of Y)
local instance chartFormalityTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartFormalityLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance chartFormalityAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance chartFormalityCoefficientAdditive {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).Additive where
  map_add := by intro F G f g; rfl

/-- Restricting the actual local representative once more computes the
actual representative in the composed sphere chart. -/
def chartRestrictionUnderlyingIso {j : ℕ} (T : Geometry j) (U V : TestSpace)
    (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k) (i : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top) :
    (openSheafRestriction i hi).rightDerivedFunctorPlus.obj
        ((restriction T U k hk).functor.obj A).obj ≅
      ((restriction T V (k.comp i) (hk.comp hi)).functor.obj A).obj :=
  (openSheafRestriction i hi).rightDerivedFunctorPlus.mapIso
      ((Submission.Obl.hs304_compact_source_germ_calculus.germFunctorIso T _ U k hk).app A) ≪≫
    (Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestrictionComposition
      _ U V k i hk hi (hk.comp hi)).app A.obj ≪≫
    ((Submission.Obl.hs304_compact_source_germ_calculus.germFunctorIso T _ V
      (k.comp i) (hk.comp hi)).app A).symm

/-- A frozen regular chart hypothesis gives an actual finite constant graded
presentation of the actual restricted object on a smaller round chart ball.
The ball remains centered at the chosen point of the original chart. -/
theorem regularOn_formal_on_ball {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (hA : RegularOn k hk A.obj) (x : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ∃ (r : ℝ) (_hr : 0 < r)
      (hVU : (⟨Metric.ball x.val r, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) ≤ U),
      let V := TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
      let i := euclideanOpenInclusion U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      let hi := euclideanOpenInclusion_open U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      Set.range (k.comp i) ⊆ Set.range k ∧
      ∃ (I : ℤ → Type) (_hI : ∀ r, Fintype (I r)) (S : Finset ℤ)
        (hIS : ∀ r, r ∉ S → IsEmpty (I r)),
        Nonempty (DerivedCategory.Plus.Q.obj (constantGradedPlus V.top I S hIS) ≅
          ((restriction T V (k.comp i) (hk.comp hi)).functor.obj A).obj) := by
  let U' := TestSpace.euclideanOpen (2 * j + 3) U
  let A' := ((restriction T U' k hk).functor.obj A).obj
  obtain ⟨N, hNtop, hxN, I, hI, S, hIS, ⟨eN⟩⟩ :=
    regular_derived_formal_near A' ⊤ (regularOn_restriction_regOn T U' k hk A hA)
      x (by trivial)
  obtain ⟨r, hr, hVU, hVN⟩ := exists_ball_refinement U N x hxN
  let V := TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
  let i := euclideanOpenInclusion U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
  let hi := euclideanOpenInclusion_open U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
  let N' := openSpace U' N
  let n := neighbourhoodInclusion U' N
  let hn := neighbourhoodInclusion_open U' N
  let g : C(V.top, N'.top) := neighbourhoodFactor N i hVN
  let hg := neighbourhoodFactor_open N i hVN hi
  let Fg := (openSheafRestriction g hg).rightDerivedFunctorPlus
  have ecomp : Fg.obj ((coefficientRestriction ℝ N).rightDerivedFunctorPlus.obj A') ≅
      (openSheafRestriction i hi).rightDerivedFunctorPlus.obj A' :=
    (Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestrictionComposition
      U' N' V n g hn hg hi).app A'
  refine ⟨r, hr, hVU, (chart_comp_range k hk i hi).2, I, hI, S, hIS, ⟨?_⟩⟩
  exact (derivedRestrictionConstantGradedIso g hg I S hIS).symm ≪≫
    Fg.mapIso eN ≪≫ ecomp ≪≫ chartRestrictionUnderlyingIso T U' V k hk i hi A

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
