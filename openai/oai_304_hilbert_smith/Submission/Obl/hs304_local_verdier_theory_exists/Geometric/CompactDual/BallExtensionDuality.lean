-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/BallExtensionDuality.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallInteriorCompactDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ConstantComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open Dimension

noncomputable section

local instance ballExtensionDualityChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

attribute [local instance] unitBallCompact openDerivedExtensionAdditive

local instance ballExtensionDualityLC (n : ℕ) :
    LocallyCompactSpace (TopCat.of (Dimension.ballInteriorOpen n)) :=
  (Dimension.ballInteriorOpen n).isOpen.locallyCompactSpace

local instance ballExtensionDualityAdditive (n : ℕ) :
    (compactOpenExtension (Dimension.ballInteriorOpen n)).Additive :=
  openDerivedExtensionAdditive (Dimension.ballInteriorOpen n)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual global compact cohomology of the interior extension is the
computed actual compact cohomology line of the Euclidean open unit ball. -/
def ballInteriorExtensionCompactTopIso (n : ℕ) :
    compactDerivedSectionCohomology (⊤ : Opens (unitBallTop n))
        (ballInteriorExtensionLCComplex n) n ≅ ModuleCat.of ℝ ℝ := by
  let F := locallyConstantCompactDiagram (euclideanTop n) (n : ℤ)
  exact ((ballInteriorExtensionCompactDiagramIso n n).app ⊤).symm ≪≫
    F.mapIso (eqToIso (ballInteriorAmbientFunctor_top n)) ≪≫
    euclideanBallAmbientTopIso n (euclideanBallOpen n 0 1) ⟨0, 1, by norm_num, rfl⟩

/-- The actual top corestrictions of the interior extension into the whole
closed ball are invertible on a cofinal neighborhood family at EVERY point. -/
theorem ballInteriorExtensionCompactCorestrictionsBasis_isIso (n : ℕ) :
    ∀ (x : unitBallTop n) (V : Opens (unitBallTop n)), x ∈ V →
      ∃ U : Opens (unitBallTop n), x ∈ U ∧ U ≤ V ∧
        IsIso ((compactDerivedCohomologyDiagram (ballInteriorExtensionLCComplex n) n).map
          (homOfLE (show U ≤ ⊤ from le_top))) := by
  intro x V hxV
  obtain ⟨U, hxU, hUV, hc, hb, hne⟩ := ballInteriorAmbientFunctor_convex_basis n x V hxV
  let T := ballInteriorAmbientFunctor n
  let F := locallyConstantCompactDiagram (euclideanTop n) (n : ℤ)
  have hle : T.obj U ≤ T.obj ⊤ := leOfHom (T.map (homOfLE (show U ≤ ⊤ from le_top)))
  have hcTop : Convex ℝ (T.obj ⊤ : Set (euclideanTop n)) := by
    rw [ballInteriorAmbientFunctor_top]
    exact convex_ball _ _
  have hbTop : Bornology.IsBounded (T.obj ⊤ : Set (euclideanTop n)) := by
    rw [ballInteriorAmbientFunctor_top]
    exact Metric.isBounded_ball
  have hneTop : (T.obj ⊤ : Set (euclideanTop n)).Nonempty := by
    rw [ballInteriorAmbientFunctor_top]
    exact ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hmap : IsIso ((T ⋙ F).map (homOfLE (show U ≤ ⊤ from le_top))) := by
    change IsIso (F.map (T.map (homOfLE (show U ≤ ⊤ from le_top))))
    rw [show T.map (homOfLE (show U ≤ ⊤ from le_top)) = homOfLE hle from Subsingleton.elim _ _]
    exact boundedConvexOpenCorestriction_isIso n hle hc hb hne hcTop hbTop hneTop
  refine ⟨U, hxU, hUV, ?_⟩
  exact (NatIso.isIso_map_iff (ballInteriorExtensionCompactDiagramIso n n)
    (homOfLE (show U ≤ ⊤ from le_top))).mp hmap

/-- Every other compact-cohomology degree of the interior extension
vanishes on a cofinal neighborhood family, including at boundary points. -/
theorem ballInteriorExtensionCompactLocalVanishing (n : ℕ) (q : ℤ) (hq : q ≠ (n : ℤ)) :
    ∀ (x : unitBallTop n) (V : Opens (unitBallTop n)), x ∈ V →
      ∃ U : Opens (unitBallTop n), x ∈ U ∧ U ≤ V ∧
        IsZero (compactDerivedSectionCohomology U (ballInteriorExtensionLCComplex n) q) := by
  intro x V hxV
  obtain ⟨U, hxU, hUV, hc, hb, hne⟩ := ballInteriorAmbientFunctor_convex_basis n x V hxV
  let W := (ballInteriorAmbientFunctor n).obj U
  have hz : IsZero ((locallyConstantCompactDiagram (euclideanTop n) q).obj W) :=
    (boundedConvexOpenCompactCohomology_isZero n W W.isOpen hc hb hne q hq).of_iso
      (ambientConstantCompactCohomologyIso W q)
  exact ⟨U, hxU, hUV, hz.of_iso ((ballInteriorExtensionCompactDiagramIso n q).app U).symm⟩

/-- The full native compact dual of the ACTUAL interior constant extended
by zero is the constant whole closed-ball line, in degree -n. -/
def rawDerivedBallInteriorExtensionLCIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (ballInteriorExtensionLCComplex n)) ≅
      (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
        (realConstant (unitBallTop n)) := by
  refine rawDerivedCompactDualConstantSingleIso (ballInteriorExtensionLCComplex n) (-(n : ℤ))
    ?_ ?_ ?_
  · simpa only [neg_neg] using ballInteriorExtensionCompactTopIso n
  · change ∀ (x : unitBallTop n) (V : Opens (unitBallTop n)), x ∈ V →
      ∃ U : Opens (unitBallTop n), x ∈ U ∧ U ≤ V ∧
        IsIso ((compactDerivedCohomologyDiagram (ballInteriorExtensionLCComplex n) (- -(n : ℤ))).map
          (homOfLE (show U ≤ ⊤ from le_top)))
    rw [neg_neg]
    exact ballInteriorExtensionCompactCorestrictionsBasis_isIso n
  · intro s hs
    exact ballInteriorExtensionCompactLocalVanishing n (-s) (by omega)

/-- The literal real-constant interior sheaf extended by zero, in degree zero. -/
abbrev ballInteriorExtensionRealComplex (n : ℕ) : DerivedCategory.Plus (RealSheaf (unitBallTop n)) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) 0).obj
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
      (realConstant (TopCat.of (Dimension.ballInteriorOpen n))))

/-- The same actual dual-object result for the literal sheafification
constants used by the frozen geometric theory. -/
def rawDerivedBallInteriorExtensionRealIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (ballInteriorExtensionRealComplex n)) ≅
      (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
        (realConstant (unitBallTop n)) := by
  letI : (compactOpenExtension (Dimension.ballInteriorOpen n)).Additive :=
    openDerivedExtensionAdditive (Dimension.ballInteriorOpen n)
  let e := (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) 0).mapIso
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).mapIso
      (constantSheafLocallyConstantIso ℝ (TopCat.of (Dimension.ballInteriorOpen n))))
  exact (rawDerivedCompactDual.mapIso e.op).symm ≪≫ rawDerivedBallInteriorExtensionLCIso n

/-- The second model also uses the literal native total-derived open
extension, rather than requiring an independently chosen extension carrier. -/
def rawDerivedBallInteriorNativeExtensionIso (n : ℕ) :
    rawDerivedCompactDual.obj (op
      ((compactOpenExtension (Dimension.ballInteriorOpen n)).rightDerivedFunctorPlus.obj
        (realConstantComplex (TopCat.of (Dimension.ballInteriorOpen n))))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
        (realConstant (unitBallTop n)) := by
  let U := Dimension.ballInteriorOpen n
  let E := compactOpenExtension U
  letI : E.Additive := openDerivedExtensionAdditive U
  letI : E.PreservesHomology := openExtensionByZero_exact ℝ
    (openInclusion U) (openInclusion_isOpenEmbedding U)
  let e := exactDerivedSingleIso E 0 (realConstant (TopCat.of U))
  exact (rawDerivedCompactDual.mapIso e.op).symm ≪≫ rawDerivedBallInteriorExtensionRealIso n

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
