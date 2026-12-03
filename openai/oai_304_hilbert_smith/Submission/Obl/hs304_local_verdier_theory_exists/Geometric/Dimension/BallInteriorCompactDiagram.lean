-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/BallInteriorCompactDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConstantOpenDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexCorestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenExtensionDiagram

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance ballInteriorDiagramChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

attribute [local instance] unitBallCompact openDerivedExtensionAdditive

local instance ballInteriorDiagramLC (n : ℕ) :
    LocallyCompactSpace (TopCat.of (Dimension.ballInteriorOpen n)) :=
  (Dimension.ballInteriorOpen n).isOpen.locallyCompactSpace

/-- The actual inclusion of the closed ball's open interior into Euclidean space. -/
def ballInteriorAmbient (n : ℕ) : TopCat.of (Dimension.ballInteriorOpen n) ⟶ euclideanTop n :=
  (TopCat.isoOfHomeo (ballInteriorHomeomorph n)).hom ≫ openInclusion (euclideanBallOpen n 0 1)

theorem ballInteriorAmbient_isOpenEmbedding (n : ℕ) : IsOpenEmbedding (ballInteriorAmbient n) :=
  (openInclusion_isOpenEmbedding (euclideanBallOpen n 0 1)).comp
    (ballInteriorHomeomorph n).isOpenEmbedding

/-- Restrict an actual ball open to the interior, then view it in Euclidean space. -/
def ballInteriorAmbientFunctor (n : ℕ) : Opens (unitBallTop n) ⥤ Opens (euclideanTop n) :=
  Opens.map (openInclusion (Dimension.ballInteriorOpen n)) ⋙
    (ballInteriorAmbient_isOpenEmbedding n).functor

theorem ballInteriorAmbientFunctor_top (n : ℕ) :
    (ballInteriorAmbientFunctor n).obj ⊤ = euclideanBallOpen n 0 1 := by
  ext x
  change (∃ z : Dimension.ballInteriorOpen n, z.val ∈ (⊤ : Opens (unitBallTop n)) ∧
    ballInteriorAmbient n z = x) ↔ x ∈ Metric.ball (0 : Hemisphere.E n) 1
  constructor
  · rintro ⟨z, _, rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨⟨x, Metric.ball_subset_closedBall hx⟩, hx⟩, trivial, rfl⟩

/-- Round neighborhoods relative to the closed ball. -/
def ballRelativeOpen (n : ℕ) (x : unitBallTop n) (ε : ℝ) : Opens (unitBallTop n) :=
  ⟨Subtype.val ⁻¹' Metric.ball x.val ε, Metric.isOpen_ball.preimage continuous_subtype_val⟩

theorem ballInteriorAmbientFunctor_relativeBall (n : ℕ) (x : unitBallTop n) (ε : ℝ) :
    (ballInteriorAmbientFunctor n).obj (ballRelativeOpen n x ε) =
      ⟨Metric.ball (0 : Hemisphere.E n) 1 ∩ Metric.ball x.val ε,
        Metric.isOpen_ball.inter Metric.isOpen_ball⟩ := by
  ext y
  change (∃ z : Dimension.ballInteriorOpen n, z.val.val ∈ Metric.ball x.val ε ∧
    ballInteriorAmbient n z = y) ↔
      y ∈ Metric.ball (0 : Hemisphere.E n) 1 ∩ Metric.ball x.val ε
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, hz⟩
  · rintro ⟨hy, hyx⟩
    exact ⟨⟨⟨y, Metric.ball_subset_closedBall hy⟩, hy⟩, hyx, rfl⟩

/-- Every relative round neighborhood meets the actual open interior, even
at a boundary point; the interior is dense in the closed ball. -/
theorem ballInteriorAmbientFunctor_relativeBall_nonempty (n : ℕ) (x : unitBallTop n)
    (ε : ℝ) (hε : 0 < ε) :
    (((ballInteriorAmbientFunctor n).obj (ballRelativeOpen n x ε)) :
      Set (euclideanTop n)).Nonempty := by
  rw [ballInteriorAmbientFunctor_relativeBall]
  have hx : x.val ∈ closure (Metric.ball (0 : Hemisphere.E n) 1) := by
    rw [closure_ball (0 : Hemisphere.E n) (by norm_num : (1 : ℝ) ≠ 0)]
    exact x.property
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨y, hy, by simpa only [Metric.mem_ball, dist_comm] using hyx⟩

/-- A cofinal neighborhood family whose actual interior images are all
nonempty bounded convex Euclidean opens. -/
theorem ballInteriorAmbientFunctor_convex_basis (n : ℕ) (x : unitBallTop n)
    (V : Opens (unitBallTop n)) (hxV : x ∈ V) :
    ∃ U : Opens (unitBallTop n), x ∈ U ∧ U ≤ V ∧
      Convex ℝ (((ballInteriorAmbientFunctor n).obj U) : Set (euclideanTop n)) ∧
      Bornology.IsBounded (((ballInteriorAmbientFunctor n).obj U) : Set (euclideanTop n)) ∧
      ((((ballInteriorAmbientFunctor n).obj U) : Set (euclideanTop n))).Nonempty := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  refine ⟨ballRelativeOpen n x ε, Metric.mem_ball_self hε, hεV, ?_, ?_,
    ballInteriorAmbientFunctor_relativeBall_nonempty n x ε hε⟩
  · rw [ballInteriorAmbientFunctor_relativeBall]
    exact (convex_ball (0 : Hemisphere.E n) 1).inter (convex_ball x.val ε)
  · rw [ballInteriorAmbientFunctor_relativeBall]
    exact Metric.isBounded_ball.subset Set.inter_subset_left

/-- The actual degree-zero interior constant sheaf extended by zero. -/
abbrev ballInteriorExtensionLCComplex (n : ℕ) : DerivedCategory.Plus (RealSheaf (unitBallTop n)) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf (unitBallTop n)) 0).obj
    ((compactOpenExtension (Dimension.ballInteriorOpen n)).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of (Dimension.ballInteriorOpen n))))

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Compact cohomology of the actual interior extension, with ALL actual
corestrictions, is the Euclidean constant diagram restricted to the actual
interior images of opens in the closed ball. -/
def ballInteriorExtensionCompactDiagramIso (n : ℕ) (q : ℤ) :
    ballInteriorAmbientFunctor n ⋙ locallyConstantCompactDiagram (euclideanTop n) q ≅
      compactDerivedCohomologyDiagram (ballInteriorExtensionLCComplex n) q := by
  let U := Dimension.ballInteriorOpen n
  let E := compactOpenExtension U
  letI : E.Additive := openDerivedExtensionAdditive U
  letI : E.PreservesHomology := openExtensionByZero_exact ℝ
    (openInclusion U) (openInclusion_isOpenEmbedding U)
  exact Functor.isoWhiskerLeft (Opens.map (openInclusion U))
      (constantCompactOpenDiagramIso (ballInteriorAmbient n) (ballInteriorAmbient_isOpenEmbedding n) q) ≪≫
    openExtensionCompactDerivedCohomologyIso U (locallyConstantComplex (TopCat.of U)) q ≪≫
    (compactDerivedCohomologyDiagramFunctor (X := unitBallTop n) (K := ℝ) q).mapIso
      (exactDerivedSingleIso E 0 (locallyConstantModuleSheaf ℝ (TopCat.of U)))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
