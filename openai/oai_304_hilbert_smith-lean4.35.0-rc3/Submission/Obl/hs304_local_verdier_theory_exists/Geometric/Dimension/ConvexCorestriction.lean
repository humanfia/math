-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexCorestriction.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexOpenCompact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallCorestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance convexCorestrictionChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual top compact corestriction of any nonempty bounded convex
Euclidean open into Euclidean space is invertible. A round ball inside
supplies a nonzero factorization between the two computed scalar lines. -/
theorem boundedConvexOpenCorestriction_to_top_isIso (n : ℕ)
    (U : Opens (euclideanTop n)) (hc : Convex ℝ (U : Set (euclideanTop n)))
    (hb : Bornology.IsBounded (U : Set (euclideanTop n)))
    (hne : (U : Set (euclideanTop n)).Nonempty) :
    IsIso ((locallyConstantCompactDiagram (euclideanTop n) n).map
      (homOfLE (show U ≤ ⊤ from le_top))) := by
  let F := locallyConstantCompactDiagram (euclideanTop n) (n : ℤ)
  let eU : F.obj U ≅ ModuleCat.of ℝ ℝ :=
    ambientConstantCompactCohomologyIso U n ≪≫
      boundedConvexOpenCompactTopIso n U U.isOpen hc hb hne
  let eTop : F.obj ⊤ ≅ ModuleCat.of ℝ ℝ := euclideanCompactTopIso n
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let V := euclideanBallOpen n x ε
  have hVU : V ≤ U := hεU
  letI := euclideanBallCorestriction_to_top_isIso n V ⟨x, ε, hε, rfl⟩
  have hcomp : F.map (homOfLE hVU) ≫ F.map (homOfLE (show U ≤ ⊤ from le_top)) =
      F.map (homOfLE (show V ≤ ⊤ from le_top)) := by
    rw [← F.map_comp]
    rfl
  apply moduleLine_isIso_of_ne_zero eU eTop
  intro h
  have hV : F.map (homOfLE (show V ≤ ⊤ from le_top)) = 0 := by
    rw [← hcomp, h, comp_zero]
  let eV := asIso (F.map (homOfLE (show V ≤ ⊤ from le_top)))
  have hi : 𝟙 (F.obj ⊤) = 0 := by
    rw [← eV.inv_hom_id, show eV.hom = 0 from hV, comp_zero]
  have hh := congrArg (fun f : F.obj ⊤ ⟶ F.obj ⊤ => eTop.hom (f (eTop.inv 1))) hi
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hh)

/-- The same actual map is invertible for every inclusion of nonempty
bounded convex opens, by their factorization into Euclidean space. -/
theorem boundedConvexOpenCorestriction_isIso (n : ℕ)
    {U V : Opens (euclideanTop n)} (hUV : U ≤ V)
    (hcU : Convex ℝ (U : Set (euclideanTop n)))
    (hbU : Bornology.IsBounded (U : Set (euclideanTop n)))
    (hneU : (U : Set (euclideanTop n)).Nonempty)
    (hcV : Convex ℝ (V : Set (euclideanTop n)))
    (hbV : Bornology.IsBounded (V : Set (euclideanTop n)))
    (hneV : (V : Set (euclideanTop n)).Nonempty) :
    IsIso ((locallyConstantCompactDiagram (euclideanTop n) n).map (homOfLE hUV)) := by
  exact homogeneousLineDiagram_map_isIso
    (locallyConstantCompactDiagram (euclideanTop n) n)
    (fun W => Convex ℝ (W : Set (euclideanTop n)) ∧
      Bornology.IsBounded (W : Set (euclideanTop n)) ∧ (W : Set (euclideanTop n)).Nonempty)
    (fun W hW => boundedConvexOpenCorestriction_to_top_isIso n W hW.1 hW.2.1 hW.2.2)
    hUV ⟨hcU, hbU, hneU⟩ ⟨hcV, hbV, hneV⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
