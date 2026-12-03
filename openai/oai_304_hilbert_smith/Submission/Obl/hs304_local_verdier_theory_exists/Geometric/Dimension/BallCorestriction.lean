-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/BallCorestriction.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactHomeomorphismDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.AffineBallHomogeneity
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConstantCompactComparison
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.EuclideanBallCompact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.HomogeneousLineDiagram

/-! Actual compact-support corestriction is invertible between Euclidean balls in top degree. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

local instance ballCorestrictionChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

abbrev euclideanTop (n : ℕ) : TopCat.{0} := TopCat.of (EuclideanSpace ℝ (Fin n))

def euclideanBallOpen (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Opens (euclideanTop n) :=
  ⟨Metric.ball c r, Metric.isOpen_ball⟩

def IsEuclideanBall (n : ℕ) (U : Opens (euclideanTop n)) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ, 0 < r ∧ U = euclideanBallOpen n c r

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual ambient compact-support top group on each positive-radius ball. -/
def euclideanBallAmbientTopIso (n : ℕ) (U : Opens (euclideanTop n)) (hU : IsEuclideanBall n U) :
    (locallyConstantCompactDiagram (euclideanTop n) n).obj U ≅ ModuleCat.of ℝ ℝ := by
  apply Classical.choice
  obtain ⟨c, r, hr, rfl⟩ := hU
  exact ⟨ambientConstantCompactCohomologyIso (euclideanBallOpen n c r) n ≪≫
    euclideanBallCompactTopIso n c r hr⟩

/-- Every actual global compact cohomology class comes from one ball. -/
theorem euclideanConstantClass_supported_in_ball (n : ℕ) (q : ℤ)
    (c : (locallyConstantCompactDiagram (euclideanTop n) q).obj ⊤) :
    ∃ U : Opens (euclideanTop n), IsEuclideanBall n U ∧
      ∃ b : (locallyConstantCompactDiagram (euclideanTop n) q).obj U,
        (locallyConstantCompactDiagram (euclideanTop n) q).map
          (homOfLE (show U ≤ ⊤ from le_top)) b = c := by
  exact compactDerivedClass_supported_in_open (locallyConstantComplex (euclideanTop n)) 0
    (IsEuclideanBall n) (by
      intro C hC
      obtain ⟨r, hr, hCr⟩ := hC.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin n))
      exact ⟨euclideanBallOpen n 0 r, ⟨0, r, hr, rfl⟩, hCr⟩) q c

/-- Actual affine transport gives invertible squares between every two
ball-to-whole maps, with their actual derived corestrictions. -/
theorem euclideanBallDiagram_move (n : ℕ) (q : ℤ)
    (U V : Opens (euclideanTop n)) (hU : IsEuclideanBall n U) (hV : IsEuclideanBall n V) :
    ∃ a : (locallyConstantCompactDiagram (euclideanTop n) q).obj U ≅
        (locallyConstantCompactDiagram (euclideanTop n) q).obj V,
      ∃ b : (locallyConstantCompactDiagram (euclideanTop n) q).obj ⊤ ≅
        (locallyConstantCompactDiagram (euclideanTop n) q).obj ⊤,
      a.hom ≫ (locallyConstantCompactDiagram (euclideanTop n) q).map
          (homOfLE (show V ≤ ⊤ from le_top)) =
        (locallyConstantCompactDiagram (euclideanTop n) q).map
          (homOfLE (show U ≤ ⊤ from le_top)) ≫ b.hom := by
  obtain ⟨a, s, hs, rfl⟩ := hU
  obtain ⟨c, r, hr, rfl⟩ := hV
  let e : euclideanTop n ≃ₜ euclideanTop n := ballPairHomeomorph a s hs c r hr
  have he : (Opens.map (TopCat.isoOfHomeo e).hom).obj (euclideanBallOpen n c r) =
      euclideanBallOpen n a s := by
    apply SetLike.coe_injective
    exact ballPairHomeomorph_preimage a s hs c r hr
  exact diagram_move_of_reindexing_iso
    (locallyConstantCompactDiagram (euclideanTop n) q) (Opens.map (TopCat.isoOfHomeo e).hom)
    rfl (constantCompactHomeoDiagramIso e q) he

/-- Every actual ball-to-Euclidean-space top-degree compact corestriction is invertible. -/
theorem euclideanBallCorestriction_to_top_isIso (n : ℕ) (U : Opens (euclideanTop n))
    (hU : IsEuclideanBall n U) :
    IsIso ((locallyConstantCompactDiagram (euclideanTop n) n).map
      (homOfLE (show U ≤ ⊤ from le_top))) :=
  homogeneousLineDiagram_to_top_isIso (locallyConstantCompactDiagram (euclideanTop n) n)
    (IsEuclideanBall n) (euclideanCompactTopIso n) (euclideanBallAmbientTopIso n)
    (euclideanConstantClass_supported_in_ball n n) (euclideanBallDiagram_move n n) U hU

/-- Every actual inclusion between positive-radius balls induces an
isomorphism on the actual top compact cohomology groups. -/
theorem euclideanBallCorestriction_isIso (n : ℕ) {U V : Opens (euclideanTop n)}
    (hUV : U ≤ V) (hU : IsEuclideanBall n U) (hV : IsEuclideanBall n V) :
    IsIso ((locallyConstantCompactDiagram (euclideanTop n) n).map (homOfLE hUV)) :=
  homogeneousLineDiagram_map_isIso (locallyConstantCompactDiagram (euclideanTop n) n)
    (IsEuclideanBall n) (euclideanBallCorestriction_to_top_isIso n) hUV hU hV

/-- The frozen sheafification constants have the same actual shrinking maps. -/
theorem realConstantBallCorestriction_to_top_isIso (n : ℕ) (U : Opens (euclideanTop n))
    (hU : IsEuclideanBall n U) :
    IsIso ((compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) n).map
      (homOfLE (show U ≤ ⊤ from le_top))) := by
  let e := (compactDerivedCohomologyDiagramFunctor (X := euclideanTop n) (K := ℝ) n).mapIso
    (realConstantComplexLocallyConstantIso (euclideanTop n))
  exact (NatIso.isIso_map_iff e (homOfLE (show U ≤ ⊤ from le_top))).mpr
    (euclideanBallCorestriction_to_top_isIso n U hU)

theorem realConstantBallCorestriction_isIso (n : ℕ) {U V : Opens (euclideanTop n)}
    (hUV : U ≤ V) (hU : IsEuclideanBall n U) (hV : IsEuclideanBall n V) :
    IsIso ((compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) n).map
      (homOfLE hUV)) :=
  homogeneousLineDiagram_map_isIso
    (compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) n)
    (IsEuclideanBall n) (realConstantBallCorestriction_to_top_isIso n) hUV hU hV

/-- The actual ambient compact cohomology of each ball has no other degree. -/
theorem euclideanBallAmbient_cohomology_isZero (n : ℕ) (U : Opens (euclideanTop n))
    (hU : IsEuclideanBall n U) (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero ((locallyConstantCompactDiagram (euclideanTop n) q).obj U) := by
  obtain ⟨c, r, hr, rfl⟩ := hU
  exact (euclideanBallCompactCohomology_isZero n c r hr q hqn).of_iso
    (ambientConstantCompactCohomologyIso (euclideanBallOpen n c r) q)

theorem realConstantBallAmbient_cohomology_isZero (n : ℕ) (U : Opens (euclideanTop n))
    (hU : IsEuclideanBall n U) (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero ((compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) q).obj U) := by
  let e := (compactDerivedCohomologyDiagramFunctor (X := euclideanTop n) (K := ℝ) q).mapIso
    (realConstantComplexLocallyConstantIso (euclideanTop n))
  exact (euclideanBallAmbient_cohomology_isZero n U hU q hqn).of_iso (e.app U)

/-- The full actual top compact-cohomology diagram on all positive-radius
Euclidean balls is naturally the constant real-line diagram. Naturality is
for every inclusion, with the actual derived extension-by-zero maps. -/
def realConstantBallBasisTopNatIso (n : ℕ) :
    ObjectProperty.ι (IsEuclideanBall n) ⋙
        compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) n ≅
      (Functor.const (ObjectProperty.FullSubcategory (IsEuclideanBall n))).obj (ModuleCat.of ℝ ℝ) := by
  let F := compactDerivedCohomologyDiagram (realConstantComplex (euclideanTop n)) n
  let eTop : F.obj ⊤ ≅ ModuleCat.of ℝ ℝ :=
    realConstantCompactCohomologyIso (euclideanTop n) n ≪≫ euclideanCompactTopIso n
  letI (U : ObjectProperty.FullSubcategory (IsEuclideanBall n)) :
      IsIso (F.map (homOfLE (show U.obj ≤ ⊤ from le_top))) :=
    realConstantBallCorestriction_to_top_isIso n U.obj U.property
  refine NatIso.ofComponents (fun U =>
    asIso (F.map (homOfLE (show U.obj ≤ ⊤ from le_top))) ≪≫ eTop) ?_
  intro U V i
  change F.map i.hom ≫ (F.map (homOfLE (show V.obj ≤ ⊤ from le_top)) ≫ eTop.hom) =
    (F.map (homOfLE (show U.obj ≤ ⊤ from le_top)) ≫ eTop.hom) ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, ← F.map_comp]
  exact congrArg (fun f => F.map f ≫ eTop.hom) (Subsingleton.elim _ _)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
