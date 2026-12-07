import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GeometricTriviality
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineCohomology
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.FamilyExcision
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineFamily
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open LevelCrossings FrameSections HilbertChart PicardDescent PicardExcision
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k]
/-- The polynomial open of the relative projective line is schematically
dense after scalar extension to another field. Its integral coordinate ring
then detects both reducedness and irreducibility of the whole fiber. -/
theorem integral (K : Type) [Field K] [Algebra k K] :
    IsIntegral (projectiveLine k ⊗ affineTest k K).left := by
  let C := projectiveLine k
  let i := Spec.algebraMap k K
  let F := Over.pullback i
  let j := lineInclusion k
  have : IsProper C.hom := proper_structureMap k
  have : IsIntegral C.left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : IsOpenImmersion j.left := openImmersion_affineChart k
  have : Nonempty (polynomialLine k).left := ⟨(⊥ : PrimeSpectrum k[X])⟩
  have : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : QuasiCompact (j.left ≫ C.hom) := j.w.symm ▸ inferInstanceAs (QuasiCompact (Spec.algebraMap k k[X]))
  have : QuasiCompact j.left := QuasiCompact.of_comp j.left C.hom
  have : IsSchemeTheoreticallyDominant j.left := .of_isDominant _
  let J := (F.map j).left
  have : QuasiCompact J := MorphismProperty.overPullbackMap (P := @QuasiCompact) i j inferInstance
  have : IsSchemeTheoreticallyDominant J :=
    IsSchemeTheoreticallyDominant.of_isPullback (Submission.Lib.GroupHomExtension.base_change_square i j).flip
  have : IsIntegral (F.obj (polynomialLine k)).left :=
    IsIntegral.of_isIso (X := Spec (.of K[X])) (scalarLineIso k K).hom.left
  have : IsReduced (F.obj C).left := IsSchemeTheoreticallyDominant.isReduced J
  have : IrreducibleSpace (F.obj C).left := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set (F.obj C).left)
    rw [← J.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ (F.obj (polynomialLine k)).left).image J J.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced (F.obj C).left
theorem scalars (A : Type) [CommRing A] [Algebra k A] :
    IsoOnSections (proj (projectiveLine k) (affineTest k A)) := by
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have h : IsoOnSections (projectiveLine k).hom := by
    apply isoOnSections_of_basis
    intro U x hx
    have hu : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
    exact ⟨⊤,hu.ge,trivial,projectiveLine_functions⟩
  exact h.of_isPullback (IsPullback.of_hasPullback (projectiveLine k).hom (Spec.algebraMap k A))
theorem from_base (c : Over.mk (𝟙 _) ⟶ projectiveLine k) (A : Type) [CommRing A] [Algebra k A]
    (L : Picard.Group (projectiveLine k ⊗ affineTest k A).left)
    (fib : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (a : affineTest k K ⟶ affineTest k A),
      Picard.pull (projectiveLine k ◁ a).left L = 1) :
    L = Picard.pull (proj (projectiveLine k) (affineTest k A)) (Picard.pull (RelativePicard.mark c (affineTest k A)).left L) := by
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  apply div_eq_one.mp
  apply GeometricTriviality.normalized_eq_one (ProjectiveLineCohomology.pencil k) A (rigidify c L) c
    (scalars k A) (fun K _ _ _ ↦ ProjectiveLineCohomology.geometric_good k K) _ (rigidify_mark c L)
  · intro K _ _ _ a
    rw [rigidify_pull,fib K a,rigidify,map_one,map_one,div_one]
  · intro K _ _ _
    have := integral k K
    let q := proj (projectiveLine k) (affineTest k K)
    have : IsIso q.appTop := scalars k K ⊤
    exact BalancedSeparation.NonzeroGenerates.of_torsion q (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,one_pow 1⟩)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineFamily
