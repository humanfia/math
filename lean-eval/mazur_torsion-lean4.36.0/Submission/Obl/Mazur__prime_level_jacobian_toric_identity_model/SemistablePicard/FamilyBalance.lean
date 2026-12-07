import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GeometricBranches
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard RelativePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open LevelCrossings PicardExcision HilbertChart PicardDescent
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- On each geometric fiber test the pullbacks to all projective lines over its field. -/
def geometricBalance {k : Type} [Field k] (C : Over (Spec (.of k))) :
    NodalPicardFunctor.FiberCondition C := fun _ _ _ t ↦ balanced ((Over.pullback t).obj C)
private theorem branch_map {S : Scheme} {B C : Over S} (b : B ⟶ C) (T : Over S) :
    ((Over.pullback T.hom).map b).left = (b ▷ T).left := by
  simp only [Over.pullback_map_left,Over.whiskerRight_left,pullback.map,Category.comp_id]
private theorem branch_change {S : Scheme} {B C T V : Over S} (b : B ⟶ C) (f : V ⟶ T) :
    ((Over.pullback V.hom).map b).left ≫ (C ◁ f).left =
      (B ◁ f).left ≫ ((Over.pullback T.hom).map b).left := by
  rw [branch_map,branch_map]
  exact congrArg Over.Hom.left (whisker_exchange b f).symm
theorem branch_pull {S : Scheme} {B C T V : Over S} (b : B ⟶ C) (f : V ⟶ T)
    (L : Picard.Group (C ⊗ T).left) :
    Picard.pull ((Over.pullback V.hom).map b).left (Picard.pull (C ◁ f).left L) =
      Picard.pull (B ◁ f).left (Picard.pull ((Over.pullback T.hom).map b).left L) :=
  (Picard.pull_comp_apply _ _ L).symm.trans
    ((congrArg (fun g : (B ⊗ V).left ⟶ (C ⊗ T).left ↦ Picard.pull g L) (branch_change b f)).trans
      (Picard.pull_comp_apply _ _ L))
private theorem branch_mark {S : Scheme} {B C : Over S} (u : Over.mk (𝟙 S) ⟶ B) (b : B ⟶ C) (T : Over S) :
    (mark u T).left ≫ ((Over.pullback T.hom).map b).left = (mark (u ≫ b) T).left := by
  rw [branch_map,← Over.comp_left]
  apply congrArg Over.Hom.left
  ext1 <;> simp [mark,Category.assoc]
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (M : TorusMark p k) (c : Over.mk (𝟙 _) ⟶ fiber p k) (A : Type) [CommRing A] [Algebra k A]
/-- The two natural subgroups of the actual Picard group agree over every
affine k-algebra. In particular this compares the special Picard functor to
the branch kernels used by the node torus. -/
theorem TorusMark.balanced_classes :
    NodalPicardFunctor.classes c (geometricBalance (fiber p k)) (affineTest k A) = M.classes A := by
  let C := fiber p k
  let B := projectiveLine k
  let T := affineTest k A
  let b (s : Bool) := familyBranch p k A (M.branch s)
  ext L
  change L ∈ NodalPicardFunctor.classes c (geometricBalance C) T ↔ L ∈ relative b
  rw [NodalPicardFunctor.mem_classes,mem_relative]
  constructor
  · rintro ⟨hm,hg⟩
    have scalar (s : Bool) (z : Over.mk (𝟙 _) ⟶ B) :
        Picard.pull (b s) L = Picard.pull (proj B T) (Picard.pull (mark (z ≫ M.branch s) T).left L) := by
      rw [← branch_mark,Picard.pull_comp_apply]
      apply ProjectiveLineFamily.from_base k z A
      intro K _ _ _ a
      have h := (M.geometric_branches K _).mp (hg K (Spec.algebraMap k K) a) s
      change Picard.pull ((Over.pullback (affineTest k K).hom).map (M.branch s)).left (Picard.pull (C ◁ a).left L) = 1 at h
      exact (branch_pull (M.branch s) a L).symm.trans h
    obtain ⟨j,u,hu⟩ := M.mark_lift c
    have first : Picard.pull (b j) L = 1 := by
      rw [scalar j u,hu,hm,map_one]
    obtain ⟨z,hz⟩ := M.common_mark
    have eq (s t : Bool) : z s ≫ M.branch s = z t ≫ M.branch t := by
      cases s <;> cases t <;> first | rfl | exact hz | exact hz.symm
    intro s
    exact (scalar s (z s)).trans ((congrArg (fun m ↦ Picard.pull (proj B T) (Picard.pull (mark m T).left L)) (eq s j)).trans ((scalar j (z j)).symm.trans first))
  · intro h
    constructor
    · obtain ⟨j,u,hu⟩ := M.mark_lift c
      rw [← hu,← branch_mark,Picard.pull_comp_apply]
      exact (congrArg (Picard.pull (mark u T).left) (h j)).trans (map_one _)
    · intro K _ _ t a
      obtain ⟨φ,rfl⟩ := Spec.map_surjective t
      let := φ.hom.toAlgebra
      apply (M.geometric_branches K _).mpr
      intro s
      change Picard.pull ((Over.pullback (Over.mk (Spec.map φ)).hom).map (M.branch s)).left (Picard.pull (C ◁ a).left L) = 1
      exact (branch_pull (M.branch s) a L).trans ((congrArg (Picard.pull (B ◁ a).left) (h s)).trans (map_one _))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
