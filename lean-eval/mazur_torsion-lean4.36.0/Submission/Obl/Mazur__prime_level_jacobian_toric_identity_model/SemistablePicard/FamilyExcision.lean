import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.NodalBranches
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BranchBaseChange
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open LevelCrossings
open scoped TensorProduct
noncomputable section
universe u
theorem cartesian_range {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (H : IsPullback a b f g) : Set.range b = g ⁻¹' Set.range f := by
  calc
    Set.range b = Set.range (H.isoPullback.hom ≫ pullback.snd f g) := by rw [H.isoPullback_hom_snd]
    _ = Set.range (pullback.snd f g) := H.isoPullback.hom.surjective.range_comp _
    _ = _ := Scheme.Pullback.range_snd f g
variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
/-- The standard affine line remains a polynomial chart after base change,
including its structure map to the new affine base. -/
def scalarLineIso : affine A A[X] ≅ (Over.pullback (Spec.algebraMap k A)).obj (polynomialLine k) := by
  let e := (polyEquivTensor' k A).symm
  let v : affine A A[X] ≅ affine A (A ⊗[k] k[X]) :=
    Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext e.toAlgHom.comp_algebraMap))
  exact v ≪≫ tensorIso k A k[X]
theorem line_units_baseChange [_root_.IsReduced A] (U : (projectiveLine k).left.Opens)
    (hU : (U : Set _) = Set.range (lineInclusion k).left) :
    Function.Surjective (unitRes (le_top : pullback.fst (projectiveLine k).hom (Spec.algebraMap k A) ⁻¹ᵁ U ≤ ⊤)) := by
  let i := Spec.algebraMap k A
  let F := Over.pullback i
  let e := scalarLineIso k A
  let m := F.map (lineInclusion k)
  let j := e.hom ≫ m
  have : IsOpenImmersion m.left := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) i _ (openImmersion_affineChart k)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (e.hom.left ≫ m.left))
  apply polynomial_units_extend (F.obj (projectiveLine k)).hom j.left j.w
  change (pullback.fst (projectiveLine k).hom i) ⁻¹' (U : Set _) = Set.range (e.hom.left ≫ m.left)
  rw [hU,← cartesian_range (Submission.Lib.GroupHomExtension.base_change_square i (lineInclusion k)).flip]
  exact (e.hom.left.surjective.range_comp _).symm
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A]
/-- For every reduced coefficient algebra, restriction identifies the
classes trivial on both complete branches with those trivial on both
affine branches. -/
def modular_family_excision (b : Bool → (projectiveLine k ⟶ fiber p k))
    [∀ s, IsClosedImmersion (b s).left]
    (hpre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) :
    let i := Spec.algebraMap k A
    let b' := fun s ↦ ((Over.pullback i).map (b s)).left
    let U := pullback.fst (fiber p k).hom i ⁻¹ᵁ chartOpen p k 0
    relative b' ≃* relative (fun s ↦ b' s ∣_ U) := by
  let i := Spec.algebraMap k A
  let u := pullback.fst (fiber p k).hom i
  let q := pullback.fst (projectiveLine k).hom i
  let b' := fun s ↦ ((Over.pullback i).map (b s)).left
  let U := chartOpen p k 0
  let H (s : Bool) : IsPullback q (b' s) (b s).left u :=
    (Submission.Lib.GroupHomExtension.base_change_square i (b s)).flip
  let N := modularNeighborhoods p k b cover
  have : ∀ s, IsClosedImmersion (b' s) := fun s ↦
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) i (b s) inferInstance
  apply equivalence (N.baseChange u (fun _ ↦ q) H) (outside_baseChange N u (fun _ ↦ q) H (in_modularNeighborhood p k b cover))
  intro s
  have eq : b' s ⁻¹ᵁ u ⁻¹ᵁ U = q ⁻¹ᵁ (b s).left ⁻¹ᵁ U :=
    congrArg (fun f : _ ⟶ (fiber p k).left ↦ f ⁻¹ᵁ U) (H s).w.symm
  rw [eq]
  exact line_units_baseChange k A _ (Set.ext (hpre s))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
