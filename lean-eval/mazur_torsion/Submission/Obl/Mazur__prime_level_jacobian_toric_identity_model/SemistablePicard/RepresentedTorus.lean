import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.TorusPoints
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ReducedTests
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusDimension
import Submission.Lib.AbelianHomExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open scoped CategoryTheory.Obj
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (M : TorusMark p k) (G : Grp (Over (Spec (.of k)))) [IsReduced G.X.left]
/-- A reduced group representing the branch-trivial modular line classes
on reduced affine bases is isomorphic as a group scheme to the split torus
on the marked node lattice. -/
def TorusMark.representedIso
    (v : ∀ (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A], (affine k A ⟶ G.X) ≃* M.classes A)
    (nat : ∀ {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
      [_root_.IsReduced A] [_root_.IsReduced B] (h : A →ₐ[k] B) (x : affine k A ⟶ G.X),
      v B (specMap h ≫ x) = M.pull h (v A x)) : splitTorus k M.lattice ≅ G := by
  let T := splitTorus k M.lattice
  let R := AddMonoidAlgebra k M.lattice
  have : Module.Free ℤ M.lattice := M.lattice_free
  have : Module.Finite ℤ M.lattice := M.lattice_finite
  have : IsDomain R := (SplitTorus.domain_and_trdeg k M.lattice).1
  have : IsReduced T.X.left := inferInstanceAs (IsReduced (Spec (.of R)))
  have : SmoothOfRelativeDimension (Module.finrank ℤ M.lattice) T.X.hom := SplitTorus.smooth_dimension k M.lattice
  have : Smooth T.X.hom := SmoothOfRelativeDimension.smooth (Module.finrank ℤ M.lattice) _
  have : Smooth (T.X ⊗ T.X).hom := by
    rw [← (CartesianMonoidalCategory.fst T.X T.X).w]
    exact inferInstanceAs (Smooth (pullback.fst T.X.hom T.X.hom ≫ T.X.hom))
  have : IsReduced (T.X ⊗ T.X).left := Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain k (T.X ⊗ T.X).hom
  let E (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A] :
      (affine k A ⟶ G.X) ≃* (affine k A ⟶ T.X) := (v A).trans (M.points A)
  have hn {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [_root_.IsReduced A]
      [_root_.IsReduced B] (h : A →ₐ[k] B) (x : affine k A ⟶ G.X) :
      E B (specMap h ≫ x) = specMap h ≫ E A x := by
    change M.points B (v B (specMap h ≫ x)) = specMap h ≫ M.points A (v A x)
    rw [nat,M.points_natural]
  let f : T.X ⟶ G.X := (E R).symm (𝟙 T.X)
  have test (A : Type) [CommRing A] [Algebra k A] [_root_.IsReduced A] (a : affine k A ⟶ T.X) :
      a ≫ f = (E A).symm a := by
    let q := Spec.homEquivAlgHom (R := k) (A := R) (B := A)
    let g := q ⟨a.left,a.w⟩
    have ha : specMap g = a := Over.OverMorphism.ext (congrArg Subtype.val (q.symm_apply_apply _))
    apply (E A).injective
    rw [(E A).apply_symm_apply,← ha]
    exact (hn g f).trans ((specMap g ≫= (E R).apply_symm_apply (𝟙 T.X)).trans (Category.comp_id _))
  have : IsIso f := ReducedTests.isIso_of_algebras f fun A _ _ _ ↦ by
    change Function.Bijective (fun a : affine k A ⟶ T.X ↦ a ≫ f)
    rw [show (fun a : affine k A ⟶ T.X ↦ a ≫ f) = (E A).symm from funext (test A)]
    exact (E A).symm.bijective
  have : IsMonHom f := ReducedTests.isMonHom_of_tests f (fun A _ _ _ ↦ (test A 1).trans (map_one _))
    (fun A _ _ _ a b ↦ (test A (a*b)).trans (((E A).symm.map_mul a b).trans (congrArg₂ (·*·) (test A a).symm (test A b).symm)))
  exact Grp.mkIso' (asIso f)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
