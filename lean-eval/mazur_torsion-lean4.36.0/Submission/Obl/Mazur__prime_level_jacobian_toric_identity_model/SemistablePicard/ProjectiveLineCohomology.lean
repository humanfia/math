import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.FunctionComplex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.LaurentLine
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularBalance
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FamilyLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilCoordinates
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineCohomology
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial LaurentPolynomial
open Submission.Lib.CurvePicard Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart LevelCrossings NodeEuler
open scoped LaurentPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
private theorem coordinate_bijective {U : Y.Opens} (a : Γ(Y,U))
    (E : letI := openScalars p U; Γ(Y,U) ≃ₐ[k] k[X]) (h : E a = X) :
    letI := openScalars p U; Function.Bijective (Polynomial.aeval (R := k) a) := by
  let := openScalars p U
  have fac (f : k[X]) : E (aeval a f) = f := by
    rw [← aeval_algHom_apply, h, aeval_X_left_apply]
  refine ⟨fun x y h ↦ (fac x).symm.trans ((congrArg E h).trans (fac y)),fun z ↦ ⟨E z,E.injective (fac _)⟩⟩
private theorem polynomialModule {S : Type u} [CommRing S] (f : k[X] →+* S) (hf : Function.Bijective f) :
    letI := f.toAlgebra
    Module.Finite k[X] S ∧ Module.Projective k[X] S := by
  let := f.toAlgebra
  have hfin : Module.Finite k[X] S := RingHom.Finite.of_surjective f hf.surjective
  have : Module.Flat k[X] S := RingHom.Flat.of_bijective hf
  have := Module.finitePresentation_of_finite k[X] S
  exact ⟨hfin,Module.Flat.projective_of_finitePresentation⟩
private def chart {U : Y.Opens} (hU : IsAffineOpen U) (a : Γ(Y,U))
    (E : letI := openScalars p U; Γ(Y,U) ≃ₐ[k] k[X]) (h : E a = X) : PencilChart p := by
  let := openScalars p U
  have ho := polynomialModule (Polynomial.aeval (R := k) a).toRingHom (coordinate_bijective p a E h)
  exact ⟨U,hU,a,ho.1,ho.2⟩
variable (k) in
def pencil : PencilCover (projectiveLine k).hom where
  l := chart _ (coordAffine k 0) (coordSection k 0 1) (finiteLineSections k) (finiteLineSections_j k)
  r := chart _ (coordAffine k 1) (coordSection k 1 0) infinitySections infinitySections_parameter
  cover := (sup_comm ..).trans (PencilCoordinates.cover k)
  left_basic := basicOpen_ratioSection (coordMem k 0) (coordMem k 1)
  right_basic := (inf_comm ..).trans (basicOpen_ratioSection (coordMem k 1) (coordMem k 0))
  reciprocal := reciprocal_ratioSections (coordMem k 0) (coordMem k 1)
variable {p} (P : PencilCover p)
private theorem overlap_surjective
    (hl : letI := openScalars p P.l.U; Function.Surjective (aeval (R := k) P.l.a)) :
    Function.Surjective (laurentMap P) := by
  let O := P.l.U ⊓ P.r.U
  let := openScalars p P.l.U
  let : Algebra Γ(Y,P.l.U) Γ(Y,O) := (Y.presheaf.map (homOfLE inf_le_left).op).hom.toAlgebra
  have := P.l.affine.isLocalization_of_eq_basicOpen P.l.a (homOfLE inf_le_left) P.left_basic
  intro z
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj P.l.a z
  obtain ⟨q,rfl⟩ := hl b
  refine ⟨q.toLaurent * T (-(n : ℤ)), (IsLocalization.Away.algebraMap_pow_isUnit P.l.a n).mul_right_cancel ?_⟩
  have hn : algebraMap Γ(Y,P.l.U) Γ(Y,O) P.l.a ^ n = laurentMap P (T n) := by
    rw [← toLaurent_X_pow,laurent_left,map_pow,aeval_X,map_pow]
    rfl
  rw [hb,hn,← map_mul,mul_assoc,← T_add,neg_add_cancel,T_zero,mul_one,laurent_left]
  rfl
private theorem differential_surjective
    (hl : letI := openScalars p P.l.U; Function.Surjective (aeval (R := k) P.l.a)) :
    Function.Surjective (differential P 1) := by
  let U := P.l.U
  let V := P.r.U
  let O := U ⊓ V
  let := openScalars p U
  let := openScalars p V
  intro s
  obtain ⟨w,hw⟩ := overlap_surjective P hl ((scalarFrame p O).symm s)
  obtain ⟨⟨⟨a,a'⟩,⟨b,b'⟩⟩,h⟩ := (normal_complex (k := k)).1 (-w,0)
  have h₁ : invert a.toLaurent - b.toLaurent = -w := congrArg Prod.fst h
  have h₂ : b.toLaurent - invert a.toLaurent = w := by rw [← neg_sub,h₁,neg_neg]
  refine ⟨⟨scalarFrame p U (aeval P.l.a b),scalarFrame p V (aeval P.r.a a)⟩,?_⟩
  change restrictSections p 1 inf_le_left (scalarFrame p U (aeval P.l.a b)) +
    -restrictSections p 1 inf_le_right (scalarFrame p V (aeval P.r.a a)) = s
  rw [scalarFrame_restrict,scalarFrame_restrict,← laurent_left,← laurent_right,
    ← sub_eq_add_neg]
  exact ((scalarFrame p O).map_sub _ _).symm.trans (congrArg (scalarFrame p O)
    ((map_sub (laurentMap P) _ _).symm.trans ((congrArg (laurentMap P) h₂).trans hw)) |>.trans ((scalarFrame p O).apply_symm_apply s))
variable (k) in
theorem projective_surjective : Function.Surjective (differential (pencil k) 1) :=
  differential_surjective (pencil k) (coordinate_bijective _ _ (finiteLineSections k) (finiteLineSections_j k)).surjective
/-- One-dimensional global functions give one-dimensional sections of the
trivial frame. -/
theorem trivial_rank (q : Y ⟶ Spec (.of k)) [IsIso q.appTop] : Module.finrank k (overSections q 1 ⊤) = 1 := by
  let := openScalars q (⊤ : Y.Opens)
  rw [← (scalarFrame q ⊤).finrank_eq]
  apply Module.finrank_of_bijective_algebraMap
  exact ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫ Y.presheaf.map (𝟙 (⊤ : Y.Opens)).op)
/-- After every field extension the pullback of the projective-line pencil
has nonspecial trivial class of rank one. -/
theorem geometric_good (k K : Type) [Field k] [Field K] [Algebra k K] :
    classGood (pencilOn (pencil k) K) 1 1 := by
  let C := projectiveLine k
  let p := C.hom
  have : IsProper p := proper_structureMap k
  have : IsIso p.appTop := projectiveLine_functions
  let i := (affineTest k K).hom
  let H := IsPullback.of_hasPullback p i
  let q := pullback.snd p i
  let f := pullback.fst p i
  have : IsAffine (affineTest k K).left := inferInstanceAs (IsAffine (Spec (.of K)))
  have : Flat i := inferInstanceAs (Flat (Spec.algebraMap k K))
  have : IsIso q.appTop := flat_base_scalars H
  have e : (QuotientGroup.mk (pullFrames f 1) : Picard.Group _) = 1 := (Picard.pull f).map_one
  rw [← e,classGood_mk]
  refine ⟨(compare_differentials H (pencil k) 1).1.mp ((differential (pencil k) 1).baseChange_surjective K (projective_surjective k)),?_⟩
  have h1 : pullFrames f (1 : Frames C.left) = 1 := (LocalEquations.pullEquations f f.continuous (Picard.pullFamilies f) (Picard.regular_pull f)).map_one
  rw [h1]
  exact trivial_rank q
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ProjectiveLineCohomology
