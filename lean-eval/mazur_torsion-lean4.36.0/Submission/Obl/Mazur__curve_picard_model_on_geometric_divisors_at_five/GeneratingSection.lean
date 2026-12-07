import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DivisorRigidity
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
open AlgebraicGeometry CategoryTheory Limits FrameSections
open Submission.Lib.CurvePicardDiagonal Submission.Lib.FiniteProjectiveLineFiber
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
private theorem spans_of_fiber {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (s : M) (hr : ∀ x : PrimeSpectrum R, Module.rankAtStalk M x = 1)
    (hs : ∀ x : PrimeSpectrum R, (1 : x.asIdeal.ResidueField) ⊗ₜ[R] s ≠ 0) :
    ∀ t : M, ∃ r : R, r • s = t := by
  let d : R →ₗ[R] M := LinearMap.toSpanSingleton R M s
  apply ChartComplex.surjective_of_all_fibers d
  intro x y
  let K := x.asIdeal.ResidueField
  have h : Module.finrank K (K ⊗[R] M) = 1 := (Module.rankAtStalk_eq (M := M) x).symm.trans (hr x)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one h (hs x) y
  exact ⟨b ⊗ₜ[R] (1 : R),by simpa [d,TensorProduct.smul_tmul'] using hb⟩
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {p : X ⟶ Spec (.of R)}
    (C : PencilCover p) (m : Spec (.of R) ⟶ X) (hm : m ≫ p = 𝟙 _)
include hm
theorem generates_of_nonspecial {e : Frames X} (s : sections e ⊤)
    (ns : ∀ x, NonspecialAt C e 1 x) (hu : ∀ x, IsUnit (s.val ⟨m x,trivial⟩)) : Generates s := by
  obtain ⟨_,hfin,hproj,hr⟩ := global_nonspecial C e ns
  let := sectionScalars p e ⊤
  let M := overSections p e ⊤
  have h (x : PrimeSpectrum R) : (1 : x.asIdeal.ResidueField) ⊗ₜ[R] (s : M) ≠ 0 := by
    let K := x.asIdeal.ResidueField
    let i := baseMap R K
    let f := pullback.fst p i
    let q := pullback.snd p i
    let H : IsPullback f q p i := .of_hasPullback _ _
    let N := overSections q (pullFrames f e) ⊤
    let := Module.compHom N (algebraMap R K)
    have : IsScalarTower R K N := IsScalarTower.of_compHom ..
    have bc := baseChange_nonspecial H C e ns
    have hl : (i ≫ m) ≫ p = (𝟙 _) ≫ i := by simp [Category.assoc,hm]
    let l := pullback.lift (i ≫ m) (𝟙 _) hl
    let z := l (IsLocalRing.closedPoint K)
    have hlf : l ≫ f = i ≫ m := pullback.lift_fst _ _ hl
    have hz : f z = m (i (IsLocalRing.closedPoint K)) := congr($(hlf) (IsLocalRing.closedPoint K))
    intro h0
    have hw : globalsMap H e (s : M) = 0 := by
      simpa only [IsBaseChange.equiv_tmul,one_smul,map_zero] using congrArg bc.equiv h0
    have hw' := congrArg (fun w : N => w.val ⟨z,trivial⟩) hw
    have hg : IsUnit (s.val ⟨f z,trivial⟩) := by rw [hz]; exact hu _
    exact (hg.map (f.stalkMap z).hom).ne_zero hw'
  intro t
  obtain ⟨r,hr'⟩ := spans_of_fiber (M := M) s hr h t
  let := openScalars p (⊤ : X.Opens)
  exact ⟨algebraMap R Γ(X,⊤) r,hr'⟩
theorem generatesCanonical_of_nonspecial (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I)
    (ns : ∀ x, NonspecialAt C (CartierIdeal.presentation I hI).frames⁻¹ 1 x)
    (h : ∀ x, m x ∉ I.support) : GeneratesCanonical I hI := by
  apply generates_of_nonspecial C m hm _ ns
  intro x
  change IsUnit ((CartierIdeal.presentation I hI).generator (m x))
  rw [← Ideal.span_singleton_eq_top, ← CartierIdeal.stalk_span I hI]
  exact stalkIdeal_eq_top (h x)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
