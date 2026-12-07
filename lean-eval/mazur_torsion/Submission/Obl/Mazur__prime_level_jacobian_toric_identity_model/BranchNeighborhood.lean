import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.FamilyBalance
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ComponentSections
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart LevelCrossings
noncomputable section
universe u
private theorem trivial_of_dual_sections {E : Type u} [Field E] {Z : Scheme.{u}} [IsIntegral Z]
    (q : Z ⟶ Spec (.of E)) [IsIso q.appTop] (e : Frames Z)
    (s : sections e ⊤) (hs : s ≠ 0) (t : sections e⁻¹ ⊤) (ht : t ≠ 0) :
    (QuotientGroup.mk e : Picard.Group Z) = 1 := by
  have non := nonempty_preirreducible_inter (unitOpen s).isOpen (unitOpen t).isOpen
    (BalancedSeparation.nonempty_unitOpen hs) (BalancedSeparation.nonempty_unitOpen ht)
  obtain ⟨z,hz,hz'⟩ := non
  obtain ⟨a,ha⟩ := product_regular e s.prop t.prop
  have eq (y : (⊤ : Z.Opens)) : Z.presheaf.germ ⊤ y.val y.prop a = s.val y * t.val y := congrFun ha y
  let φ := (Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop
  obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso φ).surjective a
  have hunit : IsUnit (s.val ⟨z,trivial⟩ * t.val ⟨z,trivial⟩) := IsUnit.mul hz.choose_spec hz'.choose_spec
  have hn : b ≠ 0 := by
    intro h
    have ha₀ : a = 0 := hb.symm.trans (h ▸ map_zero φ.hom)
    have e₀ := eq ⟨z,trivial⟩
    rw [ha₀,map_zero] at e₀
    exact hunit.ne_zero e₀.symm
  have hu : IsUnit a := hb ▸ (isUnit_iff_ne_zero.mpr hn).map φ.hom
  apply FrameGluing.trivial_of_generator s
  intro y
  exact isUnit_of_mul_isUnit_left ((eq ⟨y,trivial⟩) ▸ hu.map (Z.presheaf.germ ⊤ y trivial).hom)
private theorem trivial_of_good_dual {E : Type u} [Field E] {Z : Scheme.{u}} [IsIntegral Z]
    {q : Z ⟶ Spec (.of E)} [IsIso q.appTop] (P : PencilCover q) (L : Picard.Group Z)
    (hL : classGood P L 1) (hI : classGood P L⁻¹ 1) : L = 1 := by
  let e := classFrames L
  have hi : (QuotientGroup.mk e⁻¹ : Picard.Group Z) = L⁻¹ :=
    congrArg Inv.inv (classFrames_class L)
  have hI' : Good P e⁻¹ 1 := (classGood_mk P e⁻¹ 1).mp (hi.symm ▸ hI)
  have : Nontrivial (overSections q e ⊤) := Module.nontrivial_of_finrank_pos (by rw [hL.2]; omega)
  have : Nontrivial (overSections q e⁻¹ ⊤) := Module.nontrivial_of_finrank_pos (by rw [hI'.2]; omega)
  obtain ⟨s,hs⟩ := exists_ne (0 : overSections q e ⊤)
  obtain ⟨t,ht⟩ := exists_ne (0 : overSections q e⁻¹ ⊤)
  exact (classFrames_class L).symm.trans (trivial_of_dual_sections q e s hs t ht)
variable {k : Type} [Field k] {T : Over (Spec (.of k))}
/-- Over a projective line the simultaneous nonspecial loci of a line and
its inverse give an open neighborhood on which both have trivial fibers. -/
theorem projective_trivial_near (L : Picard.Group (projectiveLine k ⊗ T).left)
    {K : Type} [Field K] [Algebra k K] (x : affineTest k K ⟶ T)
    (hx : Picard.pull (projectiveLine k ◁ x).left L = 1) :
    ∃ U : T.left.Opens, x.left (closedPoint K) ∈ U ∧
      ∀ (E : Type) [Field E] [Algebra k E] (y : affineTest k E ⟶ T), y.left (closedPoint E) ∈ U →
        Picard.pull (projectiveLine k ◁ y).left L = 1 := by
  let P := ProjectiveLineCohomology.pencil k
  let U := familyNonspecial P T L 1
  let V := familyNonspecial P T L⁻¹ 1
  have hx' {M : Picard.Group (projectiveLine k ⊗ T).left} (h : Picard.pull (projectiveLine k ◁ x).left M = 1) :
      x.left (closedPoint K) ∈ familyNonspecial P T M 1 := by
    apply (familyNonspecial_spec P x M 1).mpr
    change classGood (pencilOn P K) _ 1
    rw [h]
    exact ProjectiveLineCohomology.geometric_good k K
  refine ⟨U ⊓ V,⟨hx' hx,hx' (by rw [map_inv,hx,inv_one])⟩,?_⟩
  intro E _ _ y hy
  have := ProjectiveLineFamily.integral k E
  have : IsIso (PicardDescent.proj (projectiveLine k) (affineTest k E)).appTop := ProjectiveLineFamily.scalars k E ⊤
  apply trivial_of_good_dual (pencilOn P E)
  · exact (familyNonspecial_spec P y L 1).mp hy.1
  · have h := (familyNonspecial_spec P y L⁻¹ 1).mp hy.2
    simpa only [fiberGood,map_inv] using h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
