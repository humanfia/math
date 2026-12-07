import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.AffineFrames
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionPullback
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.AffineFrames
open AlgebraicGeometry CategoryTheory TensorProduct
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
variable (X : Scheme.{u}) [IsAffine X]
omit [IsAffine X] in
private theorem section_one : sections (1 : Frames X) ⊤ = 1 := by
  ext s
  constructor
  · intro hs
    apply Submodule.mem_one.mpr
    apply regular_iff_germs.mp
    intro x
    change s ∈ regularRing x
    simpa only [show unitValues ⊤ (((1 : Frames X).val x.val)⁻¹) = 1 from rfl,mul_one]
      using hs x
  · intro hs x
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hs
    rw [show unitValues ⊤ (((1 : Frames X).val x.val)⁻¹) = 1 from rfl,mul_one]
    exact regular_germs a _
private theorem section_mul (e d : Frames X) :
    sections e ⊤ * sections d ⊤ = sections (e*d) ⊤ := by
  apply eq_sections_on_affine _ (isAffineOpen_top X)
  · apply Submodule.mul_le.mpr
    intro a ha b hb x
    change a*b*↑(coordsUnit ⊤ ((e.val x.val*d.val x.val)⁻¹)) ∈ regularRing x
    have h := (regularRing x).mul_mem (ha x) (hb x)
    change (a * ↑(coordsUnit ⊤ (e.val x.val)⁻¹)) * (b * ↑(coordsUnit ⊤ (d.val x.val)⁻¹)) ∈ _ at h
    rw [mul_inv_rev,map_mul,Units.val_mul,mul_comm (↑(coordsUnit ⊤ (d.val x.val)⁻¹) : V X) _,
      ←mul_mul_mul_comm]
    exact h
  · intro x
    obtain ⟨a,ha⟩ := exists_section_unit_affine e (isAffineOpen_top X) x
    obtain ⟨b,hb⟩ := exists_section_unit_affine d (isAffineOpen_top X) x
    exact ⟨⟨a.val*b.val,Submodule.mul_mem_mul a.property b.property⟩,ha.mul hb⟩
/-- Global sections realize the group of local frame systems in the invertible
submodules of the product of the stalks. -/
def sectionUnits : Frames X →* U X where
  toFun e := Units.mkOfMulEqOne _ _ (sections_mul_inverse_affine e (isAffineOpen_top X))
  map_one' := Units.ext (section_one X)
  map_mul' e d := Units.ext (section_mul X e d).symm
local instance faithfulValues : FaithfulSMul Γ(X,⊤) (V X) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr (germs_injective _)
/-- The class of the invertible module of global sections. -/
def frameClass : Frames X →* CommRing.Pic Γ(X,⊤) :=
  (Submodule.unitsToPic _ _).comp (sectionUnits X)
private theorem section_span (e : Frames X) (c : Families X)
    (hc : ∀ x, e.val x / c ∈ regularAt X x) :
    (sectionUnits X e).val = Submodule.span Γ(X,⊤) {(coordsUnit ⊤ c).val} := by
  ext s
  rw [Submodule.mem_span_singleton]
  exact (mem_sections_in_frame (U := ⊤) (fun x ↦ hc x.val) s).trans
    ⟨fun ⟨a,ha⟩ ↦ ⟨a,ha.symm⟩,fun ⟨a,ha⟩ ↦ ⟨a,ha.symm⟩⟩
private theorem ker_frameClass : (frameClass X).ker = LocalEquations.principal (regularAt X) := by
  ext e
  change (sectionUnits X e ∈ (Submodule.unitsToPic Γ(X,⊤) (V X)).ker) ↔ _
  rw [Submodule.ker_unitsToPic]
  constructor
  · rintro ⟨u,hu⟩
    let c : Families X := fun x ↦ Units.map (Pi.evalRingHom (fun y : (⊤ : X.Opens) ↦ ↥(X.presheaf.stalk y.val)) ⟨x,trivial⟩).toMonoidHom u
    have h : u.val ∈ sections e ⊤ := by
      change u.val ∈ (sectionUnits X e).val
      rw [←hu]
      exact Submodule.subset_span (Set.mem_singleton _)
    refine ⟨c,fun x ↦ ?_⟩
    apply (regularAt X x).inv_mem_iff.mp
    rw [inv_div]
    exact regularAt_of_regular (U := ⊤) (x := ⟨x,trivial⟩) (h ⟨x,trivial⟩)
  · rintro ⟨c,h⟩
    exact ⟨coordsUnit ⊤ c,Units.ext (section_span X e c h).symm⟩
theorem frameClass_surjective : Function.Surjective (frameClass X) := by
  have : Subsingleton (CommRing.Pic (V X)) :=
    NodalPicard.product_picard_trivial (fun x : (⊤ : X.Opens) ↦ ↥(X.presheaf.stalk x.val))
  intro a
  obtain ⟨I,hI⟩ : a ∈ (Submodule.unitsToPic Γ(X,⊤) (V X)).range := by
    rw [Submodule.range_unitsToPic,CommRing.relPic_eq_top]
    trivial
  obtain ⟨e,he⟩ := exists_sections I
  exact ⟨e,(congrArg (Submodule.unitsToPic _ _) (Units.ext he : sectionUnits X e = I)).trans hI⟩
/-- The scheme Picard group of an affine scheme identifies with the Picard
group of its ring of global sections. -/
def affineGlobalPicard : Picard.Group X ≃* CommRing.Pic Γ(X,⊤) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_frameClass X).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (frameClass X) (frameClass_surjective X))
variable {X} {Y : Scheme.{u}} [IsAffine Y]
theorem affineGlobalPicard_pull (f : Y ⟶ X) (a : Picard.Group X) :
    affineGlobalPicard Y (pull f a) =
      CommRing.Pic.mapRingHom f.appTop.hom (affineGlobalPicard X a) := by
  induction a using QuotientGroup.induction_on with
  | H e =>
    change frameClass Y (pullFrames f e) = CommRing.Pic.mapRingHom f.appTop.hom (frameClass X e)
    let := f.appTop.hom.toAlgebra
    let := (f.app ⊤).hom.toAlgebra
    let := Module.compHom (sections (pullFrames f e) (f ⁻¹ᵁ ⊤)) (f.app ⊤).hom
    let : IsScalarTower Γ(X,⊤) Γ(Y,f ⁻¹ᵁ ⊤) (sections (pullFrames f e) (f ⁻¹ᵁ ⊤)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hb := isBaseChange_affine_open f e (isAffineOpen_top X) (isAffineOpen_top Y)
    apply Eq.symm
    apply CommRing.Pic.mk_eq_mk_iff.mpr
    exact ⟨AlgebraTensorModule.congr (.refl ..) (Submodule.unitsToPicEquiv (sectionUnits X e)) ≪≫ₗ hb.equiv⟩
/-- The coordinate-ring comparison on spectra. -/
def specPicard (R : CommRingCat.{u}) : Picard.Group (Spec R) ≃* CommRing.Pic R :=
  (affineGlobalPicard (Spec R)).trans
    ((forget₂ CommRingCat CommSemiRingCat ⋙ CommRing.Pic.functor).mapIso
      (Scheme.ΓSpecIso R)).commGroupIsoToMulEquiv
theorem specPicard_natural {R S : CommRingCat.{u}} (f : R ⟶ S) (a : Picard.Group (Spec R)) :
    specPicard S (pull (Spec.map f) a) = CommRing.Pic.mapRingHom f.hom (specPicard R a) := by
  change CommRing.Pic.mapRingHom (Scheme.ΓSpecIso S).hom.hom
    (affineGlobalPicard (Spec S) (pull (Spec.map f) a)) =
    CommRing.Pic.mapRingHom f.hom (CommRing.Pic.mapRingHom (Scheme.ΓSpecIso R).hom.hom _)
  rw [affineGlobalPicard_pull,CommRing.Pic.mapRingHom_mapRingHom,CommRing.Pic.mapRingHom_mapRingHom]
  exact congrArg (fun m : Γ(Spec R,⊤) ⟶ S ↦ CommRing.Pic.mapRingHom m.hom (affineGlobalPicard (Spec R) a))
      (Scheme.ΓSpecIso_naturality f)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.AffineFrames
