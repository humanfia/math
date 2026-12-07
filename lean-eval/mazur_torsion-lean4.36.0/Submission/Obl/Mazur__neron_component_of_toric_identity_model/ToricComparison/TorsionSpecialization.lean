import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ToricSections
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.UnitPower
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory IsLocalRing
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] [IsLocalRing R]
variable {G H : Over (Spec (.of R))} [GrpObj G] [GrpObj H]
/-- Reduction on sections commutes with morphisms between two models. -/
theorem reduction_natural (f : G ⟶ H) (a : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    sectionReduction R H (a ≫ f) = sectionReduction R G a ≫ f := by
  change _ ≫ (a ≫ f) = (_ ≫ a) ≫ f
  rw [Category.assoc]
/-- An étale power map distinguishes integral sections with the same reduction
and the same power. -/
theorem power_separates (n : ℕ) [Etale ((𝟙 G : G ⟶ G)^n).left]
    {a b : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    (hred : sectionReduction R G a = sectionReduction R G b) (hpow : a^n = b^n) : a = b := by
  apply Over.OverMorphism.ext
  apply Submission.Lib.CuspSpecialization.hom_eq_of_unramified_at_specialization
    ((𝟙 G : G ⟶ G)^n).left
  · exact congrArg Over.Hom.left hred
  · change (a ≫ (𝟙 G : G ⟶ G)^n).left = (b ≫ (𝟙 G : G ⟶ G)^n).left
    rw [comp_pow,comp_pow,Category.comp_id,Category.comp_id,hpow]
variable [IsAdicComplete (maximalIdeal R) R]
/-- Lift a residue point killed by n to an integral point killed by n. -/
theorem lift_power_torsion (n : ℕ) [Etale ((𝟙 G : G ⟶ G)^n).left]
    (x : Over.mk (toResidue R) ⟶ G) (hx : x^n = 1) :
    ∃ a : 𝟙_ (Over (Spec (.of R))) ⟶ G, sectionReduction R G a = x ∧ a^n = 1 := by
  let m := (𝟙 G : G ⟶ G)^n
  let e := (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G)
  have h : x.left ≫ m.left = toResidue R ≫ e.left := by
    change (x ≫ (𝟙 G : G ⟶ G)^n).left = (sectionReduction R G 1).left
    rw [comp_pow,Category.comp_id,hx,map_one]
  obtain ⟨v,hv,hs⟩ := lift_through_smooth_of_residue R m.left e.left x.left h
  let a : 𝟙_ (Over (Spec (.of R))) ⟶ G := Over.homMk v (by
    rw [← m.w,← Category.assoc,hv,e.w])
  refine ⟨a,Over.OverMorphism.ext hs,?_⟩
  have ha : a ≫ m = e := Over.OverMorphism.ext hv
  simpa only [m,e,comp_pow,Category.comp_id] using ha
variable [IsNoetherianRing R] [IsCommMonObj G] [IsCommMonObj H]
variable [Smooth G.hom] [Smooth H.hom] [ConnectedSpace G.left] [ConnectedSpace H.left]
/-- An integral homomorphism injective on integral sections has no kernel on
closed-fiber points of order invertible in the local ring. -/
theorem special_kernel (f : G ⟶ H) [IsMonHom f]
    (hi : Function.Injective (fun a : 𝟙_ (Over (Spec (.of R))) ⟶ G ↦ a ≫ f))
    (x : Over.mk (toResidue R) ⟶ G) (n : ℕ) (hn : IsUnit (n : R))
    (hx : x^n = 1) (hf : x ≫ f = 1) : x = 1 := by
  have := etale_unit_power G n hn
  have := etale_unit_power H n hn
  obtain ⟨a,ha,hpow⟩ := lift_power_torsion R n x hx
  have hfa : a ≫ f = 1 := by
    apply power_separates R n
    · rw [reduction_natural, ha, hf, map_one]
    · rw [← pow_comp,hpow,one_comp,one_pow]
  have h : a = 1 := hi (hfa.trans (one_comp f).symm)
  rw [← ha,h,map_one]
/-- If every residue point has order invertible in the base, the integral
injection on sections detects every point of the special fiber. -/
theorem special_injective (f : G ⟶ H) [IsMonHom f]
    (hi : Function.Injective (fun a : 𝟙_ (Over (Spec (.of R))) ⟶ G ↦ a ≫ f))
    (ht : ∀ x : Over.mk (toResidue R) ⟶ G, ∃ n : ℕ, IsUnit (n : R) ∧ x^n = 1) :
    Function.Injective (fun a : Over.mk (toResidue R) ⟶ G ↦ a ≫ f) := by
  let m := IsMonHom.monoidHom f (Over.mk (toResidue R))
  apply m.ker_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨n,hn,hpow⟩ := ht x
  exact special_kernel R f hi x n hn hpow hx
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
