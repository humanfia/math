import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CurvePowers
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
import Submission.Lib.AbelSumDetection.RelativeDifferential
import Submission.Lib.AbelianRigidity
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.AbelSumDetection Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
open scoped DifferentialThickening
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
omit [Fact p.Prime] [CharP k p] in
private theorem equal_power_of_same_reduction {G : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G]
    {L : Type} [Field L] [CharP L p] {M : Type} [AddCommGroup M] [Module L M]
    [Module Lᵐᵒᵖ M] [IsCentralScalar L M] (s : Spec (.of L) ⟶ Spec (.of k))
    (a b : thickening s M ⟶ G) (h : zeroSection s ≫ a = zeroSection s ≫ b) :
    a ^ p = b ^ p := by
  have hz : zeroSection s ≫ (a / b) = 1 := by rw [GrpObj.comp_div, h, div_self']
  have H := pow_eq_change s (a/b) hz p
  have hc : p • (LinearMap.id : M →ₗ[L] M) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero L p, zero_smul]
  rw [div_pow, hc, change_zero, Category.assoc, hz, comp_one] at H
  exact div_eq_one.mp H
omit [Fact p.Prime] in
private theorem power_generic_differential (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [IsIntegral G.left] :
    let L := G.left.functionField
    let := (Spec.preimage (G.left.fromSpecStalk (genericPoint G.left) ≫ G.hom)).hom.toAlgebra
    ∀ b, KaehlerDifferential.D k L ((((𝟙 G : G ⟶ G) ^ p).left.stalkMap (genericPoint G.left)) b) = 0 := by
  let x := genericPoint G.left
  let L : Type := G.left.functionField
  let e := G.left.fromSpecStalk x
  let : Algebra k L := (Spec.preimage (e ≫ G.hom)).hom.toAlgebra
  have : CharP L p := charP_of_injective_ringHom (algebraMap k L).injective p
  let M := Ω[L⁄k]
  let : Module Lᵐᵒᵖ M := Module.compHom _ (RingEquiv.toOpposite L).symm.toRingHom
  let : IsCentralScalar L M := ⟨fun _ _ ↦ rfl⟩
  let s := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let t : Over.mk s ⟶ G := Over.homMk e (Spec.map_preimage _).symm
  let m := DifferentialThickening.moving k L
  let z := DifferentialThickening.constant k L
  let j : thickening s M ⟶ Over.mk s := Over.homMk (Spec.map (CommRingCat.ofHom m)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (DifferentialThickening.moving_scalars k L)))
  let i := projection (M := M) s
  have hred : zeroSection s ≫ j = zeroSection s ≫ i := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have h := equal_power_of_same_reduction p s (j ≫ t) (i ≫ t)
    (by rw [← Category.assoc, ← Category.assoc, hred])
  let f := (𝟙 G : G ⟶ G) ^ p
  have he : (j ≫ t) ≫ f = (i ≫ t) ≫ f := by simpa only [f, comp_pow, Category.comp_id] using h
  let v := f.left.stalkMap x
  have hspec : Spec.map (v ≫ CommRingCat.ofHom m) ≫ G.left.fromSpecStalk (f.left x) =
      Spec.map (v ≫ CommRingCat.ofHom z) ≫ G.left.fromSpecStalk (f.left x) := by
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact congrArg Over.Hom.left he
  have hmaps := Spec.map_inj.mp ((cancel_mono _).mp hspec)
  dsimp only
  intro b
  exact congrArg (fun r : G.left.presheaf.stalk (f.left x) ⟶ CommRingCat.of (DifferentialThickening.Thickening k L) ↦
    (r b).snd) hmaps
/-- Every pullback by multiplication by p is a p-th power on each open. -/
theorem power_sections_are_powers [PerfectField k] (G : Over (Spec (.of k))) [GrpObj G]
    [IsCommMonObj G] [IsIntegral G.left] [Smooth G.hom] :
    sectionsArePowers p ((𝟙 G : G ⟶ G) ^ p) := by
  let := (Spec.preimage (G.left.fromSpecStalk (genericPoint G.left) ≫ G.hom)).hom.toAlgebra
  apply powers_of_generic_differential_of_root p G G _ (power_generic_differential p G)
  intro V _ a u hu
  have hI : IsIntegral Γ(G.left, V) u :=
    ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero,
      by simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hu]; exact sub_self _⟩
  have hN := Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.smooth_sections_normal_in G.hom V
  obtain ⟨b,hb⟩ := (isIntegrallyClosedIn_iff.mp hN).2 hI
  exact ⟨b, G.left.germToFunctionField_injective V (by rw [map_pow, ← hu]; exact congrArg (· ^ p) hb)⟩
/-- Verschiebung on an abelian variety over the prime field. -/
theorem exists_verschiebung (hk : ∀ t : k, t ^ p = t) [PerfectField k]
    (A : AbelianScheme (Spec (.of k))) :
    ∃ V : A.group.X ⟶ A.group.X, IsMonHom V ∧
      V ≫ frobeniusOver p hk A.group.X = (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ p := by
  have := A.smooth
  have := A.commutative
  have := Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  obtain ⟨V, hV⟩ := factors_frobenius_of_powers p hk _ (power_sections_are_powers p A.group.X)
  refine ⟨V, Lib.AbelianRigidity.isMonHom_of_pointed_abelianScheme V ?_, hV⟩
  calc
    η[A.group.X] ≫ V = (η[A.group.X] ≫ V) ≫ frobeniusOver p hk A.group.X := by
      rw [← frobeniusOver_natural p hk, frobeniusOver_unit, Category.id_comp]
    _ = η[A.group.X] := by
      rw [Category.assoc, hV, comp_pow, Category.comp_id, MonObj.one_eq_one, one_pow]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
