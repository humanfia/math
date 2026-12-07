import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Stalk
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.Differential
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.Identity
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Dimension
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open Submission.Lib.RelativeTangent
open Mazur__identity_tangent_surjective_of_flat_five_torsion Infinitesimal
open Mazur__smooth_of_generic_optimal_at_five Mazur__abelian_hom_connected_finite_factor
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
/-- Lifting all square-zero perturbations of a section gives surjectivity on relative
tangent vectors at its closed point. The stalk computation generalizes o063's Tangent
argument from its particular division group to an arbitrary section. -/
private theorem tangent_of_section_lifts {X Y : Over (Spec (.of R))} (f : X ⟶ Y)
    (e : Over.mk sR ⟶ X) (lift : ∀ (M : Type u) [AddCommGroup M] [Module R M]
      [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (a : thickening sR M ⟶ Y),
      zeroSection sR ≫ a = e ≫ f → ∃ j : thickening sR M ⟶ X, zeroSection sR ≫ j = e ∧ j ≫ f = a) :
    SurjectiveOnRelativeTangent f.left Y.hom (e.left (closedPoint R)) := by
  let x := e.left (closedPoint R)
  let B := X.left.presheaf.stalk x
  let C := Y.left.presheaf.stalk (f.left x)
  let D := (Spec (.of R)).presheaf.stalk (Y.hom (f.left x))
  let k := ResidueField B
  let ev := Scheme.stalkClosedPointTo e.left
  let ψ := f.left.stalkMap x
  let φ := Y.hom.stalkMap (f.left x)
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let := (ψ.hom.comp φ.hom).toAlgebra
  let : IsScalarTower D C B := IsScalarTower.of_algebraMap_eq' rfl
  change Function.Surjective (fun d : Derivation D B k => d.compAlgebraMap C)
  intro d
  obtain ⟨ρ, hρ, _, _⟩ := section_residue_character e
  let := ρ.toAlgebra
  let : Module Rᵐᵒᵖ k := Module.compHom k (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R k := ⟨fun _ _ => rfl⟩
  have hB (z : B) (m : k) : ev z • m = z • m := by
    rw [Algebra.smul_def (ev z), Algebra.smul_def z]
    exact congrArg (· * m) (hρ z)
  have hC (c : C) (m : k) : ev (ψ c) • m = c • m :=
    (hB (ψ c) m).trans (IsScalarTower.algebraMap_smul B c m)
  let t : C →+* TrivSqZeroExt R k := {
    toFun c := ⟨ev (ψ c), d c⟩
    map_zero' := TrivSqZeroExt.ext (by simp) (map_zero d)
    map_one' := TrivSqZeroExt.ext (by simp) d.map_one_eq_zero
    map_add' a b := TrivSqZeroExt.ext (map_add (ev.hom.comp ψ.hom) a b) (map_add d a b)
    map_mul' a b := TrivSqZeroExt.ext (map_mul (ev.hom.comp ψ.hom) a b) (by
      change d (a * b) = ev (ψ a) • d b + MulOpposite.op (ev (ψ b)) • d a
      rw [op_smul_eq_smul, hC, hC, d.leibniz]) }
  obtain ⟨j, hj₀, hj⟩ := lift_stalk_jet e f (M := k) (lift k)
    (CommRingCat.ofHom t) (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)) (by
      apply CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      exact TrivSqZeroExt.ext rfl (d.map_algebraMap r))
  have hjfst (z : B) : (j z).fst = ev z := congr($(hj₀) z)
  have hjsnd (c : C) : (j (ψ c)).snd = d c := congrArg TrivSqZeroExt.snd (congr($(hj) c))
  have leib (a b : B) : (j (a*b)).snd = a • (j b).snd + b • (j a).snd := by
    change (j.hom (a*b)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hjfst, hjfst, hB, hB]
  let L : B →ₗ[D] k := {
    toFun z := (j z).snd
    map_add' a b := congrArg TrivSqZeroExt.snd (map_add j.hom a b)
    map_smul' r z := by
      change (j (algebraMap D B r * z)).snd = r • (j z).snd
      have h₀ : (j (algebraMap D B r)).snd = 0 := (hjsnd (φ r)).trans (d.map_algebraMap r)
      rw [leib, h₀, smul_zero, add_zero, IsScalarTower.algebraMap_smul] }
  refine ⟨Derivation.mk' L leib, ?_⟩
  ext c
  exact hjsnd c
/-- Power maps lift all first-order perturbations of the identity when the exponent is a unit. -/
private theorem tangent_of_unit_power (G : Over (Spec (.of R))) [GrpObj G] (n : ℕ) (hn : IsUnit (n : R)) :
    SurjectiveOnRelativeTangent ((𝟙 G : G ⟶ G)^n).left G.hom (η[G].left (closedPoint R)) := by
  apply tangent_of_section_lifts
  intro M _ _ _ _ a ha
  have he : (η[G] : Over.mk sR ⟶ G) = 1 := one_eq_one _
  rw [he,comp_pow,Category.comp_id,one_pow] at ha
  let v := (↑hn.unit⁻¹ : R) • (LinearMap.id : M →ₗ[R] M)
  let j := change sR v ≫ a
  have hj : zeroSection sR ≫ j = 1 := by
    rw [show j = _ from rfl, ← Category.assoc, zeroSection_change]
    exact ha
  refine ⟨j, hj.trans he.symm, ?_⟩
  rw [comp_pow,Category.comp_id,pow_eq_change sR j hj,show j = _ from rfl,change_comp_assoc]
  have hv : (n • (LinearMap.id : M →ₗ[R] M)).comp v = LinearMap.id := by
    ext x
    change n • ((↑hn.unit⁻¹ : R) • x) = x
    have hmul : (n : R) * (↑hn.unit⁻¹ : R) = 1 := (congrArg (· * (↑hn.unit⁻¹ : R)) hn.unit_spec.symm).trans hn.unit.mul_inv
    rw [← Nat.cast_smul_eq_nsmul R,smul_smul,hmul,one_smul]
  rw [hv,change_id,Category.id_comp]
/-- A smooth endomorphism of a connected group smooth over the base has relative dimension zero. -/
private theorem etale_of_smooth_endo {S : Scheme.{u}} (G : Over S) [Smooth G.hom]
    [ConnectedSpace G.left] (f : G ⟶ G) [Smooth f.left] : Etale f.left := by
  obtain ⟨m,hm⟩ := exists_smooth_relative_dimension f.left
  obtain ⟨d,hd⟩ := exists_smooth_relative_dimension G.hom
  have H := smoothOfRelativeDimension_comp m d f.left G.hom
  rw [f.w] at H
  have h := smooth_dimension_unique G.hom H hd
  obtain rfl : m = 0 := by omega
  exact (Etale.iff_smoothOfRelativeDimension_zero _).mpr hm
/-- Multiplication by a unit integer on a connected smooth group is étale.
The group can have a disconnected special fiber. -/
theorem etale_unit_power [IsNoetherianRing R] (G : Over (Spec (.of R))) [GrpObj G]
    [IsCommMonObj G] [Smooth G.hom] [ConnectedSpace G.left] (n : ℕ) (hn : IsUnit (n : R)) :
    Etale ((𝟙 G : G ⟶ G)^n).left := by
  let f := (𝟙 G : G ⟶ G)^n
  have : Smooth (f.left ≫ G.hom) := f.w.symm ▸ (inferInstance : Smooth G.hom)
  have := locallyOfFiniteType_of_comp f.left G.hom
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsMonHom f := by
    simpa only [Grp.Hom.hom_pow,Mon.Hom.hom_pow,Grp.id_hom_hom,f] using
      ((𝟙 (Grp.mk G) : Grp.mk G ⟶ Grp.mk G)^n).hom.isMonHom_hom
  have : Smooth f.left := smooth_of_formallySmooth_identity f
    (formallySmooth_stalk_of_surjectiveOnRelativeTangent f.left G.hom _ (tangent_of_unit_power G n hn))
  exact etale_of_smooth_endo G f
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
