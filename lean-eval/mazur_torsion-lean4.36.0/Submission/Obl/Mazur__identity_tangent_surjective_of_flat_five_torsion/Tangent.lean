import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Stalk
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Jets
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory IsLocalRing MonObj Infinitesimal
open Submission.Lib.PointedAlbanese Submission.Lib.RelativeTangent
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
/-- If the division group is smooth, use the residue-valued mixed jets to
lift each relative derivation at the closed identity. -/
theorem tangent_of_smooth_division {J A : AbelianScheme (Spec (.of R))}
    (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ) (hn : (n : R) ≠ 0)
    (hR : maximalIdeal R = Ideal.span {(n : R)}) (hs : Smooth (divisionGroup f hf n).X.hom) :
    SurjectiveOnRelativeTangent f.left A.group.X.hom (η[J.group.X].left (closedPoint R)) := by
  let e : Over.mk sR ⟶ J.group.X := η[J.group.X]
  have he : e = 1 := one_eq_one _
  let x := e.left (closedPoint R)
  let B := J.group.X.left.presheaf.stalk x
  let C := A.group.X.left.presheaf.stalk (f.left x)
  let D := (Spec (.of R)).presheaf.stalk (A.group.X.hom (f.left x))
  let k := ResidueField B
  let ev := Scheme.stalkClosedPointTo e.left
  let ψ := f.left.stalkMap x
  let φ := A.group.X.hom.stalkMap (f.left x)
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let := (ψ.hom.comp φ.hom).toAlgebra
  let : IsScalarTower D C B := IsScalarTower.of_algebraMap_eq' rfl
  change Function.Surjective (fun d : Derivation D B k => d.compAlgebraMap C)
  intro d
  obtain ⟨ρ, hρ, hsur, hker⟩ := section_residue_character e
  let := ρ.toAlgebra
  let : Module Rᵐᵒᵖ k := Module.compHom k (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R k := ⟨fun _ _ => rfl⟩
  let v := Algebra.linearMap R k
  have hi : Function.Injective (n • (LinearMap.id : R →ₗ[R] R)) := by
    intro r s h
    apply mul_left_cancel₀ hn
    simpa [nsmul_eq_mul] using h
  have hex (r : R) (hr : v r = 0) : r ∈ Set.range (n • (LinearMap.id : R →ₗ[R] R)) := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hR ▸ (hker r).mp hr)
    exact ⟨s, by simpa [nsmul_eq_mul] using hs.symm⟩
  have hnρ : ρ n = 0 := (hker _).mpr (hR ▸ Ideal.subset_span (Set.mem_singleton _))
  have hnk : n • (LinearMap.id : k →ₗ[R] k) = 0 := by
    ext z
    change n • z = 0
    rw [nsmul_eq_mul, ← map_natCast ρ, hnρ, zero_mul]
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
  obtain ⟨j, hj₀, hj⟩ := lift_stalk_jet e f (M := k) (fun a ha => by
    rw [he, one_comp] at ha
    rw [he]
    exact lift_jet_of_smooth_division f hf n hs v hsur hi hex hnk a ha)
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
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
