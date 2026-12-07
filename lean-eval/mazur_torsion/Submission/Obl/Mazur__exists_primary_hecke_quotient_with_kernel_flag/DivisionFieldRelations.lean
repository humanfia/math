import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GeometricFlagLayer
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFrobenius
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RepresentationTheory.Subrepresentation
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Relation
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent Submission.Lib.GeometricDivisors
noncomputable section
abbrev closureQ := AlgebraicClosure ℚ
abbrev DivisionField := FiniteGaloisIntermediateField ℚ closureQ
local instance numberField (E : DivisionField) : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := FiniteGaloisIntermediateField.finiteDimensional E
variable {p ℓ : ℕ} {M : Model p}
/-- A finite Galois extension splitting the entire prime torsion,
with the genuine quadratic relation for arithmetic Frobenius outside
one finite exceptional set. -/
structure Data (M : Model p) (ℓ : ℕ) where
  E : DivisionField
  z : E
  primitive : IsPrimitiveRoot z ℓ
  split : ∀ σ : Galois, AlgEquiv.restrictNormalHom E σ = 1 →
    ∀ x : geometricGroup M.J, ℓ • x = 0 → galois M.J σ x = x
  bad : Finset ℕ
  frobenius : ∀ (Q : HeightOneSpectrum (𝓞 E)), let r := (Q.asIdeal.under ℤ).absNorm
    r ∉ bad → ∀ σ : Galois, IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom E σ) Q.asIdeal →
    ∀ x : geometricGroup M.J, ℓ • x = 0 →
      galois M.J σ (galois M.J σ x) + r • x = M.action (M.op r) (galois M.J σ x)
/-- Connected fibers ensure the original division field already splits
the prime torsion of every quotient under consideration. -/
theorem split_quotient (F : Data M ℓ) (D : FieldFactor M) (hℓ : ℓ ≠ 0)
    (σ : Galois) (hσ : AlgEquiv.restrictNormalHom F.E σ = 1)
    (x : geometricGroup D.A) (hx : ℓ • x = 0) : galois D.A σ x = x := by
  have := D.connected
  obtain ⟨z,hz,rfl⟩ := lift_torsion_of_connected D.q hℓ x hx
  rw [PrimaryFrobenius.natural, F.split σ hσ z hz]
private def conjugation (σ : Galois) : Over.mk (geometricPoint ℚ) ⟶ Over.mk (geometricPoint ℚ) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes)))
private theorem conjugation_id : conjugation 1 = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id _)
private theorem conjugation_mul (g h : Galois) : conjugation (g*h) = conjugation g ≫ conjugation h :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom h.toRingHom) (CommRingCat.ofHom g.toRingHom))
/-- All elementary subgroups of the field quotient carry a representation
of the SAME finite division field of the source. -/
theorem finite_representation (F : Data M ℓ) (D : FieldFactor M) (hℓ : ℓ ≠ 0)
    (U : AddSubgroup (geometricGroup D.A)) (hU : PrimaryKernelFlag.Stable U)
    (he : ∀ x ∈ U, ℓ • x = 0) [Module (ZMod ℓ) U] :
    ∃ ρ : Representation (ZMod ℓ) Gal(F.E/ℚ) U,
      ∀ σ : Galois, ∀ x : U, (ρ (AlgEquiv.restrictNormalHom F.E σ) x).val = galois D.A σ x.val := by
  let T (σ : Galois) : Module.End (ZMod ℓ) U :=
    (((galois D.A σ).comp U.subtype).codRestrict U (fun x ↦ hU σ _ x.property)).toZModLinearMap ℓ
  let R : Representation (ZMod ℓ) Galois U :=
    { toFun := T
      map_one' := by
        ext x
        change conjugation 1 ≫ (show Points D.A.group.X from x.val) = _
        rw [conjugation_id,Category.id_comp]
        rfl
      map_mul' := by
        intro g h
        ext x
        change conjugation (g*h) ≫ (show Points D.A.group.X from x.val) =
          conjugation g ≫ conjugation h ≫ _
        rw [conjugation_mul,Category.assoc]
        rfl }
  let π : Galois →* Gal(F.E/ℚ) := AlgEquiv.restrictNormalHom F.E
  have hk : π.ker ≤ R.ker := by
    intro σ hσ
    apply LinearMap.ext
    intro x
    exact Subtype.ext (split_quotient F D hℓ σ hσ x.val (he _ x.property))
  let e := QuotientGroup.quotientKerEquivOfSurjective π
    (AlgEquiv.restrictNormalHom_surjective (K₁ := F.E) closureQ)
  refine ⟨(QuotientGroup.lift π.ker R hk).comp e.symm.toMonoidHom,fun σ x ↦ ?_⟩
  change ((QuotientGroup.lift π.ker R hk (e.symm (π σ))) x).val = _
  rw [show e.symm (π σ) = (σ : Galois ⧸ π.ker) from e.symm_apply_eq.mpr rfl]
  rfl
/-- After extending the primitive root to the algebraic closure,
the finite-field cyclotomic character gives its actual Galois action. -/
theorem root_compat (F : Data M ℓ) [NeZero ℓ] (σ : Galois) :
    (F.z.val : closureQ)^((F.primitive.autToPow ℚ (AlgEquiv.restrictNormalHom F.E σ) : (ZMod ℓ)).val) =
      σ F.z.val := by
  have he := DFunLike.congr_arg (f := F.E.toIntermediateField.subtype)
    (F.primitive.autToPow_spec ℚ (AlgEquiv.restrictNormalHom F.E σ))
  rw [map_pow] at he
  exact he.trans (σ.restrictNormal_commutes F.E F.z)
/-- Restriction to the common division field suffices for the trace test
on an elementary subrepresentation, including the equality of endomorphisms. -/
theorem test (F : Data M ℓ) (D : FieldFactor M) (a : PrimaryIsogeny D ℓ) (hℓ : ℓ ≠ 0)
    (eligible : ∀ (r : ℕ) (σ : Galois), (∀ x : geometricGroup M.J, ℓ • x = 0 →
      galois M.J σ (galois M.J σ x) + r • x = M.action (M.op r) (galois M.J σ x)) →
      D.character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ a.prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
    (j : V →+ geometricGroup D.A) (hj : Function.Injective j)
    (hk : ∀ x, j x ∈ (onPoints a.h).ker) (he : ∀ x, ℓ • j x = 0)
    (ρ : Representation (ZMod ℓ) Gal(F.E/ℚ) V)
    (hρ : ∀ σ : Galois, ∀ x, j (ρ (AlgEquiv.restrictNormalHom F.E σ) x) = galois D.A σ (j x))
    (Q : HeightOneSpectrum (𝓞 F.E)) (hb : (Q.asIdeal.under ℤ).absNorm ∉ F.bad)
    (g : Gal(F.E/ℚ)) (hg : IsArithFrobAt ℤ g Q.asIdeal) :
    IsNilpotent ((ρ g-1)*(ρ g-((Q.asIdeal.under ℤ).absNorm : ZMod ℓ) • 1)) := by
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := F.E) closureQ g
  let r := (Q.asIdeal.under ℤ).absNorm
  have eqn := F.frobenius Q hb σ hg
  exact PrimaryFrobenius.nilpotent_on_elementary D a hℓ r (eligible r σ eqn) σ eqn j hj hk he _ (hρ σ)
/-- Transport a flag of subrepresentations on the finite division field
to the actual Galois-stable geometric subgroups. -/
theorem geometric_chain (F : Data M ℓ) [Fact ℓ.Prime] {A : AbelianScheme baseQ}
    (U : AddSubgroup (geometricGroup A)) [Module (ZMod ℓ) U]
    (ρ : Representation (ZMod ℓ) Gal(F.E/ℚ) U)
    (hρ : ∀ g : Galois, ∀ x : U, (ρ (AlgEquiv.restrictNormalHom F.E g) x).val = galois A g x.val)
    (step : Subrepresentation ρ → Subrepresentation ρ → Prop)
    (gen : ∀ S T, step S T → ∃ v : U, v ∉ S.toSubmodule ∧
      T.toSubmodule = S.toSubmodule ⊔ Submodule.span (ZMod ℓ) {v} ∧
      ((∀ g, ρ g v - v ∈ S.toSubmodule) ∨
        ∀ g, ρ g v - (F.primitive.autToPow ℚ g).val • v ∈ S.toSubmodule))
    (hflag : ReflTransGen step ⊥ ⊤) : PrimaryKernelFlag.Chain ℓ ⊥ U := by
  let π := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := closureQ) F.E
  let χ (g : Galois) : ZMod ℓ := (F.primitive.autToPow ℚ (π g)).val
  let hζ : IsPrimitiveRoot (F.z.val : closureQ) ℓ :=
    F.primitive.map_of_injective (f := F.E.toIntermediateField.subtype) Subtype.val_injective
  let space (T : Subrepresentation ρ) := GeometricFlagLayer.space U T.toSubmodule
  have one (S T) (h : step S T) : IsLayer ℓ (space S) (space T) := by
    obtain ⟨v,hv,ht,he⟩ := gen S T h
    apply GeometricFlagLayer.isLayer_of_line U (fun g ↦ ρ (π g)) hρ S.toSubmodule T.toSubmodule
      (fun g _ hx ↦ S.apply_mem_toSubmodule (π g) hx)
      (fun g _ hx ↦ T.apply_mem_toSubmodule (π g) hx) v hv ht χ hζ (root_compat F)
    exact he.imp (fun tr g ↦ tr (π g)) (fun cy g ↦ cy (π g))
  have chain {S T} (h : ReflTransGen step S T) : PrimaryKernelFlag.Chain ℓ (space S) (space T) := by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (one _ _ hs)
  have h := chain hflag
  change PrimaryKernelFlag.Chain ℓ (GeometricFlagLayer.space U ⊥) (GeometricFlagLayer.space U ⊤) at h
  rwa [GeometricFlagLayer.space_bot,GeometricFlagLayer.space_top] at h
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DivisionFieldRelations
