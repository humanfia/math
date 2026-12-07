-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/TraitPicardBound.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.GluedStalks
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.TraitStalks
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.FiberIndex
import Submission.Lib.GroupHomExtension.Descent
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open Submission.Lib.CurvePicard
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R K k : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{u}}
omit [IsAlgClosed k] in
private theorem point_ranges (g : X ⟶ Spec (.of R)) {j : Y ⟶ X} {y : Y ⟶ Spec (.of K)}
    {i : Z ⟶ X} {z : Z ⟶ Spec (.of k)} {ρ : R →+* k}
    (gen : IsPullback j y g (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (cls : IsPullback i z g (Spec.map (CommRingCat.ofHom ρ)))
    (sur : Function.Surjective ρ) {π : R} (hp : Irreducible π) (hk : RingHom.ker ρ = Ideal.span {π}) :
    (∀ x : X, π ∉ (g x).asIdeal → x ∈ Set.range j) ∧
      ∀ x : X, π ∈ (g x).asIdeal → x ∈ Set.range i := by
  constructor
  · intro x ht
    have bot : (g x).asIdeal = ⊥ := by
      by_contra h
      have hmax := (g x).isPrime.isMaximal h
      exact ht (eq_maximalIdeal hmax ▸ hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
    have e : g x = Spec.map (CommRingCat.ofHom (algebraMap R K)) (closedPoint K) := by
      apply PrimeSpectrum.ext
      change _ = (maximalIdeal K).comap (algebraMap R K)
      rw [bot,maximalIdeal_eq_bot]
      exact ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)).symm
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback gen x _ e
    exact ⟨w,hw⟩
  · intro x ht
    have h : g x ∈ Set.range (PrimeSpectrum.comap ρ) := by
      rw [range_comap_of_surjective _ _ sur,PrimeSpectrum.mem_zeroLocus,hk]
      exact (Ideal.span_singleton_le_iff_mem _).mpr ht
    obtain ⟨q,hq⟩ := h
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback cls x q hq.symm
    exact ⟨w,hw⟩
omit [IsDiscreteValuationRing R] in
private theorem integral_of_generic (g : X ⟶ Spec (.of R)) [Flat g]
    {j : Y ⟶ X} {y : Y ⟶ Spec (.of K)} [IsIntegral Y]
    (gen : IsPullback j y g (Spec.map (CommRingCat.ofHom (algebraMap R K)))) : IsIntegral X := by
  have := Submission.Lib.GroupHomExtension.generic_point_schematically_dense R K
  have := IsSchemeTheoreticallyDominant.of_isPullback gen.flip
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) gen.flip inferInstance
  have := IsSchemeTheoreticallyDominant.isReduced j
  have ir : IsIrreducible (Set.univ : Set X) := by
    rw [← j.denseRange.closure_range,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ Y).image _ j.continuous.continuousOn).closure
  have : IrreducibleSpace X := (irreducibleSpace_def X).mpr ir
  exact isIntegral_of_irreducibleSpace_of_isReduced X
/-- On the complete trait one exponent works for every generic line class.
The generic curve is integral and valuative; the reduced special fiber is
valuative except for finitely many closed ordinary double points. -/
theorem trait_picard_bound (g : X ⟶ Spec (.of R)) [Flat g] [IsLocallyNoetherian X]
    {j : Y ⟶ X} {y : Y ⟶ Spec (.of K)} [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    {i : Z ⟶ X} {z : Z ⟶ Spec (.of k)} [LocallyOfFiniteType z] [AlgebraicGeometry.IsReduced Z]
    {ρ : R →+* k} (gen : IsPullback j y g (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (cls : IsPullback i z g (Spec.map (CommRingCat.ofHom ρ))) (sur : Function.Surjective ρ)
    {π : R} (hp : Irreducible π) [IsPrecomplete (Ideal.span {π}) R] (hk : RingHom.ker ρ = Ideal.span {π})
    (val : ∀ y : Y, PreValuationRing (Y.presheaf.stalk y)) (sh : ∀ z : Z, ValuativeOrNodal (Z.presheaf.stalk z))
    (fin : Set.Finite {z : Z | ¬IsDomain (Z.presheaf.stalk z)})
    (closed : ∀ z : Z, ¬IsDomain (Z.presheaf.stalk z) → IsClosed {z}) :
    ∃ n : ℕ, 0 < n ∧ ∀ L : Picard.Group Y, ∃ M : Picard.Group X, Picard.pull j M = L^n := by
  have : IsIntegral X := integral_of_generic g gen
  have := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) gen.flip inferInstance
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) gen.flip inferInstance
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ρ) sur
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) cls.flip inferInstance
  obtain ⟨rg,rc⟩ := point_ranges g gen cls sur hp hk
  let S := {w : Z | ¬IsDomain (Z.presheaf.stalk w)}
  have fac (v : Y) : UniqueFactorizationMonoid (Y.presheaf.stalk v) := by
    have := val v
    have : ValuationRing (Y.presheaf.stalk v) := ⟨⟩
    have : IsPrincipalIdealRing (Y.presheaf.stalk v) := inferInstance
    infer_instance
  obtain ⟨n,hn,all⟩ := common_cartier_index (fun x : X ↦ ↥(X.presheaf.stalk x)) (i '' S)
    (fin.image i) (by
      intro x hx I
      by_cases c : π ∈ (g x).asIdeal
      · obtain ⟨w,rfl⟩ := rc x c
        have hd : IsDomain (Z.presheaf.stalk w) := by
          by_contra bad
          exact hx ⟨w,bad,rfl⟩
        have hv : PreValuationRing (Z.presheaf.stalk w) := by
          rcases sh w with h | ⟨a,b,ha,hb,hab,_⟩
          · exact h.2
          · exact ((mul_ne_zero ha hb) hab).elim
        have h := factorial_of_valuative_reduction (i.stalkMap w).hom (i.stalkMap_surjective w)
          (stalkScalar_regular g (IsRegular.of_ne_zero hp.ne_zero) (i w)).left (closed_stalk_kernel cls sur hk w)
        have := h.2
        exact divHull_factorial I (IsNoetherian.noetherian _)
      · obtain ⟨v,rfl⟩ := rg x c
        have := fac v
        let e := (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv
        have := e.toMulEquiv.uniqueFactorizationMonoid_iff.mpr (fac v)
        exact divHull_factorial I (IsNoetherian.noetherian _)) (by
      rintro _ ⟨w,hw,rfl⟩
      rcases sh w with h | ⟨a,b,ha,hb,hab,hm⟩
      · exact (hw h.1).elim
      · let := (stalkScalar g (i w)).hom.toAlgebra
        exact index_of_nodal_reduction hp (i.stalkMap w).hom (i.stalkMap_surjective w)
          (stalkScalar_regular g (IsRegular.of_ne_zero hp.ne_zero) (i w)) (closed_stalk_kernel cls sur hk w)
          ha hb hab hm (closed_scalar_lifts cls sur w (closed w hw))
          (horizontal_valuative g j π rg val (i w)))
  exact ⟨n,hn,fixed_multiple j n all fac⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
