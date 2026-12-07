import Submission.Tower.Cohomology.InvariantKummerSimpleRootNormal
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.KummerExtension

/-!
# A quadratic involution on an anti-invariant simple Kummer extension

Suppose that `tau` is an involution of `E/F`, that `E` contains a primitive
cube root of unity, and that `tau(a) = a⁻¹`.  If `X³ - a` is the minimal
polynomial of a generator `beta`, then the semilinear assignment
`beta ↦ beta⁻¹` extends to an involution of the simple extension.

The construction uses a second copy of the target field whose `E`-algebra
structure is twisted by `tau`.  This turns the desired semilinear map into an
ordinary algebra homomorphism, to which the simple-extension theorem applies.
-/

open IntermediateField Polynomial

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false

universe u

private def TwistedTarget (R : Type u) := ULift.{0, u} R

private noncomputable instance twistedTargetField
    (R : Type*) [Field R] : Field (TwistedTarget R) :=
  (Equiv.ulift : ULift R ≃ R).field

private noncomputable def twistedTargetRingEquiv
    (R : Type*) [Field R] : TwistedTarget R ≃+* R where
  toEquiv := Equiv.ulift
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[instance_reducible] private noncomputable def twistedTargetAlgebra
    (F E R : Type*) [Field F] [Field E] [Field R]
    [Algebra F E] [Algebra F R] [Algebra E R]
    [IsScalarTower F E R] (tau : E ≃ₐ[F] E) :
    Algebra E (TwistedTarget R) :=
  ((twistedTargetRingEquiv R).symm.toRingHom.comp
    ((IsScalarTower.toAlgHom F E R).comp tau.toAlgHom).toRingHom).toAlgebra

/-- An anti-invariant irreducible cubic generator admits a unique-compatible
quadratic semilinear involution sending the generator to its inverse. -/
theorem exists_semilinear_involution_of_minpoly_cubic
    (F E R : Type*) [Field F] [Field E] [Field R]
    [Algebra F E] [Algebra F R] [Algebra E R]
    [IsScalarTower F E R] [FiniteDimensional F R]
    [FiniteDimensional E R]
    (tau : E ≃ₐ[F] E)
    (htau : ∀ x, tau (tau x) = x)
    (zeta : E) (hzeta : IsPrimitiveRoot zeta 3)
    (a : Eˣ) (ha : Units.map tau.toMonoidHom a = a⁻¹)
    (beta : R)
    (hbeta : beta ^ 3 = algebraMap E R (a : E))
    (hminpoly : minpoly E beta = X ^ 3 - C (a : E))
    (htop : adjoin E ({beta} : Set R) = ⊤) :
    ∃ T : R ≃ₐ[F] R,
      (∀ x : E, T (algebraMap E R x) = algebraMap E R (tau x)) ∧
      T beta = beta⁻¹ ∧
      ∀ x : R, T (T x) = x := by
  letI : Algebra E (TwistedTarget R) :=
    twistedTargetAlgebra F E R tau
  let betaInv : TwistedTarget R :=
    (twistedTargetRingEquiv R).symm beta⁻¹
  have haVal : tau (a : E) = (a : E)⁻¹ := by
    change tau.toMulEquiv.toMonoidHom (a : E) = (a : E)⁻¹
    simpa only [Units.coe_map, Units.val_inv_eq_inv_val] using
      congrArg Units.val ha
  have hbetaInv : betaInv ^ 3 = algebraMap E (TwistedTarget R) (a : E) := by
    apply (twistedTargetRingEquiv R).injective
    change (beta⁻¹) ^ 3 =
      IsScalarTower.toAlgHom F E R (tau (a : E))
    calc
      (beta⁻¹) ^ 3 = (beta ^ 3)⁻¹ := inv_pow beta 3
      _ = (algebraMap E R (a : E))⁻¹ := congrArg Inv.inv hbeta
      _ = algebraMap E R ((a : E)⁻¹) :=
        (map_inv₀ (algebraMap E R) (a : E)).symm
      _ = algebraMap E R (tau (a : E)) := by rw [haVal]
      _ = IsScalarTower.toAlgHom F E R (tau (a : E)) := rfl
  have hzetaTwisted :
      IsPrimitiveRoot (algebraMap E (TwistedTarget R) zeta) 3 :=
    hzeta.map_of_injective (algebraMap E (TwistedTarget R)).injective
  have hsplit :
      ((minpoly E beta).map (algebraMap E (TwistedTarget R))).Splits := by
    rw [hminpoly, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot hzetaTwisted hbetaInv
  have hroot :
      Polynomial.aeval betaInv (minpoly E beta) = 0 := by
    rw [hminpoly]
    simp [hbetaInv]
  obtain ⟨phi, hphi⟩ :=
    IntermediateField.exists_algHom_of_adjoin_splits_of_aeval
      (F := E) (E := R) (K := TwistedTarget R)
      (S := ({beta} : Set R))
      (fun s hs ↦ by
        simp only [Set.mem_singleton_iff] at hs
        subst s
        exact ⟨Algebra.IsIntegral.isIntegral beta, hsplit⟩)
      htop hroot
  let phiF : R →ₐ[F] R :=
    { toRingHom := (twistedTargetRingEquiv R).toRingHom.comp phi.toRingHom
      commutes' := fun x ↦ by
        change (twistedTargetRingEquiv R)
            (phi (algebraMap F R x)) = algebraMap F R x
        have hx : algebraMap F R x =
            algebraMap E R (algebraMap F E x) :=
          IsScalarTower.algebraMap_apply F E R x
        rw [hx, phi.commutes]
        rw [RingHom.algebraMap_toAlgebra]
        change (twistedTargetRingEquiv R)
            ((twistedTargetRingEquiv R).symm
              (IsScalarTower.toAlgHom F E R
                (tau (algebraMap F E x)))) = _
        rw [RingEquiv.apply_symm_apply, tau.commutes]
        rfl }
  have hphiF_injective : Function.Injective phiF := phiF.injective
  have hlinj : Function.Injective phiF.toLinearMap := hphiF_injective
  have hlSurj : Function.Surjective phiF.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hlinj
  have hphiF_surjective : Function.Surjective phiF := hlSurj
  let T : R ≃ₐ[F] R :=
    AlgEquiv.ofBijective phiF ⟨hphiF_injective, hphiF_surjective⟩
  have hTbase : ∀ x : E,
      T (algebraMap E R x) = algebraMap E R (tau x) := by
    intro x
    change (twistedTargetRingEquiv R) (phi (algebraMap E R x)) = _
    rw [phi.commutes]
    rfl
  have hTbeta : T beta = beta⁻¹ := by
    change (twistedTargetRingEquiv R) (phi beta) = beta⁻¹
    rw [hphi]
    exact (twistedTargetRingEquiv R).apply_symm_apply beta⁻¹
  refine ⟨T, hTbase, hTbeta, ?_⟩
  intro x
  have hx : x ∈ adjoin E ({beta} : Set R) := by
    rw [htop]
    exact mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      subst y
      rw [hTbeta, map_inv₀, hTbeta, inv_inv]
  | algebraMap y => rw [hTbase, hTbase, htau]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | inv x _ hx => simp only [map_inv₀, hx]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

/-- The concrete finite root span carries the semilinear involution whenever
the anti-invariant radicand is not a cube. -/
theorem finiteRootSpan_exists_semilinear_involution
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F E] [Algebra K E]
    [FiniteDimensional F E] [FiniteDimensional K E]
    [IsGalois K E] [CharZero K]
    (tau : E ≃ₐ[F] E) (htau : ∀ x, tau (tau x) = x)
    (zeta : E) (hzeta : IsPrimitiveRoot zeta 3)
    (a : Eˣ) (ha : Units.map tau.toMonoidHom a = a⁻¹)
    (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E)) :
    let R := finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    ∃ T : R ≃ₐ[F] R,
      (∀ x : E, T (algebraMap E R x) = algebraMap E R (tau x)) ∧
      T (chosenPowerRootInSpan K E 3 (by norm_num) a) =
        (chosenPowerRootInSpan K E 3 (by norm_num) a)⁻¹ ∧
      ∀ x : R, T (T x) = x := by
  dsimp only
  let R := finiteRootSpan K E 3 (by norm_num) a
  let beta : R := chosenPowerRootInSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  letI : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
  letI : FiniteDimensional F R := FiniteDimensional.trans F E R
  have hbeta : beta ^ 3 = algebraMap E R (a : E) := by
    apply Subtype.ext
    exact chosenPowerRoot_spec K E 3 (by norm_num) a
  have hirr : Irreducible (X ^ 3 - C (a : E)) := by
    have h :=
      (X_pow_sub_C_irreducible_iff_of_prime_pow
        (K := E) (p := 3) (by decide) (by decide)
        (n := 1) (by decide)).2 haNoncube
    simpa using h
  have hminpoly : minpoly E beta = X ^ 3 - C (a : E) := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hirr
      (by simp [hbeta])
      (monic_X_pow_sub_C (a : E) (by norm_num))
  exact exists_semilinear_involution_of_minpoly_cubic
    F E R tau htau zeta hzeta a ha beta hbeta hminpoly
      (finiteRootSpan_adjoin_chosenPowerRoot_eq_top K E 3 (by norm_num) a)

end Submission.Tower.Cohomology
