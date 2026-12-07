import Submission.Tower.Cohomology.CentralInvolutionFixedField
import Submission.Tower.Cohomology.CubicQuadraticUnramifiedDescent
import Submission.Tower.Cohomology.KummerEverywhereUnramified
import Submission.Tower.CyclotomicAntiInvariantKummerAdjustment

/-!
# Descent involution on a cyclotomic simple Kummer root span

For a non-cube radicand made anti-invariant by the quadratic adjustment,
the simple cubic root span carries an involution extending cyclotomic
conjugation and inverting the chosen root.  Anti-invariance of the power
cochain makes this involution central with respect to the Galois group over
the cyclotomic field.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical nonZeroDivisors

set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

section

variable (F L : Type)
  [Field F] [CharZero F] [NumberField F]
  [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]
  (hcubic : Module.finrank ℚ F = 3)
  (hP : IsPGroup 3 (L ≃ₐ[F] L))

local notation "K" => CyclotomicField 3 F

private def CyclotomicTensorType :=
  (fun (_ : hcubic = hcubic) (_ : hP = hP) => K ⊗[F] L) rfl rfl

local notation "E" => CyclotomicTensorType F L hcubic hP

noncomputable local instance cyclotomicRootTensorField : Field E :=
  (cyclotomicThree_tensor_isField_of_cubic_pGroup
    F L hcubic hP).toField

noncomputable local instance cyclotomicRootTensorFAlgebra : Algebra F E := by
  change Algebra F (K ⊗[F] L)
  infer_instance

noncomputable local instance cyclotomicRootTensorFModule : Module F E :=
  Algebra.toModule

noncomputable local instance cyclotomicRootTensorAlgebra : Algebra K E :=
  Algebra.TensorProduct.leftAlgebra

noncomputable local instance cyclotomicRootTensorModule : Module K E :=
  Algebra.toModule

noncomputable local instance cyclotomicRootTensorFiniteDimensional :
    @FiniteDimensional K E _ _
      (cyclotomicRootTensorModule F L hcubic hP) := by
  change @FiniteDimensional K (K ⊗[F] L) _ _
    (cyclotomicRootTensorModule F L hcubic hP)
  exact Module.Finite.base_change F K L

noncomputable local instance cyclotomicRootTensorIsGalois : IsGalois K E :=
  (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1

private noncomputable def cyclotomicRootTensorBaseChangeEquiv :
    Gal(L/F) ≃* Gal(E/K) := by
  change Gal(L/F) ≃*
    Gal(((CyclotomicField 3 F) ⊗[F] L)/(CyclotomicField 3 F))
  exact cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP

private noncomputable def cyclotomicRootTensorRight : L →ₐ[F] E := by
  change L →ₐ[F] ((CyclotomicField 3 F) ⊗[F] L)
  exact Algebra.TensorProduct.includeRight

private theorem cyclotomicRootTensorBaseChangeEquiv_apply_right
    (sigma : Gal(L/F)) (y : L) :
    cyclotomicRootTensorBaseChangeEquiv F L hcubic hP sigma
        (cyclotomicRootTensorRight F L hcubic hP y) =
      cyclotomicRootTensorRight F L hcubic hP (sigma y) := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  change tensorBaseChangeAut F K L sigma
      (Algebra.TensorProduct.includeRight y) =
    Algebra.TensorProduct.includeRight (sigma y)
  rfl

private noncomputable def cyclotomicRootTransportZModTwo
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) :
    Gal(E/K) × Gal(E/K) → ZMod 3 :=
  fun gh ↦ c
    ((cyclotomicRootTensorBaseChangeEquiv F L hcubic hP).symm gh.1,
      (cyclotomicRootTensorBaseChangeEquiv F L hcubic hP).symm gh.2)

noncomputable local instance cyclotomicRootTensorFiniteDimensionalOverF :
    @FiniteDimensional F E _ _
      (cyclotomicRootTensorFModule F L hcubic hP) := by
  change @FiniteDimensional F (K ⊗[F] L) _ _
    (cyclotomicRootTensorFModule F L hcubic hP)
  exact Module.Finite.tensorProduct F K L

noncomputable local instance cyclotomicRootTensorNumberField :
    NumberField E := by
  exact @NumberField.of_module_finite F E _ _ _
    (cyclotomicRootTensorFAlgebra F L hcubic hP)
    (cyclotomicRootTensorFiniteDimensionalOverF F L hcubic hP)

/-- Viewed through its right tensor factor, the cyclotomic tensor stage is
quadratic over `L`. -/
private theorem cyclotomicRootTensor_finrank_right :
    letI : Algebra L E :=
      (cyclotomicRootTensorRight F L hcubic hP).toRingHom.toAlgebra
    Module.finrank L E = 2 := by
  letI : Algebra F E := by
    change Algebra F (K ⊗[F] L)
    infer_instance
  letI hFModule : Module F E := Algebra.toModule
  letI hFiniteFE : @FiniteDimensional F E _ _ hFModule := by
    change @FiniteDimensional F (K ⊗[F] L) _ _ _
    exact Module.Finite.tensorProduct F K L
  letI : Algebra L E :=
    (cyclotomicRootTensorRight F L hcubic hP).toRingHom.toAlgebra
  letI hLModule : Module L E := Algebra.toModule
  letI hTowerFLE : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    change algebraMap F E x =
      cyclotomicRootTensorRight F L hcubic hP (algebraMap F L x)
    exact ((cyclotomicRootTensorRight F L hcubic hP).commutes x).symm)
  letI : @FiniteDimensional L E _ _ hLModule := by
    exact @Module.Finite.of_restrictScalars_finite F L E
      _ _ _ hFModule hLModule _ hTowerFLE hFiniteFE
  letI : Module.Free L E :=
    @Module.Free.of_divisionRing L E _ _ hLModule
  have htower := Module.finrank_mul_finrank F L E
  have htensor : Module.finrank F E =
      Module.finrank F K * Module.finrank F L := by
    change Module.finrank F (K ⊗[F] L) = _
    exact Module.finrank_tensorProduct
  have hcancel : Module.finrank F L * Module.finrank L E =
      Module.finrank F L * 2 := by
    calc
      Module.finrank F L * Module.finrank L E = Module.finrank F E := htower
      _ = Module.finrank F K * Module.finrank F L := htensor
      _ = 2 * Module.finrank F L := by
        rw [cyclotomicThree_finrank_of_cubic F hcubic]
      _ = Module.finrank F L * 2 := Nat.mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hcancel

/-- A genuinely non-cube radicand makes the simple cubic root span have
relative degree exactly three over the tensor stage. -/
private theorem cyclotomicRootSpan_finrank_over_tensor_eq_three
    (a : Eˣ) (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E)) :
    Module.finrank E
      (Cohomology.finiteRootSpan K E 3 (by norm_num) a) = 3 := by
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  let beta : R :=
    Cohomology.chosenPowerRootInSpan K E 3 (by norm_num) a
  letI : FiniteDimensional E R :=
    Cohomology.finiteRootSpan_finiteDimensional_over_extension
      K E 3 (by norm_num) a
  have hbeta : beta ^ 3 = algebraMap E R (a : E) := by
    apply Subtype.ext
    exact Cohomology.chosenPowerRoot_spec K E 3 (by norm_num) a
  have hirr : Irreducible
      (Polynomial.X ^ 3 - Polynomial.C (a : E)) := by
    have h :=
      (X_pow_sub_C_irreducible_iff_of_prime_pow
        (p := 3) (by decide) (by decide)
        (n := 1) (by decide)).2 haNoncube
    simpa using h
  have hminpoly : minpoly E beta =
      Polynomial.X ^ 3 - Polynomial.C (a : E) := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hirr
      (by simp [hbeta])
      (Polynomial.monic_X_pow_sub_C (a : E) (by norm_num))
  have htop : IntermediateField.adjoin E ({beta} : Set R) = ⊤ := by
    exact Cohomology.finiteRootSpan_adjoin_chosenPowerRoot_eq_top
      K E 3 (by norm_num) a
  calc
    Module.finrank E R =
        Module.finrank E (⊤ : IntermediateField E R) :=
      (@IntermediateField.finrank_top' E _ R _ _).symm
    _ = Module.finrank E
        (IntermediateField.adjoin E ({beta} : Set R)) := by rw [htop]
    _ = (minpoly E beta).natDegree :=
      IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral beta)
    _ = 3 := by
      rw [hminpoly, Polynomial.natDegree_X_pow_sub_C]

/-- The exact local obstruction criterion specialized to the non-cube
cyclotomic root span. -/
private theorem
    cyclotomicRootSpan_isEverywhereUnramified_of_localConditions
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (hbPower : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E))
    (hlocal : Cohomology.CubicKummerLocalConditions E a) :
    let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    letI : NumberField R := NumberField.of_module_finite K R
    IsEverywhereUnramified E R := by
  dsimp only
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  letI : NumberField R := NumberField.of_module_finite K R
  letI : IsScalarTower K E R := inferInstance
  letI : FiniteDimensional K R := FiniteDimensional.trans K E R
  let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, hbPower g⟩
  letI : IsGalois K R :=
    Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K) a hinv
  letI : IsGalois E R := IsGalois.tower_top_of_isGalois K E R
  have hmuE : (primitiveRoots 3 E).Nonempty := by
    refine ⟨algebraMap K E (IsCyclotomicExtension.zeta 3 F K), ?_⟩
    exact (mem_primitiveRoots (by norm_num : 0 < 3)).2
      ((IsCyclotomicExtension.zeta_spec 3 F K).map_of_injective
        (algebraMap K E).injective)
  exact
    Cohomology.cubicKummerGeneratedExtension_isEverywhereUnramified_of_localConditions
      (Base := E) (L := R)
      (cyclotomicRootSpan_finrank_over_tensor_eq_three
        F L hcubic hP a haNoncube)
      hmuE a
      (Cohomology.chosenUnitRootInSpan K E 3 (by norm_num) a)
      (Cohomology.chosenUnitRootInSpan_spec K E 3 (by norm_num) a)
      (Cohomology.finiteRootSpan_adjoin_chosenPowerRoot_eq_top
        K E 3 (by norm_num) a)
      hlocal.1 hlocal.2

/-- The non-cube root span has a central quadratic descent involution. -/
theorem cyclotomicThree_nonCube_finiteRootSpan_involution
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹)
    (hbAnti : ∀ g,
      cyclotomicThreeTensorUnitConjugation F L hcubic hP (b g) = (b g)⁻¹)
    (hbPower : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E)) :
    let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    ∃ T : R ≃ₐ[F] R,
      (∀ x : E, T (algebraMap E R x) =
        algebraMap E R
          (cyclotomicThreeTensorConjugation F L hcubic hP x)) ∧
      T (Cohomology.chosenPowerRootInSpan K E 3 (by norm_num) a) =
        (Cohomology.chosenPowerRootInSpan K E 3 (by norm_num) a)⁻¹ ∧
      (∀ x : R, T (T x) = x) ∧
      ∀ (s : R ≃ₐ[K] R) (x : R), T (s x) = s (T x) := by
  dsimp only
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  have ha' : Units.map
      (cyclotomicThreeTensorConjugation F L hcubic hP).toMonoidHom a =
      a⁻¹ := by
    exact ha
  obtain ⟨T, hTbase, hTbeta, hTinvol⟩ :=
    Cohomology.finiteRootSpan_exists_semilinear_involution
      F K E (cyclotomicThreeTensorConjugation F L hcubic hP)
      (cyclotomicThreeTensorConjugation_involutive F L hcubic hP)
      (algebraMap K E (IsCyclotomicExtension.zeta 3 F K))
      ((IsCyclotomicExtension.zeta_spec 3 F K).map_of_injective
        (algebraMap K E).injective)
      a ha' haNoncube
  refine ⟨T, hTbase, hTbeta, hTinvol, ?_⟩
  apply Cohomology.finiteRootSpan_semilinear_involution_central
    F K E (cyclotomicThreeTensorConjugation F L hcubic hP)
    (IsCyclotomicExtension.zeta 3 F K)
    (IsCyclotomicExtension.zeta_spec 3 F K)
    (cyclotomicThreeTensorConjugation_mappedZeta F L hcubic hP)
    a b hbPower
  · intro g
    exact hbAnti g
  · exact cyclotomicThreeTensorConjugation_commutes_galois
      F L hcubic hP
  · exact hTbase
  · exact hTbeta

/-- An automorphism extending cyclotomic conjugation is nontrivial because it
moves the embedded primitive cube root. -/
theorem cyclotomicThree_semilinear_extension_ne_one
    (R : Type) [Field R]
    [Algebra F R] [Algebra K R] [Algebra E R]
    [IsScalarTower K E R]
    (T : R ≃ₐ[F] R)
    (hTbase : ∀ x : E, T (algebraMap E R x) =
      algebraMap E R
        (cyclotomicThreeTensorConjugation F L hcubic hP x)) :
    T ≠ 1 := by
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  let u : R := algebraMap K R zeta
  have hzetaNe : zeta⁻¹ ≠ zeta := by
    intro hzetaInv
    have hsquare : zeta ^ 2 = 1 := by
      calc
        zeta ^ 2 = zeta * zeta := pow_two zeta
        _ = zeta * zeta⁻¹ := congrArg (zeta * ·) hzetaInv.symm
        _ = 1 := mul_inv_cancel₀
          ((IsCyclotomicExtension.zeta_spec 3 F K).ne_zero (by norm_num))
    exact (IsCyclotomicExtension.zeta_spec 3 F K).pow_ne_one_of_pos_of_lt
      (by norm_num) (by norm_num) hsquare
  have hTu : T u ≠ u := by
    have hmap : T u = u⁻¹ := by
      dsimp only [u]
      calc
        T (algebraMap K R zeta) =
            T (algebraMap E R (algebraMap K E zeta)) := by
          exact congrArg T
            (IsScalarTower.algebraMap_apply K E R zeta)
        _ = algebraMap E R
              (cyclotomicThreeTensorConjugation F L hcubic hP
                (algebraMap K E zeta)) := hTbase _
        _ = algebraMap E R ((algebraMap K E zeta)⁻¹) := by
          have hzetaMap :=
            cyclotomicThreeTensorConjugation_mappedZeta
              F L hcubic hP
          exact congrArg (algebraMap E R) hzetaMap
        _ = (algebraMap K R zeta)⁻¹ := by
          rw [map_inv₀]
          exact congrArg Inv.inv
            (IsScalarTower.algebraMap_apply K E R zeta).symm
    rw [hmap]
    simpa only [u, map_inv₀] using
      (algebraMap K R).injective.ne hzetaNe
  intro hTone
  apply hTu
  rw [hTone]
  rfl

/-- Cyclotomic specialization of the two-coset descent criterion, including
the upgrade from centrality over the cyclotomic field to centrality over the
original field. -/
theorem cyclotomicThree_semilinear_extension_isGalois_and_central
    (R : Type) [Field R]
    [Algebra F R] [Algebra K R] [Algebra E R]
    [IsScalarTower F K R] [IsScalarTower K E R]
    [FiniteDimensional F R] [FiniteDimensional K R]
    [IsGalois K R]
    (T : R ≃ₐ[F] R)
    (hTbase : ∀ x : E, T (algebraMap E R x) =
      algebraMap E R
        (cyclotomicThreeTensorConjugation F L hcubic hP x))
    (hcentralK : ∀ (s : R ≃ₐ[K] R) (x : R),
      T (s x) = s (T x)) :
    IsGalois F R ∧
      (∀ (s : R ≃ₐ[F] R) (x : R), T (s x) = s (T x)) ∧
      Function.Surjective
        (Cohomology.semilinearCosetMap F K R T) := by
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  let u : R := algebraMap K R zeta
  have hu : ∀ s : Gal(R/K), s u = u := by
    intro s
    exact s.commutes zeta
  have hzetaNe : zeta⁻¹ ≠ zeta := by
    intro hzetaInv
    have hsquare : zeta ^ 2 = 1 := by
      calc
        zeta ^ 2 = zeta * zeta := pow_two zeta
        _ = zeta * zeta⁻¹ := congrArg (zeta * ·) hzetaInv.symm
        _ = 1 := mul_inv_cancel₀
          ((IsCyclotomicExtension.zeta_spec 3 F K).ne_zero (by norm_num))
    exact (IsCyclotomicExtension.zeta_spec 3 F K).pow_ne_one_of_pos_of_lt
      (by norm_num) (by norm_num) hsquare
  have hTu : T u ≠ u := by
    have hmap : T u = u⁻¹ := by
      dsimp only [u]
      calc
        T (algebraMap K R zeta) =
            T (algebraMap E R (algebraMap K E zeta)) := by
          exact congrArg T
            (IsScalarTower.algebraMap_apply K E R zeta)
        _ = algebraMap E R
              (cyclotomicThreeTensorConjugation F L hcubic hP
                (algebraMap K E zeta)) := hTbase _
        _ = algebraMap E R ((algebraMap K E zeta)⁻¹) := by
          have hzetaMap :=
            cyclotomicThreeTensorConjugation_mappedZeta
              F L hcubic hP
          exact congrArg (algebraMap E R) hzetaMap
        _ = (algebraMap K R zeta)⁻¹ := by
          rw [map_inv₀]
          exact congrArg Inv.inv
            (IsScalarTower.algebraMap_apply K E R zeta).symm
    rw [hmap]
    simpa only [u, map_inv₀] using
      (algebraMap K R).injective.ne hzetaNe
  have hdim : Module.finrank F R = 2 * Module.finrank K R := by
    calc
      Module.finrank F R =
          Module.finrank F K * Module.finrank K R :=
        (Module.finrank_mul_finrank F K R).symm
      _ = 2 * Module.finrank K R := by
        rw [cyclotomicThree_finrank_of_cubic F hcubic]
  have hcentral : ∀ s : Gal(R/K),
      Commute T (s.restrictScalars F) := by
    intro s
    apply AlgEquiv.ext
    intro x
    exact hcentralK s x
  have hgal := Cohomology.isGalois_of_extra_semilinear_automorphism
    F K R T u hu hTu hdim
  have hcent := Cohomology.extra_semilinear_automorphism_central
    F K R T u hu hTu hdim hcentral
  have hcoset := Cohomology.semilinearCosetMap_surjective
    F K R T u hu hTu hdim
  refine ⟨hgal, ?_, hcoset⟩
  intro s x
  exact DFunLike.congr_fun (hcent s).eq x

/-- Any root-span involution extending cyclotomic conjugation supplies the
missing coset of automorphisms, so the root span is Galois over the original
base field. -/
theorem cyclotomicThree_finiteRootSpan_isGalois_over_base
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (hbPower : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3) :
    let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    ∀ (T : R ≃ₐ[F] R),
      (∀ x : E, T (algebraMap E R x) =
        algebraMap E R
          (cyclotomicThreeTensorConjugation F L hcubic hP x)) →
      IsGalois F R := by
  dsimp only
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  letI : Module F R := Algebra.toModule
  letI : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F K E := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun _ => rfl
  letI : IsScalarTower K E R := inferInstance
  letI hscalarFKR : IsScalarTower F K R := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun x => by
      change algebraMap F R x = algebraMap K R (algebraMap F K x)
      rw [IsScalarTower.algebraMap_apply F E R,
        IsScalarTower.algebraMap_apply K E R,
        IsScalarTower.algebraMap_apply F K E]
  letI hfiniteKR : FiniteDimensional K R :=
    FiniteDimensional.trans K E R
  letI hfiniteFR : FiniteDimensional F R :=
    FiniteDimensional.trans F K R
  let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, hbPower g⟩
  letI hgaloisKR : IsGalois K R :=
    Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K) a hinv
  intro T hTbase
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  let u : R := algebraMap K R zeta
  have hu : ∀ s : Gal(R/K), s u = u := by
    intro s
    exact s.commutes zeta
  have hzetaNe : zeta⁻¹ ≠ zeta := by
    intro hzetaInv
    have hsquare : zeta ^ 2 = 1 := by
      calc
        zeta ^ 2 = zeta * zeta := pow_two zeta
        _ = zeta * zeta⁻¹ := congrArg (zeta * ·) hzetaInv.symm
        _ = 1 := mul_inv_cancel₀
          ((IsCyclotomicExtension.zeta_spec 3 F K).ne_zero (by norm_num))
    exact (IsCyclotomicExtension.zeta_spec 3 F K).pow_ne_one_of_pos_of_lt
      (by norm_num) (by norm_num) hsquare
  have hTu : T u ≠ u := by
    have hmap : T u = u⁻¹ := by
      dsimp only [u]
      calc
        T u = T (algebraMap E R (algebraMap K E zeta)) := by
          exact congrArg T
            (IsScalarTower.algebraMap_apply K E R zeta)
        _ = algebraMap E R
              (cyclotomicThreeTensorConjugation F L hcubic hP
                (algebraMap K E zeta)) := hTbase _
        _ = algebraMap E R ((algebraMap K E zeta)⁻¹) := by
          have hzetaMap :=
            cyclotomicThreeTensorConjugation_mappedZeta
              F L hcubic hP
          exact congrArg (algebraMap E R) hzetaMap
        _ = u⁻¹ := by
          dsimp only [u]
          rw [map_inv₀]
          exact congrArg Inv.inv
            (IsScalarTower.algebraMap_apply K E R zeta).symm
    rw [hmap]
    simpa only [u, map_inv₀] using
      (algebraMap K R).injective.ne hzetaNe
  have hdim : Module.finrank F R = 2 * Module.finrank K R := by
    calc
      Module.finrank F R =
          Module.finrank F K * Module.finrank K R :=
        (Module.finrank_mul_finrank F K R).symm
      _ = 2 * Module.finrank K R := by
        rw [cyclotomicThree_finrank_of_cubic F hcubic]
  exact @Cohomology.isGalois_of_extra_semilinear_automorphism
    F K R _ _ _ _ _ _ hscalarFKR hfiniteFR hfiniteKR hgaloisKR
    T u hu hTu hdim

/-- The right tensor factor, codomain-restricted to a fixed field once its
image is known to be fixed by the involution. -/
noncomputable def cyclotomicThreeRightFactorToFixedField
    (R : Type) [Field R]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R]
    (T : R ≃ₐ[F] R)
    (hfix : ∀ y : L,
      algebraMap E R ((1 : K) ⊗ₜ[F] y) ∈
        Cohomology.centralInvolutionFixedField F R T) :
    L →ₐ[F] Cohomology.centralInvolutionFixedField F R T := by
  let iL : L →ₐ[F] E := Algebra.TensorProduct.includeRight
  let f : L →ₐ[F] R :=
    (IsScalarTower.toAlgHom F E R).comp iL
  exact f.codRestrict
    (Cohomology.centralInvolutionFixedField F R T).toSubalgebra hfix

@[simp]
theorem cyclotomicThreeRightFactorToFixedField_apply
    (R : Type) [Field R]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R]
    (T : R ≃ₐ[F] R)
    (hfix : ∀ y : L,
      algebraMap E R ((1 : K) ⊗ₜ[F] y) ∈
        Cohomology.centralInvolutionFixedField F R T)
    (y : L) :
    ((cyclotomicThreeRightFactorToFixedField
      F L hcubic hP R T hfix y :
        Cohomology.centralInvolutionFixedField F R T) : R) =
      algebraMap E R ((1 : K) ⊗ₜ[F] y) := by
  change IsScalarTower.toAlgHom F E R
      (Algebra.TensorProduct.includeRight y) = _
  rfl

theorem cyclotomicThreeRightFactorToFixedField_injective
    (R : Type) [Field R]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R]
    (T : R ≃ₐ[F] R)
    (hfix : ∀ y : L,
      algebraMap E R ((1 : K) ⊗ₜ[F] y) ∈
        Cohomology.centralInvolutionFixedField F R T) :
    Function.Injective
      (cyclotomicThreeRightFactorToFixedField
        F L hcubic hP R T hfix) :=
  RingHom.injective _

/-- The fixed-field restriction equivalence is compatible with the original
right tensor factor.  Thus restricting its image automorphism to `L` agrees
with first restricting a `K`-automorphism of `R` to the tensor stage `E` and
then undoing cyclotomic base change. -/
theorem cyclotomicThree_fixedField_restrictionEquiv_commutes
    (R : Type) [Field R]
    [Algebra F R] [Algebra K R] [Algebra E R]
    [IsScalarTower F K R] [IsScalarTower F E R] [IsScalarTower K E R]
    [FiniteDimensional F R] [FiniteDimensional K R]
    [IsGalois F R] [IsGalois K R]
    (T : R ≃ₐ[F] R)
    (hcentral : ∀ s : Gal(R/F), Commute T s)
    (hcoset : Function.Surjective
      (Cohomology.semilinearCosetMap F K R T))
    (hdegree : Module.finrank F
      (Cohomology.centralInvolutionFixedField F R T) =
        Module.finrank K R)
    (hfix : ∀ y : L,
      algebraMap E R ((1 : K) ⊗ₜ[F] y) ∈
        Cohomology.centralInvolutionFixedField F R T) :
    let D := Cohomology.centralInvolutionFixedField F R T
    let i : L →ₐ[F] D :=
      cyclotomicThreeRightFactorToFixedField
        F L hcubic hP R T hfix
    letI : Algebra L D := i.toRingHom.toAlgebra
    letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (i.commutes x).symm)
    let eD := Cohomology.centralInvolutionFixedField_restrictionEquiv
      F K R T hcentral hcoset hdegree
    let eE := cyclotomicRootTensorBaseChangeEquiv F L hcubic hP
    ∀ s : Gal(R/K),
      AlgEquiv.restrictNormalHom L (eD s) =
        eE.symm (Cohomology.galoisRestrictionHom K E R s) := by
  dsimp only
  let D := Cohomology.centralInvolutionFixedField F R T
  let i : L →ₐ[F] D :=
    cyclotomicThreeRightFactorToFixedField F L hcubic hP R T hfix
  letI : Algebra L D := i.toRingHom.toAlgebra
  letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    exact (i.commutes x).symm)
  let eD := Cohomology.centralInvolutionFixedField_restrictionEquiv
    F K R T hcentral hcoset hdegree
  let eE := cyclotomicRootTensorBaseChangeEquiv F L hcubic hP
  intro s
  apply AlgEquiv.ext
  intro y
  apply (algebraMap L D).injective
  apply Subtype.ext
  let g := Cohomology.galoisRestrictionHom K E R s
  let sigma := eE.symm g
  have he : eE sigma = g := eE.apply_symm_apply g
  have hi (z : L) : algebraMap D R (i z) =
      algebraMap E R (cyclotomicRootTensorRight F L hcubic hP z) := by
    dsimp only [i, cyclotomicRootTensorRight]
    exact cyclotomicThreeRightFactorToFixedField_apply
      F L hcubic hP R T hfix z
  calc
    algebraMap D R
        (algebraMap L D ((AlgEquiv.restrictNormalHom L (eD s)) y)) =
        algebraMap D R (eD s (algebraMap L D y)) := by
          exact congrArg (algebraMap D R)
            (AlgEquiv.restrictNormal_commutes (eD s) L y)
    _ = s (algebraMap D R (algebraMap L D y)) := by
      exact Cohomology.centralInvolutionFixedField_restrictionEquiv_apply
        F K R T hcentral hcoset hdegree s (algebraMap L D y)
    _ = s (algebraMap E R
        (cyclotomicRootTensorRight F L hcubic hP y)) := by
      rw [show algebraMap L D y = i y by rfl]
      rw [hi]
    _ = algebraMap E R
        (g (cyclotomicRootTensorRight F L hcubic hP y)) := by
      exact (AlgEquiv.restrictNormal_commutes s E
        (cyclotomicRootTensorRight F L hcubic hP y)).symm
    _ = algebraMap E R
        (cyclotomicRootTensorRight F L hcubic hP (sigma y)) := by
      apply congrArg (algebraMap E R)
      rw [← he]
      exact cyclotomicRootTensorBaseChangeEquiv_apply_right
        F L hcubic hP sigma y
    _ = algebraMap D R (i (sigma y)) := by
      exact (hi (sigma y)).symm
    _ = algebraMap D R (algebraMap L D (sigma y)) := by rfl

/-- The non-cube anti-invariant root span descends to the fixed field of a
central involution.  The fixed field is Galois over `F`, has the same degree
over `F` as the root span has over `K`, and contains the original `L` factor. -/
theorem cyclotomicThree_nonCube_finiteRootSpan_fixedField
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹)
    (hbAnti : ∀ g,
      cyclotomicThreeTensorUnitConjugation F L hcubic hP (b g) = (b g)⁻¹)
    (hbPower : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E)) :
    let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    ∃ T : R ≃ₐ[F] R,
      (∀ x : E, T (algebraMap E R x) =
        algebraMap E R
          (cyclotomicThreeTensorConjugation F L hcubic hP x)) ∧
      T (Cohomology.chosenPowerRootInSpan K E 3 (by norm_num) a) =
        (Cohomology.chosenPowerRootInSpan K E 3 (by norm_num) a)⁻¹ ∧
      (∀ x : R, T (T x) = x) ∧
      (∀ (s : R ≃ₐ[K] R) (x : R), T (s x) = s (T x)) ∧
      IsGalois F R ∧
      (∀ (s : R ≃ₐ[F] R) (x : R), T (s x) = s (T x)) ∧
      let D := Cohomology.centralInvolutionFixedField F R T
      IsGalois F D ∧
      Module.finrank D R = 2 ∧
      Module.finrank F D = Module.finrank K R ∧
      ∃ i : L →ₐ[F] D,
        Function.Injective i ∧
        (∀ y : L, ((i y : D) : R) =
          algebraMap E R ((1 : K) ⊗ₜ[F] y)) ∧
        letI : Algebra L D := i.toRingHom.toAlgebra
        letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
          apply RingHom.ext
          intro x
          exact (i.commutes x).symm)
        ∃ e : Gal(R/K) ≃* Gal(D/F), ∀ s : Gal(R/K),
          AlgEquiv.restrictNormalHom L (e s) =
            (cyclotomicRootTensorBaseChangeEquiv
              F L hcubic hP).symm
              (Cohomology.galoisRestrictionHom K E R s) := by
  dsimp only
  obtain ⟨T, hTbase, hTbeta, hTinvol, hTcentralK⟩ :=
    cyclotomicThree_nonCube_finiteRootSpan_involution
      F L hcubic hP a b ha hbAnti hbPower haNoncube
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  letI : Module F R := Algebra.toModule
  letI : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F K E := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun _ => rfl
  letI : IsScalarTower K E R := inferInstance
  letI : IsScalarTower F K R := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun x => by
      change algebraMap F R x = algebraMap K R (algebraMap F K x)
      rw [IsScalarTower.algebraMap_apply F E R,
        IsScalarTower.algebraMap_apply K E R,
        IsScalarTower.algebraMap_apply F K E]
  letI : FiniteDimensional K R := FiniteDimensional.trans K E R
  letI : FiniteDimensional F R := FiniteDimensional.trans F K R
  let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, hbPower g⟩
  letI : IsGalois K R :=
    Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K) a hinv
  have hGC := cyclotomicThree_semilinear_extension_isGalois_and_central
    F L hcubic hP R T hTbase hTcentralK
  letI : IsGalois F R := hGC.1
  have hTne : T ≠ 1 :=
    cyclotomicThree_semilinear_extension_ne_one
      F L hcubic hP R T hTbase
  have hcentral : ∀ s : Gal(R/F), Commute T s := by
    intro s
    apply AlgEquiv.ext
    intro x
    exact hGC.2.1 s x
  have hDgal := Cohomology.centralInvolutionFixedField_isGalois
    F R T hcentral
  have hDtwo := Cohomology.centralInvolutionFixedField_finrank_eq_two
    F R T hTinvol hTne
  have htotal : Module.finrank F R = 2 * Module.finrank K R := by
    calc
      Module.finrank F R =
          Module.finrank F K * Module.finrank K R :=
        (Module.finrank_mul_finrank F K R).symm
      _ = 2 * Module.finrank K R := by
        rw [cyclotomicThree_finrank_of_cubic F hcubic]
  have hDbase := Cohomology.centralInvolutionFixedField_finrank_base
    F R T hTinvol hTne (Module.finrank K R) htotal
  have hfix : ∀ y : L,
      algebraMap E R ((1 : K) ⊗ₜ[F] y) ∈
        Cohomology.centralInvolutionFixedField F R T := by
    intro y
    rw [Cohomology.mem_centralInvolutionFixedField_iff]
    calc
      T (algebraMap E R ((1 : K) ⊗ₜ[F] y)) =
          algebraMap E R
            (cyclotomicThreeTensorConjugation F L hcubic hP
              ((1 : K) ⊗ₜ[F] y)) := hTbase _
      _ = algebraMap E R ((1 : K) ⊗ₜ[F] y) := by
        rw [cyclotomicThreeTensorConjugation_tmul]
        simp
  let i : L →ₐ[F] Cohomology.centralInvolutionFixedField F R T :=
    cyclotomicThreeRightFactorToFixedField
      F L hcubic hP R T hfix
  let e : Gal(R/K) ≃*
      Gal(Cohomology.centralInvolutionFixedField F R T/F) :=
    Cohomology.centralInvolutionFixedField_restrictionEquiv
      F K R T hcentral hGC.2.2 hDbase
  letI : Algebra L (Cohomology.centralInvolutionFixedField F R T) :=
    i.toRingHom.toAlgebra
  letI : IsScalarTower F L
      (Cohomology.centralInvolutionFixedField F R T) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (i.commutes x).symm)
  have heComm : ∀ s : Gal(R/K),
      AlgEquiv.restrictNormalHom L (e s) =
        (cyclotomicRootTensorBaseChangeEquiv F L hcubic hP).symm
          (Cohomology.galoisRestrictionHom K E R s) :=
    cyclotomicThree_fixedField_restrictionEquiv_commutes
      F L hcubic hP R T hcentral hGC.2.2 hDbase hfix
  refine ⟨T, hTbase, hTbeta, hTinvol, hTcentralK,
    hGC.1, hGC.2.1, hDgal, hDtwo, hDbase,
    i, RingHom.injective _, ?_, e, heComm⟩
  intro y
  exact cyclotomicThreeRightFactorToFixedField_apply
    F L hcubic hP R T hfix y

/-- If the non-cube root span is unramified over the cyclotomic tensor stage,
then its central-involution fixed field is unramified over the original
finite stage. -/
private theorem cyclotomicThree_fixedField_unramified_of_rootSpan_unramified
    (R : Type) [Field R]
    [NumberField E] [NumberField R]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R]
    [FiniteDimensional F R] [FiniteDimensional E R]
    (T : R ≃ₐ[F] R)
    (hGaloisFR : IsGalois F R)
    (hGaloisFD : IsGalois F
      (Cohomology.centralInvolutionFixedField F R T))
    (hDtwo : Module.finrank
      (Cohomology.centralInvolutionFixedField F R T) R = 2)
    (i : L →ₐ[F] Cohomology.centralInvolutionFixedField F R T)
    (hiApply : ∀ y : L,
      ((i y : Cohomology.centralInvolutionFixedField F R T) : R) =
        algebraMap E R ((1 : K) ⊗ₜ[F] y))
    (hERdegree : Module.finrank E R = 3) :
    letI : Algebra L (Cohomology.centralInvolutionFixedField F R T) :=
      i.toRingHom.toAlgebra
    Module.finrank L (Cohomology.centralInvolutionFixedField F R T) = 3 ∧
      (IsEverywhereUnramified E R →
        IsEverywhereUnramified L
          (Cohomology.centralInvolutionFixedField F R T)) := by
  let D := Cohomology.centralInvolutionFixedField F R T
  letI : IsGalois F R := hGaloisFR
  letI : IsGalois F D := hGaloisFD
  letI : Algebra L E :=
    (cyclotomicRootTensorRight F L hcubic hP).toRingHom.toAlgebra
  letI hLEModule : Module L E := Algebra.toModule
  letI hTowerFLE : IsScalarTower F L E :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      change algebraMap F E x =
        cyclotomicRootTensorRight F L hcubic hP (algebraMap F L x)
      exact ((cyclotomicRootTensorRight F L hcubic hP).commutes x).symm)
  letI hFiniteLE : @FiniteDimensional L E _ _ hLEModule := by
    letI hFEModule : Module F E := Algebra.toModule
    letI hFiniteFE : @FiniteDimensional F E _ _ hFEModule := by
      change @FiniteDimensional F (K ⊗[F] L) _ _ _
      exact Module.Finite.tensorProduct F K L
    exact @Module.Finite.of_restrictScalars_finite F L E
      _ _ _ hFEModule hLEModule _ hTowerFLE hFiniteFE
  letI : Module.Free L E :=
    @Module.Free.of_divisionRing L E _ _ hLEModule
  have hEdegree : Module.finrank L E = 2 :=
    cyclotomicRootTensor_finrank_right F L hcubic hP
  letI : Algebra.IsQuadraticExtension L E :=
    Algebra.IsQuadraticExtension.mk hEdegree
  letI : IsGalois L E := inferInstance
  letI : Algebra L D := i.toRingHom.toAlgebra
  letI hLDModule : Module L D := Algebra.toModule
  letI hTowerFLD : IsScalarTower F L D :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (i.commutes x).symm)
  let jLR : L →+* R :=
    (algebraMap E R).comp
      (cyclotomicRootTensorRight F L hcubic hP).toRingHom
  letI : Algebra L R := jLR.toAlgebra
  letI : Module L R := Algebra.toModule
  letI hTowerLER : IsScalarTower L E R :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI hTowerLDR : IsScalarTower L D R :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro y
      change algebraMap E R
          (cyclotomicRootTensorRight F L hcubic hP y) =
        algebraMap D R (i y)
      exact (hiApply y).symm)
  letI : FiniteDimensional F D := inferInstance
  letI hFiniteLD : @FiniteDimensional L D _ _ hLDModule := by
    letI hFDModule : Module F D := Algebra.toModule
    exact @Module.Finite.of_restrictScalars_finite F L D
      _ _ _ hFDModule hLDModule _ hTowerFLD inferInstance
  letI : Module.Free L D :=
    @Module.Free.of_divisionRing L D _ _ hLDModule
  letI : IsGalois L D :=
    IsGalois.tower_top_of_isGalois F L D
  have hLER := Module.finrank_mul_finrank L E R
  have hLDR := Module.finrank_mul_finrank L D R
  have hcancel : Module.finrank L D * 2 = 3 * 2 := by
    calc
      Module.finrank L D * 2 =
          Module.finrank L D * Module.finrank D R := by rw [hDtwo]
      _ = Module.finrank L R := hLDR
      _ = Module.finrank L E * Module.finrank E R := hLER.symm
      _ = 2 * 3 := by rw [hEdegree, hERdegree]
      _ = 3 * 2 := by norm_num
  have hDdegree : Module.finrank L D = 3 :=
    Nat.eq_of_mul_eq_mul_right (by norm_num) hcancel
  letI : NumberField D := NumberField.of_module_finite F D
  refine ⟨hDdegree, ?_⟩
  intro hRE
  exact Cohomology.cubic_unramified_of_quadratic_baseChange
    L E D R hEdegree hDdegree hRE

/-- A clean package for the descended relative cubic extension and the
literal primitive of the pulled-back cocycle. -/
structure RelativeCocycleZeroPullbackData
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) where
  D : Type
  [fieldD : Field D]
  [numberFieldD : NumberField D]
  [algebraFD : Algebra F D]
  [finiteDimensionalFD : FiniteDimensional F D]
  [galoisFD : IsGalois F D]
  inclusion : L →ₐ[F] D
  inclusion_injective : Function.Injective inclusion
  degreeThree :
    letI : Algebra L D := inclusion.toRingHom.toAlgebra
    Module.finrank L D = 3
  unramified :
    letI : Algebra L D := inclusion.toRingHom.toAlgebra
    IsEverywhereUnramified L D
  zeroPullback :
    letI : Algebra L D := inclusion.toRingHom.toAlgebra
    letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (inclusion.commutes x).symm)
    ∃ d : Gal(D/F) → ZMod 3, ∀ s t,
      d t - d (s * t) + d s =
        c (AlgEquiv.restrictNormalHom L s,
          AlgEquiv.restrictNormalHom L t)

attribute [instance]
  RelativeCocycleZeroPullbackData.fieldD
  RelativeCocycleZeroPullbackData.numberFieldD
  RelativeCocycleZeroPullbackData.algebraFD
  RelativeCocycleZeroPullbackData.finiteDimensionalFD
  RelativeCocycleZeroPullbackData.galoisFD

/-- The descended field, embedding, and zero-pullback conclusion attached to
a non-cube radicand. -/
def CyclotomicNonCubeZeroPullbackData
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) (a : Eˣ) : Prop :=
    let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    letI : NumberField R := NumberField.of_module_finite K R
    ∃ T : R ≃ₐ[F] R,
      (∀ x : E, T (algebraMap E R x) =
        algebraMap E R
          (cyclotomicThreeTensorConjugation F L hcubic hP x)) ∧
      (∀ x : R, T (T x) = x) ∧
      IsGalois F R ∧
      (∀ (s : R ≃ₐ[F] R) (x : R), T (s x) = s (T x)) ∧
      let D := Cohomology.centralInvolutionFixedField F R T
      IsGalois F D ∧
      Module.finrank D R = 2 ∧
      Module.finrank F D = Module.finrank K R ∧
      ∃ i : L →ₐ[F] D,
        Function.Injective i ∧
        (∀ y : L, ((i y : D) : R) =
          algebraMap E R ((1 : K) ⊗ₜ[F] y)) ∧
        letI : Algebra L D := i.toRingHom.toAlgebra
        letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
          apply RingHom.ext
          intro x
          exact (i.commutes x).symm)
        Module.finrank L D = 3 ∧
        (Cohomology.CubicKummerLocalConditions E a →
          IsEverywhereUnramified E R) ∧
        (∀ hRE : IsEverywhereUnramified E R,
          IsEverywhereUnramified L D) ∧
        (∃ d : Gal(D/F) → ZMod 3, ∀ s t,
            d t - d (s * t) + d s =
              c (AlgEquiv.restrictNormalHom L s,
                AlgEquiv.restrictNormalHom L t)) ∧
        (Cohomology.CubicKummerLocalConditions E a →
          Nonempty (RelativeCocycleZeroPullbackData F L c))

/-- In the non-cube branch, the simple-root primitive descends through the
central involution.  On the resulting Galois field over `F`, its additive
coboundary is exactly the original cocycle pulled back by restriction to the
embedded copy of `L`. -/
theorem cyclotomicThree_nonCube_fixedField_zeroPullback
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (hb : ∀ g h, g • b h / b (g * h) * b g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K)
        (cyclotomicRootTransportZModTwo F L hcubic hP c (g, h)))
    (ha : cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹)
    (hbAnti : ∀ g,
      cyclotomicThreeTensorUnitConjugation F L hcubic hP (b g) = (b g)⁻¹)
    (hbPower : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (haNoncube : ∀ d : E, d ^ 3 ≠ (a : E)) :
    CyclotomicNonCubeZeroPullbackData F L hcubic hP c a := by
  dsimp only [CyclotomicNonCubeZeroPullbackData]
  let R := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  letI : NumberField R := NumberField.of_module_finite K R
  obtain ⟨T, hTbase, _hTbeta, hTinvol, _hcentralK,
      hGaloisFR, hcentralF, hGaloisFD, hDtwo, hDbase,
      i, hi, hiApply, e, heComm⟩ :=
    cyclotomicThree_nonCube_finiteRootSpan_fixedField
      F L hcubic hP a b ha hbAnti hbPower haNoncube
  letI : Module F R := Algebra.toModule
  letI : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower F K E := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun _ => rfl
  letI : IsScalarTower K E R := inferInstance
  letI : IsScalarTower F K R := by
    apply IsScalarTower.of_algebraMap_eq'
    exact RingHom.ext fun x => by
      change algebraMap F R x = algebraMap K R (algebraMap F K x)
      rw [IsScalarTower.algebraMap_apply F E R,
        IsScalarTower.algebraMap_apply K E R,
        IsScalarTower.algebraMap_apply F K E]
  letI : FiniteDimensional K R := FiniteDimensional.trans K E R
  letI : FiniteDimensional F R := FiniteDimensional.trans F K R
  let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, hbPower g⟩
  letI : IsGalois K R :=
    Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K) a hinv
  letI : IsGalois F R := hGaloisFR
  let D := Cohomology.centralInvolutionFixedField F R T
  letI : IsGalois F D := hGaloisFD
  letI : FiniteDimensional F D := inferInstance
  letI : NumberField D := NumberField.of_module_finite F D
  letI : Algebra L D := i.toRingHom.toAlgebra
  letI : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    exact (i.commutes x).symm)
  let cE := cyclotomicRootTransportZModTwo F L hcubic hP c
  obtain ⟨dR, hdR⟩ :=
    Cohomology.exists_zmod_primitive_in_finiteRootSpan_of_power_generator
      K E (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K)
      (c := cE) (b := b) hb a hbPower
  obtain ⟨dD, hdD⟩ :=
    Cohomology.exists_zmod_primitive_transport_mulEquiv e
      (Cohomology.pullbackZModTwo
      (Cohomology.galoisRestrictionHom K E R) cE) dR hdR
  have hERdegree : Module.finrank E R = 3 :=
    cyclotomicRootSpan_finrank_over_tensor_eq_three
      F L hcubic hP a haNoncube
  have hrootUnramified :
      Cohomology.CubicKummerLocalConditions E a →
        IsEverywhereUnramified E R := by
    intro hlocal
    exact cyclotomicRootSpan_isEverywhereUnramified_of_localConditions
      F L hcubic hP a b hbPower haNoncube hlocal
  have hdegreeDescent :=
    cyclotomicThree_fixedField_unramified_of_rootSpan_unramified
      F L hcubic hP R T hGaloisFR hGaloisFD hDtwo i hiApply hERdegree
  have hDdegree : Module.finrank L D = 3 := hdegreeDescent.1
  have hunramifiedDescent : ∀ hRE : IsEverywhereUnramified E R,
      IsEverywhereUnramified L D := hdegreeDescent.2
  have hzero : ∀ s t : Gal(D/F),
      dD t - dD (s * t) + dD s =
        c (AlgEquiv.restrictNormalHom L s,
          AlgEquiv.restrictNormalHom L t) := by
    intro s t
    calc
      dD t - dD (s * t) + dD s =
          cE (Cohomology.galoisRestrictionHom K E R (e.symm s),
            Cohomology.galoisRestrictionHom K E R (e.symm t)) := hdD s t
      _ = c (AlgEquiv.restrictNormalHom L s,
            AlgEquiv.restrictNormalHom L t) := by
        dsimp only [cE, cyclotomicRootTransportZModTwo]
        have hs :
            (cyclotomicRootTensorBaseChangeEquiv F L hcubic hP).symm
                (Cohomology.galoisRestrictionHom K E R (e.symm s)) =
              AlgEquiv.restrictNormalHom L s := by
          calc
            _ = AlgEquiv.restrictNormalHom L (e (e.symm s)) :=
              (heComm (e.symm s)).symm
            _ = AlgEquiv.restrictNormalHom L s := by
              rw [e.apply_symm_apply]
        have ht :
            (cyclotomicRootTensorBaseChangeEquiv F L hcubic hP).symm
                (Cohomology.galoisRestrictionHom K E R (e.symm t)) =
              AlgEquiv.restrictNormalHom L t := by
          calc
            _ = AlgEquiv.restrictNormalHom L (e (e.symm t)) :=
              (heComm (e.symm t)).symm
            _ = AlgEquiv.restrictNormalHom L t := by
              rw [e.apply_symm_apply]
        exact congrArg c (Prod.ext hs ht)
  refine ⟨T, hTbase, hTinvol, hGaloisFR, hcentralF,
    hGaloisFD, hDtwo, hDbase, i, hi, hiApply,
    hDdegree, hrootUnramified, hunramifiedDescent, ⟨dD, hzero⟩, ?_⟩
  intro hlocal
  exact ⟨{
    D := D
    inclusion := i
    inclusion_injective := hi
    degreeThree := hDdegree
    unramified := hunramifiedDescent (hrootUnramified hlocal)
    zeroPullback := ⟨dD, hzero⟩ }⟩

/-- Extract the clean descended relative extension from the detailed
non-cube fixed-field package once the local Kummer conditions are known. -/
theorem CyclotomicNonCubeZeroPullbackData.relativeData_of_local
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (a : Eˣ)
    (hdata : CyclotomicNonCubeZeroPullbackData F L hcubic hP c a)
    (hlocal : Cohomology.CubicKummerLocalConditions E a) :
    Nonempty (RelativeCocycleZeroPullbackData F L c) := by
  dsimp only [CyclotomicNonCubeZeroPullbackData] at hdata
  rcases hdata with
    ⟨_T, _hTbase, _hTinvol, _hGaloisFR, _hcentralF,
      _hGaloisFD, _hDtwo, _hDbase, _i, _hi, _hiApply,
      _hdegree, _hrootUnramified, _hunramifiedDescent,
      _hzeroPullback, hrelative⟩
  exact hrelative hlocal

end

end Submission.Tower
