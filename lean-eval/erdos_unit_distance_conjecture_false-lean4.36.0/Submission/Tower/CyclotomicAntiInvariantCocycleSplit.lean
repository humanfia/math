import Submission.Tower.CyclotomicAntiInvariantSimpleRoot
import Submission.Tower.Cohomology.NormalizedAntiInvariantKummerObstruction

/-!
# Cube/non-cube split for finite cyclotomic cocycles

After the quadratic anti-invariant Kummer adjustment, a cube radicand makes
the original `ZMod 3` cocycle a coboundary already at the current cyclotomic
stage.  A non-cube radicand instead gives a simple cubic root span with the
central descent involution constructed in the preceding modules.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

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

noncomputable local instance splitTensorField : Field E :=
  (cyclotomicThree_tensor_isField_of_cubic_pGroup
    F L hcubic hP).toField

noncomputable local instance splitTensorFAlgebra : Algebra F E := by
  change Algebra F (K ⊗[F] L)
  infer_instance

noncomputable local instance splitTensorFModule : Module F E :=
  Algebra.toModule

noncomputable local instance splitTensorAlgebra : Algebra K E :=
  Algebra.TensorProduct.leftAlgebra

noncomputable local instance splitTensorModule : Module K E :=
  Algebra.toModule

noncomputable local instance splitTensorFiniteDimensional :
    @FiniteDimensional K E _ _ (splitTensorModule F L hcubic hP) := by
  change @FiniteDimensional K (K ⊗[F] L) _ _
    (splitTensorModule F L hcubic hP)
  exact Module.Finite.base_change F K L

noncomputable local instance splitTensorIsGalois : IsGalois K E :=
  (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1

noncomputable local instance splitTensorFiniteDimensionalOverF :
    @FiniteDimensional F E _ _ (splitTensorFModule F L hcubic hP) := by
  change @FiniteDimensional F (K ⊗[F] L) _ _
    (splitTensorFModule F L hcubic hP)
  exact Module.Finite.tensorProduct F K L

noncomputable local instance splitTensorNumberField : NumberField E :=
  @NumberField.of_module_finite F E _ _ _
    (splitTensorFAlgebra F L hcubic hP)
    (splitTensorFiniteDimensionalOverF F L hcubic hP)

private noncomputable def splitTensorBaseChangeEquiv :
    Gal(L/F) ≃* Gal(E/K) := by
  change Gal(L/F) ≃*
    Gal(((CyclotomicField 3 F) ⊗[F] L)/(CyclotomicField 3 F))
  exact cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP

noncomputable local instance splitTensorUnitAction :
    MulDistribMulAction Gal(E/K) Eˣ :=
  LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E

/-- After the anti-invariant adjustment, either the cocycle already has a
`ZMod 3` primitive, or its non-cube Kummer generator admits the central
quadratic descent involution. -/
theorem cyclotomicThree_coboundary_or_nonCubeRootInvolution
    (c : Gal(E/K) × Gal(E/K) → ZMod 3)
    (b : Gal(E/K) → Eˣ)
    (hb : ∀ g h, g • b h / b (g * h) * b g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) (c (g, h))) :
    (∃ d : Gal(E/K) → ZMod 3, ∀ g h,
      d h - d (g * h) + d g = c (g, h)) ∨
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹ ∧
      (∀ g, cyclotomicThreeTensorUnitConjugation F L hcubic hP (b0 g) =
        (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g =
        Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (c (g, h))) ∧
      (∀ g, g • a / a = b0 g ^ 3) ∧
      (∀ d : E, d ^ 3 ≠ (a : E)) ∧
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
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  let hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh => Cohomology.zmodToFieldUnits K E 3 zeta hzeta (c gh)
  obtain ⟨a, b0, ha, hbAnti, hb0, haPower⟩ :=
    Cohomology.exists_antiInvariant_powerGenerator K E
      (cyclotomicThreeTensorUnitConjugation F L hcubic hP)
      (cyclotomicThreeTensorUnitConjugation_involutive F L hcubic hP)
      (cyclotomicThreeTensorUnitConjugation_commutes_galois
        F L hcubic hP)
      (c := cUnit) (b := b) hb
      (fun g h => cyclotomicThreeTensorUnitConjugation_zmodToFieldUnits
        F L hcubic hP (c (g, h)))
      (fun g h => Cohomology.zmodToFieldUnits_pow
        K E 3 zeta hzeta (c (g, h)))
  by_cases hroot : ∃ r : Eˣ, r ^ 3 = a
  · left
    obtain ⟨r, hr⟩ := hroot
    obtain ⟨d, hdPow, hdPrim⟩ :=
      Cohomology.torsion_primitive_of_power_coboundary
        (G := Gal(E/K)) (M := Eˣ) 3 hb0 a r hr haPower
    exact Cohomology.exists_zmodCoboundary_of_torsion_fieldUnit_primitive
      K E 3 (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K) c d hdPow hdPrim
  · right
    have haNoncube : ∀ d : E, d ^ 3 ≠ (a : E) := by
      intro d hd
      apply hroot
      have hd0 : d ≠ 0 := by
        intro hd0
        subst d
        exact a.ne_zero (by simpa using hd.symm)
      refine ⟨Units.mk0 d hd0, ?_⟩
      ext
      exact hd
    refine ⟨a, b0, ha, hbAnti, hb0, haPower, haNoncube, ?_⟩
    exact cyclotomicThree_nonCube_finiteRootSpan_involution
      F L hcubic hP a b0 ha hbAnti haPower haNoncube

/-- Actual finite-stage form of the cube/non-cube dichotomy for a cocycle on
an everywhere-unramified three-extension. -/
theorem cyclotomicThree_cocycle_coboundary_or_nonCubeRootInvolution
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
    (∃ d : Gal(E/K) → ZMod 3, ∀ g h,
      d h - d (g * h) + d g = cE (g, h)) ∨
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹ ∧
      (∀ g, cyclotomicThreeTensorUnitConjugation F L hcubic hP (b0 g) =
        (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g =
        Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE (g, h))) ∧
      (∀ g, g • a / a = b0 g ^ 3) ∧
      (∀ d : E, d ^ 3 ≠ (a : E)) ∧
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
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let b := cyclotomicThree_zmodFieldPrimitive
    F L hcubic hP hunram c hc
  apply cyclotomicThree_coboundary_or_nonCubeRootInvolution
    F L hcubic hP cE b
  exact cyclotomicThree_zmodFieldPrimitive_spec
    F L hcubic hP hunram c hc

/-- Exact finite-stage descent form of the dichotomy.  In the cube branch
the original cocycle is already a coboundary on `Gal(L/F)`.  In the non-cube
branch the central fixed field contains `L`, is Galois over `F`, and kills the
original cocycle after pullback by its actual restriction map. -/
theorem cyclotomicThree_cocycle_coboundary_or_nonCubeZeroPullback
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    (∃ d : Gal(L/F) → ZMod 3, ∀ g h,
      d h - d (g * h) + d g = c (g, h)) ∨
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹ ∧
      (∀ g, cyclotomicThreeTensorUnitConjugation F L hcubic hP (b0 g) =
        (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g =
        Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K)
          (cyclotomicThree_transportZModTwo F L hcubic hP c (g, h))) ∧
      (∀ g, g • a / a = b0 g ^ 3) ∧
      (∀ d : E, d ^ 3 ≠ (a : E)) ∧
      CyclotomicNonCubeZeroPullbackData F L hcubic hP c a := by
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  rcases cyclotomicThree_cocycle_coboundary_or_nonCubeRootInvolution
      F L hcubic hP hunram c hc with hcube | hnoncube
  · left
    obtain ⟨d, hd⟩ := hcube
    let e := splitTensorBaseChangeEquiv F L hcubic hP
    refine ⟨fun s ↦ d (e s), ?_⟩
    intro s t
    calc
      d (e t) - d (e (s * t)) + d (e s) =
          cE (e s, e t) := by
        simpa using hd (e s) (e t)
      _ = c (s, t) := by
        dsimp only [cE, cyclotomicThree_transportZModTwo]
        change c (e.symm (e s), e.symm (e t)) = c (s, t)
        rw [e.symm_apply_apply, e.symm_apply_apply]
  · right
    obtain ⟨a, b0, ha, hbAnti, hb0, haPower, haNoncube, _hT⟩ :=
      hnoncube
    refine ⟨a, b0, ha, hbAnti, hb0, haPower, haNoncube, ?_⟩
    apply cyclotomicThree_nonCube_fixedField_zeroPullback
      F L hcubic hP c a b0
    · intro g h
      exact hb0 g h
    · exact ha
    · exact hbAnti
    · exact haPower
    · exact haNoncube

/-- A normalized anti-invariant power generator either gives a primitive at
the current stage or gives the literal zero-pullback datum over its descended
cubic extension.  This interface is stated on the public tensor-product type
so later normalization modules do not have to match this file's private
proof-indexed abbreviation. -/
private theorem cyclotomicThree_powerData_coboundary_or_nonCubeZeroPullback_internal
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (r : Eˣ) (b : Gal(E/K) → Eˣ)
    (hb : ∀ g h, g • b h / b (g * h) * b g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K)
        (cyclotomicThree_transportZModTwo F L hcubic hP c (g, h)))
    (hrAnti : cyclotomicThreeTensorUnitConjugation F L hcubic hP r = r⁻¹)
    (hbAnti : ∀ g,
      cyclotomicThreeTensorUnitConjugation F L hcubic hP (b g) = (b g)⁻¹)
    (hrPower : ∀ g, Units.map g.toMonoidHom r / r = b g ^ 3) :
    (∃ d : Gal(L/F) → ZMod 3, ∀ g h,
      d h - d (g * h) + d g = c (g, h)) ∨
      CyclotomicNonCubeZeroPullbackData F L hcubic hP c r := by
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  by_cases hroot : ∃ q : Eˣ, q ^ 3 = r
  · left
    obtain ⟨q, hq⟩ := hroot
    obtain ⟨dE, hdPow, hdPrim⟩ :=
      Cohomology.torsion_primitive_of_power_coboundary
        (G := Gal(E/K)) (M := Eˣ) 3
        (c := fun gh => Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE gh))
        (b := b) hb r q hq hrPower
    obtain ⟨d, hd⟩ :=
      Cohomology.exists_zmodCoboundary_of_torsion_fieldUnit_primitive
        K E 3 (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) cE dE hdPow hdPrim
    let e := splitTensorBaseChangeEquiv F L hcubic hP
    refine ⟨fun s => d (e s), ?_⟩
    intro s t
    calc
      d (e t) - d (e (s * t)) + d (e s) = cE (e s, e t) := by
        rw [map_mul]
        exact hd (e s) (e t)
      _ = c (s, t) := by
        dsimp only [cE, cyclotomicThree_transportZModTwo]
        change c (e.symm (e s), e.symm (e t)) = c (s, t)
        rw [e.symm_apply_apply, e.symm_apply_apply]
  · right
    have hnoncube : ∀ d : E, d ^ 3 ≠ (r : E) := by
      intro d hd
      apply hroot
      have hd0 : d ≠ 0 := by
        intro hd0
        subst d
        exact r.ne_zero (by simpa using hd.symm)
      refine ⟨Units.mk0 d hd0, ?_⟩
      ext
      exact hd
    apply cyclotomicThree_nonCube_fixedField_zeroPullback
      F L hcubic hP c r b
    · exact hb
    · exact hrAnti
    · exact hbAnti
    · exact hrPower
    · exact hnoncube

/-- Equal normalized ideal/local colors make the difference of two supplied
finite-stage Kummer generators either a coboundary at the current stage or a
literal zero-pullback on the descended cubic extension. -/
private theorem cyclotomicThree_equal_normalizedColors_zeroPullback_internal
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K)))
    (hS : ∀ v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span
        {((3 : ℕ) : NumberField.RingOfIntegers K)} → v ∈ S)
    (c₁ c₂ : Gal(L/F) × Gal(L/F) → ZMod 3)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (hb₁ : ∀ g h, g • b₁ h / b₁ (g * h) * b₁ g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K)
        (cyclotomicThree_transportZModTwo F L hcubic hP c₁ (g, h)))
    (hb₂ : ∀ g h, g • b₂ h / b₂ (g * h) * b₂ g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K)
        (cyclotomicThree_transportZModTwo F L hcubic hP c₂ (g, h)))
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (heq :
      let hEunram := cyclotomicThree_tensor_isEverywhereUnramified
        F L hcubic hP hunram
      let tau : E ≃+* E :=
        (cyclotomicThreeTensorConjugation F L hcubic hP).toRingEquiv
      let hcomm : ∀ (g : Gal(E/K)) (x : Eˣ),
          Units.mapEquiv tau.toMulEquiv (g • x) =
            g • Units.mapEquiv tau.toMulEquiv x := by
        intro g x
        apply Units.ext
        exact cyclotomicThreeTensorConjugation_commutes_galois
          F L hcubic hP g (x : E)
      Cohomology.normalizedKummerObstructionColor K E hEunram S tau hcomm
          a₁ b₁ ha₁ =
        Cohomology.normalizedKummerObstructionColor K E hEunram S tau hcomm
          a₂ b₂ ha₂) :
    let c : Gal(L/F) × Gal(L/F) → ZMod 3 :=
      fun gh => c₁ gh - c₂ gh
    (∃ d : Gal(L/F) → ZMod 3, ∀ g h,
        d h - d (g * h) + d g = c (g, h)) ∨
      ∃ r : Eˣ,
        Cohomology.CubicKummerLocalConditions E r ∧
          CyclotomicNonCubeZeroPullbackData F L hcubic hP c r := by
  dsimp only
  let tau : E ≃+* E :=
    (cyclotomicThreeTensorConjugation F L hcubic hP).toRingEquiv
  let tauU : Eˣ ≃* Eˣ := Units.mapEquiv tau.toMulEquiv
  let hEunram : IsEverywhereUnramified K E :=
    cyclotomicThree_tensor_isEverywhereUnramified F L hcubic hP hunram
  let c : Gal(L/F) × Gal(L/F) → ZMod 3 := fun gh => c₁ gh - c₂ gh
  let cE₁ := cyclotomicThree_transportZModTwo F L hcubic hP c₁
  let cE₂ := cyclotomicThree_transportZModTwo F L hcubic hP c₂
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let B₁ := Cohomology.twiceAntiInvariantCochain K E tau b₁
  let B₂ := Cohomology.twiceAntiInvariantCochain K E tau b₂
  let B : Gal(E/K) → Eˣ := fun g => B₁ g / B₂ g
  let A₁ := Cohomology.twiceAntiInvariantNormalizedRadicand K E tau a₁
  let A₂ := Cohomology.twiceAntiInvariantNormalizedRadicand K E tau a₂
  let r : Eˣ := A₁ / A₂
  have htau : ∀ x : Eˣ, tauU (tauU x) = x := by
    intro x
    apply Units.ext
    exact cyclotomicThreeTensorConjugation_involutive
      F L hcubic hP (x : E)
  have hcomm : ∀ (g : Gal(E/K)) (x : Eˣ),
      tauU (g • x) = g • tauU x := by
    intro g x
    apply Units.ext
    exact cyclotomicThreeTensorConjugation_commutes_galois
      F L hcubic hP g (x : E)
  have hlocal : Cohomology.CubicKummerLocalConditions E r := by
    exact Cohomology.normalizedKummerObstructionColor_eq_implies_localConditions
      K E hEunram S hS tau hcomm a₁ a₂ b₁ b₂ ha₁ ha₂ heq
  have hrAnti : tauU r = r⁻¹ := by
    dsimp only [r, A₁, A₂]
    rw [map_div,
      Cohomology.twiceAntiInvariantNormalizedRadicand_map K E tau htau,
      Cohomology.twiceAntiInvariantNormalizedRadicand_map K E tau htau]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  have hBAnti : ∀ g, tauU (B g) = (B g)⁻¹ := by
    intro g
    dsimp only [B, B₁, B₂]
    rw [map_div,
      Cohomology.twiceAntiInvariantCochain_map K E tau htau,
      Cohomology.twiceAntiInvariantCochain_map K E tau htau]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  have hrPower : ∀ g, Units.map g.toMonoidHom r / r = B g ^ 3 := by
    intro g
    exact Cohomology.twiceAntiInvariantNormalized_div_power
      K E tau hcomm a₁ a₂ b₁ b₂ ha₁ ha₂ g
  have hB₁ : ∀ g h, g • B₁ h / B₁ (g * h) * B₁ g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) (cE₁ (g, h)) := by
    intro g h
    dsimp only [B₁]
    exact Cohomology.twiceAntiInvariantCochain_mulCoboundary
      K E tau hcomm b₁
        (fun gh => Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE₁ gh))
        hb₁
        (by
          intro x y
          change cyclotomicThreeTensorUnitConjugation F L hcubic hP
              (Cohomology.zmodToFieldUnits K E 3
                (IsCyclotomicExtension.zeta 3 F K)
                (IsCyclotomicExtension.zeta_spec 3 F K) (cE₁ (x, y))) = _
          exact cyclotomicThreeTensorUnitConjugation_zmodToFieldUnits
            F L hcubic hP (cE₁ (x, y)))
        (fun x y => Cohomology.zmodToFieldUnits_pow K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE₁ (x, y))) g h
  have hB₂ : ∀ g h, g • B₂ h / B₂ (g * h) * B₂ g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) (cE₂ (g, h)) := by
    intro g h
    dsimp only [B₂]
    exact Cohomology.twiceAntiInvariantCochain_mulCoboundary
      K E tau hcomm b₂
        (fun gh => Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE₂ gh))
        hb₂
        (by
          intro x y
          change cyclotomicThreeTensorUnitConjugation F L hcubic hP
              (Cohomology.zmodToFieldUnits K E 3
                (IsCyclotomicExtension.zeta 3 F K)
                (IsCyclotomicExtension.zeta_spec 3 F K) (cE₂ (x, y))) = _
          exact cyclotomicThreeTensorUnitConjugation_zmodToFieldUnits
            F L hcubic hP (cE₂ (x, y)))
        (fun x y => Cohomology.zmodToFieldUnits_pow K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE₂ (x, y))) g h
  have hB : ∀ g h, g • B h / B (g * h) * B g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) (cE (g, h)) := by
    intro g h
    dsimp only [B]
    rw [smul_div']
    calc
      (g • B₁ h / g • B₂ h) / (B₁ (g * h) / B₂ (g * h)) *
          (B₁ g / B₂ g) =
        (g • B₁ h / B₁ (g * h) * B₁ g) /
          (g • B₂ h / B₂ (g * h) * B₂ g) := by
            generalize g • B₁ h = x₁
            generalize g • B₂ h = x₂
            generalize B₁ (g * h) = x₃
            generalize B₂ (g * h) = x₄
            generalize B₁ g = x₅
            generalize B₂ g = x₆
            simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = Cohomology.zmodToFieldUnits K E 3
            (IsCyclotomicExtension.zeta 3 F K)
            (IsCyclotomicExtension.zeta_spec 3 F K) (cE₁ (g, h)) /
          Cohomology.zmodToFieldUnits K E 3
            (IsCyclotomicExtension.zeta 3 F K)
            (IsCyclotomicExtension.zeta_spec 3 F K) (cE₂ (g, h)) := by
              rw [hB₁, hB₂]
      _ = Cohomology.zmodToFieldUnits K E 3
            (IsCyclotomicExtension.zeta 3 F K)
            (IsCyclotomicExtension.zeta_spec 3 F K)
            (cE₁ (g, h) - cE₂ (g, h)) := by
              rw [AddChar.map_sub_eq_div]
      _ = Cohomology.zmodToFieldUnits K E 3
            (IsCyclotomicExtension.zeta 3 F K)
            (IsCyclotomicExtension.zeta_spec 3 F K) (cE (g, h)) := by
              rfl
  rcases cyclotomicThree_powerData_coboundary_or_nonCubeZeroPullback_internal
      F L hcubic hP c r B hB hrAnti hBAnti hrPower with hcube | hnoncube
  · exact Or.inl hcube
  · exact Or.inr ⟨r, hlocal, hnoncube⟩

/-- The Kummer generator and power cochain chosen for one finite-stage
additive two-cocycle. -/
private structure CyclotomicThreeObstructionDatum
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) where
  a : Eˣ
  b : Gal(E/K) → Eˣ
  mulCoboundary : ∀ g h, g • b h / b (g * h) * b g =
    Cohomology.zmodToFieldUnits K E 3
      (IsCyclotomicExtension.zeta 3 F K)
      (IsCyclotomicExtension.zeta_spec 3 F K)
      (cyclotomicThree_transportZModTwo F L hcubic hP c (g, h))
  powerCoboundary : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3

private theorem cyclotomicThreeObstructionDatum_nonempty
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    Nonempty (CyclotomicThreeObstructionDatum
      F L hcubic hP hunram c hc) := by
  rcases cyclotomicThree_cocycle_exists_antiInvariant_powerGenerator
      F L hcubic hP hunram c hc with
    ⟨a, b, _haAnti, _hbAnti, hb, ha⟩
  exact ⟨⟨a, b, hb, ha⟩⟩

private noncomputable def chosenCyclotomicThreeObstructionDatum
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    CyclotomicThreeObstructionDatum F L hcubic hP hunram c hc :=
  Classical.choice
    (cyclotomicThreeObstructionDatum_nonempty
      F L hcubic hP hunram c hc)

/-- The finite target of the normalized obstruction color at one cyclotomic
finite stage.  Its implementation is hidden behind a clean `Type`-valued
interface so proof-indexed tensor abbreviations do not escape. -/
noncomputable def CyclotomicThreeObstructionColorSpace
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))) : Type :=
  let hEunram : IsEverywhereUnramified K E :=
    cyclotomicThree_tensor_isEverywhereUnramified F L hcubic hP hunram
  Cohomology.NormalizedKummerObstructionColorSpace K E hEunram S

noncomputable instance cyclotomicThreeObstructionColorSpace_finite
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))) :
    Finite (CyclotomicThreeObstructionColorSpace
      F L hcubic hP hunram S) := by
  unfold CyclotomicThreeObstructionColorSpace
  exact Cohomology.finite_normalizedKummerObstructionColorSpace
    K E (cyclotomicThree_tensor_isEverywhereUnramified
      F L hcubic hP hunram) S

/-- Exact cardinality of the clean cyclotomic obstruction color space. -/
theorem cyclotomicThreeObstructionColorSpace_natCard
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))) :
    Nat.card (CyclotomicThreeObstructionColorSpace
        F L hcubic hP hunram S) =
      NumberField.classNumber K *
        ∏ v : ↥S, Cohomology.chosenFinitePlaceInvariantCubeClassIndex
          K E
          (cyclotomicThree_tensor_isEverywhereUnramified
            F L hcubic hP hunram) v.1 := by
  exact Cohomology.normalizedKummerObstructionColorSpace_natCard
    K E (cyclotomicThree_tensor_isEverywhereUnramified
      F L hcubic hP hunram) S

/-- The chosen normalized ideal/local color of one finite-stage cocycle. -/
noncomputable def cyclotomicThreeObstructionColor
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K)))
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    CyclotomicThreeObstructionColorSpace F L hcubic hP hunram S := by
  let D := chosenCyclotomicThreeObstructionDatum
    F L hcubic hP hunram c hc
  let hEunram : IsEverywhereUnramified K E :=
    cyclotomicThree_tensor_isEverywhereUnramified F L hcubic hP hunram
  let tau : E ≃+* E :=
    (cyclotomicThreeTensorConjugation F L hcubic hP).toRingEquiv
  let hcomm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x := by
    intro g x
    apply Units.ext
    exact cyclotomicThreeTensorConjugation_commutes_galois
      F L hcubic hP g (x : E)
  exact Cohomology.normalizedKummerObstructionColor
    K E hEunram S tau hcomm D.a D.b D.powerCoboundary

/-- Internal meaning of a killed finite-stage cocycle: it is already a
coboundary, or its normalized non-cube Kummer extension satisfies the exact
local conditions and descends to a literal zero-pullback. -/
private def CyclotomicThreeCocycleKilled
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) : Prop :=
  (∃ d : Gal(L/F) → ZMod 3, ∀ g h,
      d h - d (g * h) + d g = c (g, h)) ∨
    ∃ r : Eˣ,
      Cohomology.CubicKummerLocalConditions E r ∧
        CyclotomicNonCubeZeroPullbackData F L hcubic hP c r

/-- Equal chosen obstruction colors kill the literal difference cocycle. -/
private theorem cyclotomicThreeObstructionColor_eq_implies_killed
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K)))
    (hS : ∀ v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span
        {((3 : ℕ) : NumberField.RingOfIntegers K)} → v ∈ S)
    (c₁ c₂ : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc₁ : ∀ g h j,
      c₁ (g * h, j) + c₁ (g, h) = c₁ (h, j) + c₁ (g, h * j))
    (hc₂ : ∀ g h j,
      c₂ (g * h, j) + c₂ (g, h) = c₂ (h, j) + c₂ (g, h * j))
    (heq : cyclotomicThreeObstructionColor
        F L hcubic hP hunram S c₁ hc₁ =
      cyclotomicThreeObstructionColor
        F L hcubic hP hunram S c₂ hc₂) :
    CyclotomicThreeCocycleKilled F L hcubic hP
      (fun gh => c₁ gh - c₂ gh) := by
  let D₁ := chosenCyclotomicThreeObstructionDatum
    F L hcubic hP hunram c₁ hc₁
  let D₂ := chosenCyclotomicThreeObstructionDatum
    F L hcubic hP hunram c₂ hc₂
  exact cyclotomicThree_equal_normalizedColors_zeroPullback_internal
    F L hcubic hP hunram S hS c₁ c₂ D₁.a D₂.a D₁.b D₂.b
      D₁.mulCoboundary D₂.mulCoboundary
      D₁.powerCoboundary D₂.powerCoboundary heq

/-- A finite everywhere-unramified Galois three-extension containing the
current stage and carrying a literal primitive for the pulled-back cocycle. -/
structure UnramifiedCocycleZeroPullbackData
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) where
  D : Type
  [fieldD : Field D]
  [numberFieldD : NumberField D]
  [algebraFD : Algebra F D]
  [finiteDimensionalFD : FiniteDimensional F D]
  [galoisFD : IsGalois F D]
  inclusion : L →ₐ[F] D
  inclusion_injective : Function.Injective inclusion
  pgroup : IsPGroup 3 Gal(D/F)
  unramified : IsEverywhereUnramified F D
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
  UnramifiedCocycleZeroPullbackData.fieldD
  UnramifiedCocycleZeroPullbackData.numberFieldD
  UnramifiedCocycleZeroPullbackData.algebraFD
  UnramifiedCocycleZeroPullbackData.finiteDimensionalFD
  UnramifiedCocycleZeroPullbackData.galoisFD

/-- Equal obstruction colors give a clean zero-pullback alternative whose
nontrivial branch is already an everywhere-unramified Galois 3-extension of
the original base field. -/
theorem cyclotomicThreeObstructionColor_eq_implies_zeroPullback
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K)))
    (hS : ∀ v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span
        {((3 : ℕ) : NumberField.RingOfIntegers K)} → v ∈ S)
    (c₁ c₂ : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc₁ : ∀ g h j,
      c₁ (g * h, j) + c₁ (g, h) = c₁ (h, j) + c₁ (g, h * j))
    (hc₂ : ∀ g h j,
      c₂ (g * h, j) + c₂ (g, h) = c₂ (h, j) + c₂ (g, h * j))
    (heq : cyclotomicThreeObstructionColor
        F L hcubic hP hunram S c₁ hc₁ =
      cyclotomicThreeObstructionColor
        F L hcubic hP hunram S c₂ hc₂) :
    let c : Gal(L/F) × Gal(L/F) → ZMod 3 :=
      fun gh => c₁ gh - c₂ gh
    (∃ d : Gal(L/F) → ZMod 3, ∀ g h,
        d h - d (g * h) + d g = c (g, h)) ∨
      Nonempty (UnramifiedCocycleZeroPullbackData F L c) := by
  dsimp only
  let c : Gal(L/F) × Gal(L/F) → ZMod 3 := fun gh => c₁ gh - c₂ gh
  have hkilled := cyclotomicThreeObstructionColor_eq_implies_killed
    F L hcubic hP hunram S hS c₁ c₂ hc₁ hc₂ heq
  rcases hkilled with hcube | ⟨r, hlocal, hdata⟩
  · exact Or.inl hcube
  · right
    obtain ⟨RD⟩ := hdata.relativeData_of_local
      F L hcubic hP (fun gh => c₁ gh - c₂ gh) r hlocal
    letI : Algebra L RD.D := RD.inclusion.toRingHom.toAlgebra
    letI : IsScalarTower F L RD.D := IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (RD.inclusion.commutes x).symm)
    have hFD : IsEverywhereUnramified F RD.D :=
      hunram.trans RD.unramified
    have hDP : IsPGroup 3 Gal(RD.D/F) := by
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
      apply IsPGroup.iff_card.mpr
      refine ⟨m + 1, ?_⟩
      rw [IsGalois.card_aut_eq_finrank F RD.D,
        ← Module.finrank_mul_finrank F L RD.D, RD.degreeThree,
        ← IsGalois.card_aut_eq_finrank F L, hm, pow_succ]
    exact ⟨{
      D := RD.D
      inclusion := RD.inclusion
      inclusion_injective := RD.inclusion_injective
      pgroup := hDP
      unramified := hFD
      zeroPullback := RD.zeroPullback }⟩

end

end Submission.Tower
