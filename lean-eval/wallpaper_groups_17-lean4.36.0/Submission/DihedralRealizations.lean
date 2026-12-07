import Submission.CanonicalRealizations

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped ComplexConjugate MatrixGroups

private theorem conj_toCircle
    (n : ℕ) [NeZero n] (i : ZMod n) :
    conj
        (((ZMod.toCircle (N := n) i : Circle) : ℂ)) =
      ((ZMod.toCircle (N := n) (-i) : Circle) : ℂ) := by
  calc
    conj (((ZMod.toCircle (N := n) i : Circle) : ℂ)) =
        ((((ZMod.toCircle (N := n) i)⁻¹ : Circle) : ℂ)) :=
      (Circle.coe_inv_eq_conj _).symm
    _ = ((ZMod.toCircle (N := n) (-i) : Circle) : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ))
        (AddChar.map_neg_eq_inv (ZMod.toCircle (N := n)) i).symm

private theorem coe_toCircle_mul_neg
    (n : ℕ) [NeZero n] (i : ZMod n) :
    (ZMod.toCircle (N := n) i : ℂ) *
        (ZMod.toCircle (N := n) (-i) : ℂ) =
      1 := by
  calc
    (ZMod.toCircle (N := n) i : ℂ) *
          (ZMod.toCircle (N := n) (-i) : ℂ) =
        (ZMod.toCircle (N := n) i : ℂ) *
          (((ZMod.toCircle (N := n) i)⁻¹ : Circle) : ℂ) :=
      congrArg
        (fun z : Circle =>
          (ZMod.toCircle (N := n) i : ℂ) * (z : ℂ))
        (AddChar.map_neg_eq_inv (ZMod.toCircle (N := n)) i)
    _ =
        (((ZMod.toCircle (N := n) i) *
          (ZMod.toCircle (N := n) i)⁻¹ : Circle) : ℂ) := by
      rw [Circle.coe_mul]
    _ = 1 := by rw [mul_inv_cancel]; rfl

private theorem coe_toCircle_neg_mul
    (n : ℕ) [NeZero n] (i : ZMod n) :
    (ZMod.toCircle (N := n) (-i) : ℂ) *
        (ZMod.toCircle (N := n) i : ℂ) =
      1 := by
  rw [mul_comm]
  exact coe_toCircle_mul_neg n i

/--
The standard faithful action of a finite dihedral group on the complex
plane.  A rotation `r i` acts by the corresponding root of unity, and
`sr i` acts by complex conjugation after that rotation.
-/
def complexDihedralHom
    (n : ℕ) [NeZero n] :
    DihedralGroup n →* (ℂ ≃ₗᵢ[ℝ] ℂ) where
  toFun
    | .r i => rotation (ZMod.toCircle i)
    | .sr i =>
        Complex.conjLIE * rotation (ZMod.toCircle i)
  map_one' := by
    rw [DihedralGroup.one_def]
    apply LinearIsometryEquiv.ext
    intro z
    simp
  map_mul' x y := by
    cases x with
    | r i =>
        cases y with
        | r j =>
            apply LinearIsometryEquiv.ext
            intro z
            simp [rotation_apply, AddChar.map_add_eq_mul]
        | sr j =>
            have hsub :
                ZMod.toCircle (N := n) (j - i) =
                  ZMod.toCircle (N := n) j *
                    ZMod.toCircle (N := n) (-i) := by
              rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
            rw [DihedralGroup.r_mul_sr]
            apply LinearIsometryEquiv.ext
            intro z
            change
              (Complex.conjLIE *
                    rotation (ZMod.toCircle (N := n) (j - i))) z =
                (rotation (ZMod.toCircle (N := n) i) *
                    (Complex.conjLIE *
                      rotation (ZMod.toCircle (N := n) j))) z
            rw [hsub]
            simp [rotation_apply, conj_toCircle,
              mul_comm, mul_left_comm]
    | sr i =>
        cases y with
        | r j =>
            apply LinearIsometryEquiv.ext
            intro z
            simp [rotation_apply, AddChar.map_add_eq_mul, mul_assoc]
        | sr j =>
            have hsub :
                ZMod.toCircle (N := n) (j - i) =
                  ZMod.toCircle (N := n) j *
                    ZMod.toCircle (N := n) (-i) := by
              rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
            rw [DihedralGroup.sr_mul_sr]
            apply LinearIsometryEquiv.ext
            intro z
            change
              rotation (ZMod.toCircle (N := n) (j - i)) z =
                ((Complex.conjLIE *
                      rotation (ZMod.toCircle (N := n) i)) *
                    (Complex.conjLIE *
                      rotation (ZMod.toCircle (N := n) j))) z
            rw [hsub]
            simp [rotation_apply, conj_toCircle,
              mul_assoc, mul_comm, mul_left_comm]

private theorem rotation_ne_reflectedRotation
    (a b : Circle) :
    rotation a ≠
      Complex.conjLIE * rotation b := by
  intro h
  have hcontra :
      rotation (a * b⁻¹) = Complex.conjLIE := by
    calc
      rotation (a * b⁻¹) =
          rotation a * (rotation b)⁻¹ := by
        rw [map_mul, map_inv]
      _ =
          (Complex.conjLIE * rotation b) *
            (rotation b)⁻¹ := by rw [h]
      _ = Complex.conjLIE := by group
  exact rotation_ne_conjLIE (a * b⁻¹) hcontra

/-- The standard complex dihedral action is faithful. -/
theorem complexDihedralHom_injective
    (n : ℕ) [NeZero n] :
    Function.Injective (complexDihedralHom n) := by
  intro x y hxy
  cases x with
  | r i =>
      cases y with
      | r j =>
          have hcircle :
              ZMod.toCircle (N := n) i =
                ZMod.toCircle (N := n) j :=
            rotation_injective hxy
          exact congrArg DihedralGroup.r
            (ZMod.injective_toCircle hcircle)
      | sr j =>
          exact
            (rotation_ne_reflectedRotation
              (ZMod.toCircle i) (ZMod.toCircle j) hxy).elim
  | sr i =>
      cases y with
      | r j =>
          exact
            (rotation_ne_reflectedRotation
              (ZMod.toCircle j) (ZMod.toCircle i) hxy.symm).elim
      | sr j =>
          have hrotation :
              rotation (ZMod.toCircle (N := n) i) =
                rotation (ZMod.toCircle (N := n) j) :=
            mul_left_cancel hxy
          have hcircle :
              ZMod.toCircle (N := n) i =
                ZMod.toCircle (N := n) j :=
            rotation_injective hrotation
          exact congrArg DihedralGroup.sr
            (ZMod.injective_toCircle hcircle)

/-- Conjugating complex isometries into `E²` is injective. -/
theorem transportComplexIsometry_injective :
    Function.Injective transportComplexIsometry := by
  intro f g hfg
  apply LinearIsometryEquiv.ext
  intro z
  have hz :=
    LinearIsometryEquiv.congr_fun hfg (complexPlaneIsometry z)
  apply complexPlaneIsometry.injective
  simpa [transportComplexIsometry] using hz

/-- The faithful Euclidean action of a finite dihedral group. -/
def dihedralEuclideanHom
    (n : ℕ) [NeZero n] :
    DihedralGroup n →* (E 2 ≃ₗᵢ[ℝ] E 2) :=
  transportComplexIsometryHom.comp (complexDihedralHom n)

/-- The Euclidean dihedral action is faithful. -/
theorem dihedralEuclideanHom_injective
    (n : ℕ) [NeZero n] :
    Function.Injective (dihedralEuclideanHom n) :=
  transportComplexIsometry_injective.comp
    (complexDihedralHom_injective n)

/--
A dihedral homomorphism is determined by its canonical rotation and
reflection generators.
-/
theorem monoidHom_dihedral_ext
    {n : ℕ} {Q : Type*} [Group Q]
    (f g : DihedralGroup n →* Q)
    (hr : f (.r 1) = g (.r 1))
    (hs : f (.sr 0) = g (.sr 0)) :
    f = g := by
  ext x
  cases x with
  | r i =>
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      have hx : (DihedralGroup.r i : DihedralGroup n) =
          (DihedralGroup.r 1) ^ k := by
        rw [DihedralGroup.r_one_zpow, hk]
      rw [hx, map_zpow, map_zpow, hr]
  | sr i =>
      have hx :
          (DihedralGroup.sr i : DihedralGroup n) =
            DihedralGroup.sr 0 * DihedralGroup.r i := by
        simp
      rw [hx, map_mul, map_mul, hs]
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      have hi : (DihedralGroup.r i : DihedralGroup n) =
          (DihedralGroup.r 1) ^ k := by
        rw [DihedralGroup.r_one_zpow, hk]
      rw [hi, map_zpow, map_zpow, hr]

/-- Bundle a cyclic action and a compatible reflection into a dihedral action. -/
def dihedralHomOfCyclic
    {n : ℕ} {Q : Type*} [Group Q]
    (ρ : Multiplicative (ZMod n) →* Q)
    (S : Q)
    (hS : S * S = 1)
    (hreflect :
      ∀ i : ZMod n,
        S * ρ (Multiplicative.ofAdd i) * S =
          ρ (Multiplicative.ofAdd (-i))) :
    DihedralGroup n →* Q where
  toFun
    | .r i => ρ (Multiplicative.ofAdd i)
    | .sr i =>
        S * ρ (Multiplicative.ofAdd i)
  map_one' := by
    rw [DihedralGroup.one_def]
    change ρ (Multiplicative.ofAdd (0 : ZMod n)) = 1
    rw [ofAdd_zero, map_one]
  map_mul' x y := by
    have hmove (i : ZMod n) :
        ρ (Multiplicative.ofAdd i) * S =
          S * ρ (Multiplicative.ofAdd (-i)) := by
      calc
        ρ (Multiplicative.ofAdd i) * S =
            1 * (ρ (Multiplicative.ofAdd i) * S) := by
          rw [one_mul]
        _ =
            (S * S) * (ρ (Multiplicative.ofAdd i) * S) := by
          rw [hS]
        _ =
            S * (S * ρ (Multiplicative.ofAdd i) * S) := by
          simp only [mul_assoc]
        _ =
            S * ρ (Multiplicative.ofAdd (-i)) := by
          rw [hreflect]
    cases x with
    | r i =>
        cases y with
        | r j =>
            rw [DihedralGroup.r_mul_r]
            change
              ρ (Multiplicative.ofAdd (i + j)) =
                ρ (Multiplicative.ofAdd i) *
                  ρ (Multiplicative.ofAdd j)
            rw [ofAdd_add, map_mul]
        | sr j =>
            rw [DihedralGroup.r_mul_sr]
            change
              S * ρ (Multiplicative.ofAdd (j - i)) =
                ρ (Multiplicative.ofAdd i) *
                  (S * ρ (Multiplicative.ofAdd j))
            have hindex :
                Multiplicative.ofAdd (j - i) =
                  Multiplicative.ofAdd (-i) *
                    Multiplicative.ofAdd j := by
              calc
                Multiplicative.ofAdd (j - i) =
                    Multiplicative.ofAdd (-i + j) :=
                  congrArg Multiplicative.ofAdd (by abel)
                _ =
                    Multiplicative.ofAdd (-i) *
                      Multiplicative.ofAdd j :=
                  ofAdd_add _ _
            calc
              S * ρ (Multiplicative.ofAdd (j - i)) =
                  S * ρ
                    (Multiplicative.ofAdd (-i) *
                      Multiplicative.ofAdd j) := by rw [hindex]
              _ =
                  S * (ρ (Multiplicative.ofAdd (-i)) *
                    ρ (Multiplicative.ofAdd j)) := by rw [map_mul]
              _ =
                  (S * ρ (Multiplicative.ofAdd (-i))) *
                    ρ (Multiplicative.ofAdd j) := by
                rw [mul_assoc]
              _ =
                  (ρ (Multiplicative.ofAdd i) * S) *
                    ρ (Multiplicative.ofAdd j) := by rw [hmove]
              _ =
                  ρ (Multiplicative.ofAdd i) *
                    (S * ρ (Multiplicative.ofAdd j)) := by
                rw [mul_assoc]
    | sr i =>
        cases y with
        | r j =>
            rw [DihedralGroup.sr_mul_r]
            change
              S * ρ (Multiplicative.ofAdd (i + j)) =
                (S * ρ (Multiplicative.ofAdd i)) *
                  ρ (Multiplicative.ofAdd j)
            rw [ofAdd_add, map_mul, mul_assoc]
        | sr j =>
            rw [DihedralGroup.sr_mul_sr]
            change
              ρ (Multiplicative.ofAdd (j - i)) =
                (S * ρ (Multiplicative.ofAdd i)) *
                  (S * ρ (Multiplicative.ofAdd j))
            have hindex :
                Multiplicative.ofAdd (j - i) =
                  Multiplicative.ofAdd (-i) *
                    Multiplicative.ofAdd j := by
              calc
                Multiplicative.ofAdd (j - i) =
                    Multiplicative.ofAdd (-i + j) :=
                  congrArg Multiplicative.ofAdd (by abel)
                _ =
                    Multiplicative.ofAdd (-i) *
                      Multiplicative.ofAdd j :=
                  ofAdd_add _ _
            calc
              ρ (Multiplicative.ofAdd (j - i)) =
                  ρ (Multiplicative.ofAdd (-i) *
                    Multiplicative.ofAdd j) := by rw [hindex]
              _ =
                  ρ (Multiplicative.ofAdd (-i)) *
                    ρ (Multiplicative.ofAdd j) := by rw [map_mul]
              _ =
                  (S * ρ (Multiplicative.ofAdd i) * S) *
                    ρ (Multiplicative.ofAdd j) := by rw [hreflect]
              _ =
                  (S * ρ (Multiplicative.ofAdd i)) *
                    (S * ρ (Multiplicative.ofAdd j)) := by
                rw [mul_assoc]

/--
Bundle a cyclic matrix action and a compatible reflection into a dihedral
matrix representation.
-/
def dihedralMatrixHom
    (n : ℕ) (A : GL (Fin 2) ℤ) (hA : orderOf A = n)
    (S : GL (Fin 2) ℤ)
    (hS : S * S = 1)
    (hreflect :
      ∀ i : ZMod n,
        S * cyclicMatrixHom n A hA (Multiplicative.ofAdd i) * S =
          cyclicMatrixHom n A hA (Multiplicative.ofAdd (-i))) :
    DihedralGroup n →* GL (Fin 2) ℤ :=
  dihedralHomOfCyclic (cyclicMatrixHom n A hA) S hS hreflect

@[simp]
theorem dihedralMatrixHom_r_one
    (n : ℕ) (A : GL (Fin 2) ℤ) (hA : orderOf A = n)
    (S : GL (Fin 2) ℤ) (hS : S * S = 1)
    (hreflect :
      ∀ i : ZMod n,
        S * cyclicMatrixHom n A hA (Multiplicative.ofAdd i) * S =
          cyclicMatrixHom n A hA (Multiplicative.ofAdd (-i))) :
    dihedralMatrixHom n A hA S hS hreflect
        (DihedralGroup.r 1) = A := by
  simp [dihedralMatrixHom, dihedralHomOfCyclic]

@[simp]
theorem dihedralMatrixHom_sr_zero
    (n : ℕ) (A : GL (Fin 2) ℤ) (hA : orderOf A = n)
    (S : GL (Fin 2) ℤ) (hS : S * S = 1)
    (hreflect :
      ∀ i : ZMod n,
        S * cyclicMatrixHom n A hA (Multiplicative.ofAdd i) * S =
          cyclicMatrixHom n A hA (Multiplicative.ofAdd (-i))) :
    dihedralMatrixHom n A hA S hS hreflect
        (DihedralGroup.sr 0) = S := by
  simp [dihedralMatrixHom, dihedralHomOfCyclic]

/-- The reflection halfway between the two even hexagonal reflection axes. -/
def oddComplexReflection : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE *
    rotation (ZMod.toCircle (N := 6) (1 : ZMod 6))

private theorem oddComplexReflection_sq :
    oddComplexReflection * oddComplexReflection = 1 := by
  apply LinearIsometryEquiv.ext
  intro z
  have hunit :
      (ZMod.toCircle (N := 6) (-1 : ZMod 6) : ℂ) *
          (ZMod.toCircle (N := 6) (1 : ZMod 6) : ℂ) =
        1 :=
    coe_toCircle_neg_mul 6 1
  simp [oddComplexReflection, rotation_apply, conj_toCircle]
  rw [← mul_assoc, hunit, one_mul]

private theorem oddComplexReflection_relation_three
    (i : ZMod 3) :
    oddComplexReflection *
          rotation (ZMod.toCircle (N := 3) i) *
        oddComplexReflection =
      rotation (ZMod.toCircle (N := 3) (-i)) := by
  apply LinearIsometryEquiv.ext
  intro z
  have hunit :
      (ZMod.toCircle (N := 6) (1 : ZMod 6) : ℂ) *
          (ZMod.toCircle (N := 6) (-1 : ZMod 6) : ℂ) =
        1 :=
    coe_toCircle_mul_neg 6 1
  simp [oddComplexReflection, rotation_apply,
    conj_toCircle,
    mul_assoc, mul_comm, mul_left_comm]
  exact Or.inl hunit

/-- The order-three dihedral action using the odd hexagonal reflection axis. -/
def dihedralThreeOddComplexHom :
    DihedralGroup 3 →* (ℂ ≃ₗᵢ[ℝ] ℂ) :=
  dihedralHomOfCyclic
    (rotation.comp
      (ZMod.toCircle (N := 3)).toMonoidHom)
    oddComplexReflection oddComplexReflection_sq
    oddComplexReflection_relation_three

/-- The odd-axis order-three dihedral action is faithful. -/
theorem dihedralThreeOddComplexHom_injective :
    Function.Injective dihedralThreeOddComplexHom := by
  intro x y hxy
  cases x with
  | r i =>
      cases y with
      | r j =>
          have hcircle :
              ZMod.toCircle (N := 3) i =
                ZMod.toCircle (N := 3) j :=
            rotation_injective hxy
          exact congrArg DihedralGroup.r
            (ZMod.injective_toCircle hcircle)
      | sr j =>
          have hshape :
              dihedralThreeOddComplexHom
                  (DihedralGroup.sr j) =
                Complex.conjLIE *
                  rotation
                    (ZMod.toCircle (N := 6) (1 : ZMod 6) *
                      ZMod.toCircle (N := 3) j) := by
            apply LinearIsometryEquiv.ext
            intro z
            simp [dihedralThreeOddComplexHom,
              dihedralHomOfCyclic, oddComplexReflection,
              rotation_apply, mul_assoc]
          rw [hshape] at hxy
          exact
            (rotation_ne_reflectedRotation
              (ZMod.toCircle i)
              (ZMod.toCircle (N := 6) (1 : ZMod 6) *
                ZMod.toCircle j) hxy).elim
  | sr i =>
      cases y with
      | r j =>
          have hshape :
              dihedralThreeOddComplexHom
                  (DihedralGroup.sr i) =
                Complex.conjLIE *
                  rotation
                    (ZMod.toCircle (N := 6) (1 : ZMod 6) *
                      ZMod.toCircle (N := 3) i) := by
            apply LinearIsometryEquiv.ext
            intro z
            simp [dihedralThreeOddComplexHom,
              dihedralHomOfCyclic, oddComplexReflection,
              rotation_apply, mul_assoc]
          rw [hshape] at hxy
          exact
            (rotation_ne_reflectedRotation
              (ZMod.toCircle j)
              (ZMod.toCircle (N := 6) (1 : ZMod 6) *
                ZMod.toCircle i) hxy.symm).elim
      | sr j =>
          have hrotation :
              rotation (ZMod.toCircle (N := 3) i) =
                rotation (ZMod.toCircle (N := 3) j) := by
            exact mul_left_cancel hxy
          have hcircle :
              ZMod.toCircle (N := 3) i =
                ZMod.toCircle (N := 3) j :=
            rotation_injective hrotation
          exact congrArg DihedralGroup.sr
            (ZMod.injective_toCircle hcircle)

/-- Transport the odd-axis order-three action to `E²`. -/
def dihedralThreeOddEuclideanHom :
    DihedralGroup 3 →* (E 2 ≃ₗᵢ[ℝ] E 2) :=
  transportComplexIsometryHom.comp dihedralThreeOddComplexHom

theorem dihedralThreeOddEuclideanHom_injective :
    Function.Injective dihedralThreeOddEuclideanHom :=
  transportComplexIsometry_injective.comp
    dihedralThreeOddComplexHom_injective

private theorem splitIntegralReflectionGL_sq :
    splitIntegralReflectionGL * splitIntegralReflectionGL = 1 := by
  apply Units.ext
  decide

private theorem nonsplitIntegralReflectionGL_sq :
    nonsplitIntegralReflectionGL *
        nonsplitIntegralReflectionGL = 1 := by
  apply Units.ext
  decide

private theorem oddHexagonalReflectionGL_sq :
    oddHexagonalReflectionGL * oddHexagonalReflectionGL = 1 := by
  apply Units.ext
  decide

private theorem splitReflection_relation_one
    (i : ZMod 1) :
    splitIntegralReflectionGL *
          cyclicMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
            (Multiplicative.ofAdd i) *
        splitIntegralReflectionGL =
      cyclicMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i
  apply Units.ext
  decide

private theorem nonsplitReflection_relation_one
    (i : ZMod 1) :
    nonsplitIntegralReflectionGL *
          cyclicMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
            (Multiplicative.ofAdd i) *
        nonsplitIntegralReflectionGL =
      cyclicMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i
  apply Units.ext
  decide

private theorem splitReflection_relation_two
    (i : ZMod 2) :
    splitIntegralReflectionGL *
          cyclicMatrixHom 2 integralRotationTwoGL
            orderOf_integralRotationTwoGL
            (Multiplicative.ofAdd i) *
        splitIntegralReflectionGL =
      cyclicMatrixHom 2 integralRotationTwoGL
        orderOf_integralRotationTwoGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

private theorem nonsplitReflection_relation_two
    (i : ZMod 2) :
    nonsplitIntegralReflectionGL *
          cyclicMatrixHom 2 integralRotationTwoGL
            orderOf_integralRotationTwoGL
            (Multiplicative.ofAdd i) *
        nonsplitIntegralReflectionGL =
      cyclicMatrixHom 2 integralRotationTwoGL
        orderOf_integralRotationTwoGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

private theorem nonsplitReflection_relation_three
    (i : ZMod 3) :
    nonsplitIntegralReflectionGL *
          cyclicMatrixHom 3 integralRotationThreeGL
            orderOf_integralRotationThreeGL
            (Multiplicative.ofAdd i) *
        nonsplitIntegralReflectionGL =
      cyclicMatrixHom 3 integralRotationThreeGL
        orderOf_integralRotationThreeGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

private theorem oddReflection_relation_three
    (i : ZMod 3) :
    oddHexagonalReflectionGL *
          cyclicMatrixHom 3 integralRotationThreeGL
            orderOf_integralRotationThreeGL
            (Multiplicative.ofAdd i) *
        oddHexagonalReflectionGL =
      cyclicMatrixHom 3 integralRotationThreeGL
        orderOf_integralRotationThreeGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

private theorem splitReflection_relation_four
    (i : ZMod 4) :
    splitIntegralReflectionGL *
          cyclicMatrixHom 4 integralRotationFourGL
            orderOf_integralRotationFourGL
            (Multiplicative.ofAdd i) *
        splitIntegralReflectionGL =
      cyclicMatrixHom 4 integralRotationFourGL
        orderOf_integralRotationFourGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

private theorem nonsplitReflection_relation_six
    (i : ZMod 6) :
    nonsplitIntegralReflectionGL *
          cyclicMatrixHom 6 integralRotationSixGL
            orderOf_integralRotationSixGL
            (Multiplicative.ofAdd i) *
        nonsplitIntegralReflectionGL =
      cyclicMatrixHom 6 integralRotationSixGL
        orderOf_integralRotationSixGL
        (Multiplicative.ofAdd (-i)) := by
  fin_cases i <;> apply Units.ext <;> decide

/-- The split order-two integral point group. -/
def dihedralOneSplitMatrixHom :
    DihedralGroup 1 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
    splitIntegralReflectionGL splitIntegralReflectionGL_sq
    splitReflection_relation_one

/-- The nonsplit order-two integral point group. -/
def dihedralOneNonsplitMatrixHom :
    DihedralGroup 1 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 1 (1 : GL (Fin 2) ℤ) (by simp)
    nonsplitIntegralReflectionGL nonsplitIntegralReflectionGL_sq
    nonsplitReflection_relation_one

/-- The split order-four integral point group. -/
def dihedralTwoSplitMatrixHom :
    DihedralGroup 2 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 2 integralRotationTwoGL
    orderOf_integralRotationTwoGL
    splitIntegralReflectionGL splitIntegralReflectionGL_sq
    splitReflection_relation_two

/-- The nonsplit order-four integral point group. -/
def dihedralTwoNonsplitMatrixHom :
    DihedralGroup 2 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 2 integralRotationTwoGL
    orderOf_integralRotationTwoGL
    nonsplitIntegralReflectionGL nonsplitIntegralReflectionGL_sq
    nonsplitReflection_relation_two

/-- The even-reflection order-six integral point group. -/
def dihedralThreeEvenMatrixHom :
    DihedralGroup 3 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 3 integralRotationThreeGL
    orderOf_integralRotationThreeGL
    nonsplitIntegralReflectionGL nonsplitIntegralReflectionGL_sq
    nonsplitReflection_relation_three

/-- The odd-reflection order-six integral point group. -/
def dihedralThreeOddMatrixHom :
    DihedralGroup 3 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 3 integralRotationThreeGL
    orderOf_integralRotationThreeGL
    oddHexagonalReflectionGL oddHexagonalReflectionGL_sq
    oddReflection_relation_three

/-- The order-eight square integral point group. -/
def dihedralFourMatrixHom :
    DihedralGroup 4 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 4 integralRotationFourGL
    orderOf_integralRotationFourGL
    splitIntegralReflectionGL splitIntegralReflectionGL_sq
    splitReflection_relation_four

/-- The order-twelve hexagonal integral point group. -/
def dihedralSixMatrixHom :
    DihedralGroup 6 →* GL (Fin 2) ℤ :=
  dihedralMatrixHom 6 integralRotationSixGL
    orderOf_integralRotationSixGL
    nonsplitIntegralReflectionGL nonsplitIntegralReflectionGL_sq
    nonsplitReflection_relation_six

private theorem hexagonalRotationOne_coordinate :
    basisChange hexagonalLatticeBasis (standardBasis 2) *
          (cyclicEuclideanRotationHom 1
            (Multiplicative.ofAdd 1)).toLinearEquiv *
        (basisChange hexagonalLatticeBasis (standardBasis 2))⁻¹ =
      integralGeneralLinearEquiv (1 : GL (Fin 2) ℤ) := by
  have hone :
      (Multiplicative.ofAdd (1 : ZMod 1)) = 1 :=
    Subsingleton.elim _ _
  rw [hone, map_one]
  change
    basisChange hexagonalLatticeBasis (standardBasis 2) *
          1 *
        (basisChange hexagonalLatticeBasis (standardBasis 2))⁻¹ =
      integralGeneralLinearEquivHom 1
  rw [map_one]
  group

private theorem hexagonalRotationTwo_coordinate :
    basisChange hexagonalLatticeBasis (standardBasis 2) *
          (cyclicEuclideanRotationHom 2
            (Multiplicative.ofAdd 1)).toLinearEquiv *
        (basisChange hexagonalLatticeBasis (standardBasis 2))⁻¹ =
      integralGeneralLinearEquiv integralRotationTwoGL := by
  apply basisChange_conjugate_eq_of_basis
  intro i
  have haction :
      cyclicEuclideanRotationHom 2 (Multiplicative.ofAdd 1)
          (hexagonalLatticeBasis i) =
        -hexagonalLatticeBasis i := by
    rw [hexagonalLatticeBasis_apply,
      cyclicEuclideanRotationHom_apply_complexPlaneIsometry]
    simp only [toAdd_ofAdd]
    have hneg :
        -complexPlaneIsometry (hexagonalComplexBasis i) =
          complexPlaneIsometry (-hexagonalComplexBasis i) := by
      exact
        (complexPlaneIsometry.map_neg
          (hexagonalComplexBasis i)).symm
    rw [hneg]
    exact congrArg complexPlaneIsometry <| by
      calc
        (ZMod.toCircle (N := 2) (1 : ZMod 2) : ℂ) *
            hexagonalComplexBasis i =
            (-1 : ℂ) * hexagonalComplexBasis i :=
          congrArg (fun c : ℂ => c * hexagonalComplexBasis i)
            cyclicRootTwo
        _ = -hexagonalComplexBasis i := by ring
  have hactionLinear :
      (cyclicEuclideanRotationHom 2
          (Multiplicative.ofAdd 1)).toLinearEquiv
          (hexagonalLatticeBasis i) =
        -hexagonalLatticeBasis i :=
    haction
  rw [hactionLinear, map_neg, basisChange_basis,
    integralGeneralLinearEquiv_standardBasis]
  fin_cases i <;> simp [integralRotationTwoMatrix]

private theorem dihedralOneSplit_coordinateHom :
    coordinateConjugateHom squareLatticeBasis
        (dihedralEuclideanHom 1) =
      integralGeneralLinearEquivHom.comp
        dihedralOneSplitMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralOneSplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareRotationOne_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralOneSplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareReflection_coordinate

private theorem dihedralOneNonsplit_coordinateHom :
    coordinateConjugateHom hexagonalLatticeBasis
        (dihedralEuclideanHom 1) =
      integralGeneralLinearEquivHom.comp
        dihedralOneNonsplitMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralOneNonsplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalRotationOne_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralOneNonsplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalReflection_coordinate

private theorem dihedralTwoSplit_coordinateHom :
    coordinateConjugateHom squareLatticeBasis
        (dihedralEuclideanHom 2) =
      integralGeneralLinearEquivHom.comp
        dihedralTwoSplitMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralTwoSplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareRotationTwo_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralTwoSplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareReflection_coordinate

private theorem dihedralTwoNonsplit_coordinateHom :
    coordinateConjugateHom hexagonalLatticeBasis
        (dihedralEuclideanHom 2) =
      integralGeneralLinearEquivHom.comp
        dihedralTwoNonsplitMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralTwoNonsplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalRotationTwo_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralTwoNonsplitMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalReflection_coordinate

private theorem dihedralThreeEven_coordinateHom :
    coordinateConjugateHom hexagonalLatticeBasis
        (dihedralEuclideanHom 3) =
      integralGeneralLinearEquivHom.comp
        dihedralThreeEvenMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralThreeEvenMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalRotationThree_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralThreeEvenMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalReflection_coordinate

private theorem dihedralThreeOdd_coordinateHom :
    coordinateConjugateHom hexagonalLatticeBasis
        dihedralThreeOddEuclideanHom =
      integralGeneralLinearEquivHom.comp
        dihedralThreeOddMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom,
      dihedralThreeOddEuclideanHom,
      dihedralThreeOddComplexHom, dihedralThreeOddMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalRotationThree_coordinate
  · simpa [coordinateConjugateHom,
      dihedralThreeOddEuclideanHom,
      dihedralThreeOddComplexHom, dihedralThreeOddMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic,
      oddComplexReflection] using
      oddHexagonalReflection_coordinate

private theorem dihedralFour_coordinateHom :
    coordinateConjugateHom squareLatticeBasis
        (dihedralEuclideanHom 4) =
      integralGeneralLinearEquivHom.comp
        dihedralFourMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralFourMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareRotationFour_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralFourMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      squareReflection_coordinate

private theorem dihedralSix_coordinateHom :
    coordinateConjugateHom hexagonalLatticeBasis
        (dihedralEuclideanHom 6) =
      integralGeneralLinearEquivHom.comp
        dihedralSixMatrixHom := by
  apply monoidHom_dihedral_ext
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralSixMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalRotationSix_coordinate
  · simpa [coordinateConjugateHom, dihedralEuclideanHom,
      complexDihedralHom, dihedralSixMatrixHom,
      dihedralMatrixHom, dihedralHomOfCyclic] using
      hexagonalReflection_coordinate

/-- A unimodular integer matrix acts invertibly on the standard torus. -/
def integralGeneralLinearTorusEquiv
    (A : GL (Fin 2) ℤ) :
    standardTorus 2 ≃+ standardTorus 2 where
  toFun :=
    integralMatrixTorusMap
      (A : Matrix (Fin 2) (Fin 2) ℤ)
  invFun :=
    integralMatrixTorusMap
      (↑A⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv t := by
    rw [← AddMonoidHom.comp_apply,
      ← integralMatrixTorusMap_mul,
      ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
      GeneralLinearGroup.coe_one, integralMatrixTorusMap_one]
    rfl
  right_inv t := by
    rw [← AddMonoidHom.comp_apply,
      ← integralMatrixTorusMap_mul,
      ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, integralMatrixTorusMap_one]
    rfl
  map_add' x y :=
    (integralMatrixTorusMap
      (A : Matrix (Fin 2) (Fin 2) ℤ)).map_add x y

/-- Integral matrices fixing a torus point form a subgroup. -/
def integralTorusFixingSubgroup
    (t : standardTorus 2) :
    Subgroup (GL (Fin 2) ℤ) where
  carrier := {A | integralGeneralLinearTorusEquiv A t = t}
  one_mem' := by
    change
      integralMatrixTorusMap
          (1 : Matrix (Fin 2) (Fin 2) ℤ) t = t
    rw [integralMatrixTorusMap_one]
    rfl
  mul_mem' := by
    intro A B hA hB
    change
      integralMatrixTorusMap
          ((A * B : GL (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ) t = t
    rw [GeneralLinearGroup.coe_mul,
      integralMatrixTorusMap_mul,
      AddMonoidHom.comp_apply]
    change
      integralGeneralLinearTorusEquiv A
          (integralGeneralLinearTorusEquiv B t) = t
    rw [hB, hA]
  inv_mem' := by
    intro A hA
    calc
      integralGeneralLinearTorusEquiv A⁻¹ t =
          integralGeneralLinearTorusEquiv A⁻¹
            (integralGeneralLinearTorusEquiv A t) := by rw [hA]
      _ = t := (integralGeneralLinearTorusEquiv A).left_inv t

/--
For a dihedral representation it is enough to check that the canonical
rotation and reflection generators fix a torus point.
-/
theorem dihedralMatrix_fixed_of_generators
    {n : ℕ} (ρ : DihedralGroup n →* GL (Fin 2) ℤ)
    (t : standardTorus 2)
    (hr :
      integralGeneralLinearTorusEquiv
        (ρ (.r 1)) t = t)
    (hs :
      integralGeneralLinearTorusEquiv
        (ρ (.sr 0)) t = t) :
    ∀ A : DihedralGroup n,
      integralGeneralLinearTorusEquiv (ρ A) t = t := by
  intro A
  cases A with
  | r i =>
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      have hi :
          (DihedralGroup.r i : DihedralGroup n) =
            (DihedralGroup.r 1) ^ k := by
        rw [DihedralGroup.r_one_zpow, hk]
      rw [hi, map_zpow]
      exact (integralTorusFixingSubgroup t).zpow_mem hr k
  | sr i =>
      have hi :
          (DihedralGroup.sr i : DihedralGroup n) =
            DihedralGroup.sr 0 * DihedralGroup.r i := by
        simp
      rw [hi, map_mul]
      apply (integralTorusFixingSubgroup t).mul_mem hs
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective i
      have hir :
          (DihedralGroup.r i : DihedralGroup n) =
            (DihedralGroup.r 1) ^ k := by
        rw [DihedralGroup.r_one_zpow, hk]
      rw [hir, map_zpow]
      exact (integralTorusFixingSubgroup t).zpow_mem hr k

/-- Coordinate half-points are their own additive inverses. -/
theorem neg_standardTorusHalfPoint
    (i j : Fin 2) :
    -standardTorusHalfPoint i j =
      standardTorusHalfPoint i j := by
  rw [standardTorusHalfPoint, standardTorusPoint_neg]
  have hcoords :
      ∃ m n : ℤ,
        -(((i : ℕ) : ℝ) / 2) - ((i : ℕ) : ℝ) / 2 = m ∧
        -(((j : ℕ) : ℝ) / 2) - ((j : ℕ) : ℝ) / 2 = n := by
    refine ⟨-(i : ℕ), -(j : ℕ), ?_, ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> norm_num
  simpa only [standardTorusPoint] using
    (standardTorusMk_planeVector_eq_iff
      (-(((i : ℕ) : ℝ) / 2)) (-(((j : ℕ) : ℝ) / 2))
      (((i : ℕ) : ℝ) / 2) (((j : ℕ) : ℝ) / 2)).mpr hcoords

private theorem integralRotationTwo_fixes_halfPoint
    (i j : Fin 2) :
    integralGeneralLinearTorusEquiv
        integralRotationTwoGL
        (standardTorusHalfPoint i j) =
      standardTorusHalfPoint i j := by
  change
    integralMatrixTorusMap integralRotationTwoMatrix
        (standardTorusHalfPoint i j) =
      standardTorusHalfPoint i j
  rw [integralRotationTwo_torusMap_eq_neg,
    neg_standardTorusHalfPoint]

private theorem splitReflection_fixes_halfPoint
    (i j : Fin 2) :
    integralGeneralLinearTorusEquiv
        splitIntegralReflectionGL
        (standardTorusHalfPoint i j) =
      standardTorusHalfPoint i j := by
  change
    integralMatrixTorusMap splitIntegralReflectionMatrix
        (standardTorusHalfPoint i j) =
      standardTorusHalfPoint i j
  rw [standardTorusHalfPoint,
    splitIntegralReflection_torusMap_standardTorusPoint]
  have hcoords :
      ∃ m n : ℤ,
        ((i : ℕ) : ℝ) / 2 - ((i : ℕ) : ℝ) / 2 = m ∧
        -(((j : ℕ) : ℝ) / 2) - ((j : ℕ) : ℝ) / 2 = n := by
    refine ⟨0, -(j : ℕ), by norm_num, ?_⟩
    fin_cases j <;> norm_num
  simpa only [standardTorusPoint] using
    (standardTorusMk_planeVector_eq_iff
      (((i : ℕ) : ℝ) / 2) (-(((j : ℕ) : ℝ) / 2))
      (((i : ℕ) : ℝ) / 2) (((j : ℕ) : ℝ) / 2)).mpr hcoords

private theorem integralRotationFour_fixes_diagonalHalfPoint :
    integralGeneralLinearTorusEquiv
        integralRotationFourGL
        (standardTorusHalfPoint 1 1) =
      standardTorusHalfPoint 1 1 := by
  change
    integralMatrixTorusMap integralRotationFourMatrix
        (standardTorusHalfPoint 1 1) =
      standardTorusHalfPoint 1 1
  rw [standardTorusHalfPoint,
    integralMatrixTorusMap_standardTorusPoint]
  norm_num [integralRotationFourMatrix]
  simpa only [standardTorusPoint] using
    (standardTorusMk_planeVector_eq_iff
      (-(1 / 2)) (1 / 2) (1 / 2) (1 / 2)).mpr
        ⟨-1, 0, by norm_num, by norm_num⟩

/--
A residue fixed by every rotation and negated by every reflection defines a
dihedral torus cocycle which vanishes on the rotation subgroup and has one
uniform value on the reflection coset.
-/
def dihedralReflectionResidueCocycle
    {n : ℕ} (ρ : DihedralGroup n →* GL (Fin 2) ℤ)
    (t : standardTorus 2)
    (hrotation :
      ∀ i : ZMod n,
        integralMatrixTorusMap
          (ρ (.r i) : Matrix (Fin 2) (Fin 2) ℤ) t = t)
    (hreflection :
      ∀ i : ZMod n,
        integralMatrixTorusMap
          (ρ (.sr i) : Matrix (Fin 2) (Fin 2) ℤ) t = -t) :
    IntegralTorusCocycle (DihedralGroup n) where
  matrix := ρ
  residue
    | .r _ => 0
    | .sr _ => t
  residue_one := rfl
  residue_mul A B := by
    cases A with
    | r i =>
        cases B with
        | r j => simp
        | sr j => simpa using (hrotation i).symm
    | sr i =>
        cases B with
        | r j => simp
        | sr j => simpa using
            (congrArg (t + ·) (hreflection i)).symm

/-- A generator-fixed two-torsion point supplies the reflection residue cocycle. -/
def dihedralHalfPointCocycle
    {n : ℕ} (ρ : DihedralGroup n →* GL (Fin 2) ℤ)
    (i j : Fin 2)
    (hr :
      integralGeneralLinearTorusEquiv
        (ρ (.r 1)) (standardTorusHalfPoint i j) =
          standardTorusHalfPoint i j)
    (hs :
      integralGeneralLinearTorusEquiv
        (ρ (.sr 0)) (standardTorusHalfPoint i j) =
          standardTorusHalfPoint i j) :
    IntegralTorusCocycle (DihedralGroup n) :=
  dihedralReflectionResidueCocycle ρ
    (standardTorusHalfPoint i j)
    (fun k => by
      change
        integralGeneralLinearTorusEquiv
            (ρ (.r k)) (standardTorusHalfPoint i j) =
          standardTorusHalfPoint i j
      exact dihedralMatrix_fixed_of_generators ρ
        (standardTorusHalfPoint i j) hr hs (.r k))
    (fun k => by
      change
        integralGeneralLinearTorusEquiv
            (ρ (.sr k)) (standardTorusHalfPoint i j) =
          -standardTorusHalfPoint i j
      rw [dihedralMatrix_fixed_of_generators ρ
        (standardTorusHalfPoint i j) hr hs (.sr k),
        neg_standardTorusHalfPoint])

/-- Glide-reflection residue for the `pg` row. -/
def pgIntegralTorusCocycle :
    IntegralTorusCocycle (DihedralGroup 1) :=
  dihedralHalfPointCocycle dihedralOneSplitMatrixHom 1 0
    (by
      change
        integralMatrixTorusMap
            (1 : Matrix (Fin 2) (Fin 2) ℤ)
            (standardTorusHalfPoint 1 0) =
          standardTorusHalfPoint 1 0
      rw [integralMatrixTorusMap_one]
      rfl)
    (by
      simpa [dihedralOneSplitMatrixHom] using
        splitReflection_fixes_halfPoint 1 0)

/-- Single-glide residue for the `pmg` row. -/
def pmgIntegralTorusCocycle :
    IntegralTorusCocycle (DihedralGroup 2) :=
  dihedralHalfPointCocycle dihedralTwoSplitMatrixHom 1 0
    (by
      simpa [dihedralTwoSplitMatrixHom] using
        integralRotationTwo_fixes_halfPoint 1 0)
    (by
      simpa [dihedralTwoSplitMatrixHom] using
        splitReflection_fixes_halfPoint 1 0)

/-- Double-glide residue for the `pgg` row. -/
def pggIntegralTorusCocycle :
    IntegralTorusCocycle (DihedralGroup 2) :=
  dihedralHalfPointCocycle dihedralTwoSplitMatrixHom 1 1
    (by
      simpa [dihedralTwoSplitMatrixHom] using
        integralRotationTwo_fixes_halfPoint 1 1)
    (by
      simpa [dihedralTwoSplitMatrixHom] using
        splitReflection_fixes_halfPoint 1 1)

/-- Diagonal half-residue for the `p4g` row. -/
def p4gIntegralTorusCocycle :
    IntegralTorusCocycle (DihedralGroup 4) :=
  dihedralHalfPointCocycle dihedralFourMatrixHom 1 1
    (by
      simpa [dihedralFourMatrixHom] using
        integralRotationFour_fixes_diagonalHalfPoint)
    (by
      simpa [dihedralFourMatrixHom] using
        splitReflection_fixes_halfPoint 1 1)

/-- Zero-residue realization of the split `D₁` point group. -/
def dihedralOneSplitZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 1) where
  basis := squareLatticeBasis
  cocycle := zeroIntegralTorusCocycle dihedralOneSplitMatrixHom
  linear := dihedralEuclideanHom 1
  linear_injective := dihedralEuclideanHom_injective 1
  coordinate_linear A :=
    DFunLike.congr_fun dihedralOneSplit_coordinateHom A

/-- Zero-residue realization of the nonsplit `D₁` point group. -/
def dihedralOneNonsplitZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 1) where
  basis := hexagonalLatticeBasis
  cocycle := zeroIntegralTorusCocycle
    dihedralOneNonsplitMatrixHom
  linear := dihedralEuclideanHom 1
  linear_injective := dihedralEuclideanHom_injective 1
  coordinate_linear A :=
    DFunLike.congr_fun dihedralOneNonsplit_coordinateHom A

/-- Zero-residue realization of the split `D₂` point group. -/
def dihedralTwoSplitZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 2) where
  basis := squareLatticeBasis
  cocycle := zeroIntegralTorusCocycle dihedralTwoSplitMatrixHom
  linear := dihedralEuclideanHom 2
  linear_injective := dihedralEuclideanHom_injective 2
  coordinate_linear A :=
    DFunLike.congr_fun dihedralTwoSplit_coordinateHom A

/-- Zero-residue realization of the nonsplit `D₂` point group. -/
def dihedralTwoNonsplitZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 2) where
  basis := hexagonalLatticeBasis
  cocycle := zeroIntegralTorusCocycle
    dihedralTwoNonsplitMatrixHom
  linear := dihedralEuclideanHom 2
  linear_injective := dihedralEuclideanHom_injective 2
  coordinate_linear A :=
    DFunLike.congr_fun dihedralTwoNonsplit_coordinateHom A

/-- Zero-residue realization of the even-axis `D₃` point group. -/
def dihedralThreeEvenZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 3) where
  basis := hexagonalLatticeBasis
  cocycle := zeroIntegralTorusCocycle
    dihedralThreeEvenMatrixHom
  linear := dihedralEuclideanHom 3
  linear_injective := dihedralEuclideanHom_injective 3
  coordinate_linear A :=
    DFunLike.congr_fun dihedralThreeEven_coordinateHom A

/-- Zero-residue realization of the odd-axis `D₃` point group. -/
def dihedralThreeOddZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 3) where
  basis := hexagonalLatticeBasis
  cocycle := zeroIntegralTorusCocycle
    dihedralThreeOddMatrixHom
  linear := dihedralThreeOddEuclideanHom
  linear_injective := dihedralThreeOddEuclideanHom_injective
  coordinate_linear A :=
    DFunLike.congr_fun dihedralThreeOdd_coordinateHom A

/-- Zero-residue realization of the `D₄` point group. -/
def dihedralFourZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 4) where
  basis := squareLatticeBasis
  cocycle := zeroIntegralTorusCocycle dihedralFourMatrixHom
  linear := dihedralEuclideanHom 4
  linear_injective := dihedralEuclideanHom_injective 4
  coordinate_linear A :=
    DFunLike.congr_fun dihedralFour_coordinateHom A

/-- Zero-residue realization of the `D₆` point group. -/
def dihedralSixZeroRealization :
    EuclideanCocycleRealization (DihedralGroup 6) where
  basis := hexagonalLatticeBasis
  cocycle := zeroIntegralTorusCocycle dihedralSixMatrixHom
  linear := dihedralEuclideanHom 6
  linear_injective := dihedralEuclideanHom_injective 6
  coordinate_linear A :=
    DFunLike.congr_fun dihedralSix_coordinateHom A

/-- Euclidean realization of the glide-reflection `pg` row. -/
def pgRealization :
    EuclideanCocycleRealization (DihedralGroup 1) where
  basis := squareLatticeBasis
  cocycle := pgIntegralTorusCocycle
  linear := dihedralEuclideanHom 1
  linear_injective := dihedralEuclideanHom_injective 1
  coordinate_linear A :=
    DFunLike.congr_fun dihedralOneSplit_coordinateHom A

/-- Euclidean realization of the `pmg` row. -/
def pmgRealization :
    EuclideanCocycleRealization (DihedralGroup 2) where
  basis := squareLatticeBasis
  cocycle := pmgIntegralTorusCocycle
  linear := dihedralEuclideanHom 2
  linear_injective := dihedralEuclideanHom_injective 2
  coordinate_linear A :=
    DFunLike.congr_fun dihedralTwoSplit_coordinateHom A

/-- Euclidean realization of the `pgg` row. -/
def pggRealization :
    EuclideanCocycleRealization (DihedralGroup 2) where
  basis := squareLatticeBasis
  cocycle := pggIntegralTorusCocycle
  linear := dihedralEuclideanHom 2
  linear_injective := dihedralEuclideanHom_injective 2
  coordinate_linear A :=
    DFunLike.congr_fun dihedralTwoSplit_coordinateHom A

/-- Euclidean realization of the `p4g` row. -/
def p4gRealization :
    EuclideanCocycleRealization (DihedralGroup 4) where
  basis := squareLatticeBasis
  cocycle := p4gIntegralTorusCocycle
  linear := dihedralEuclideanHom 4
  linear_injective := dihedralEuclideanHom_injective 4
  coordinate_linear A :=
    DFunLike.congr_fun dihedralFour_coordinateHom A

end

end Submission.Catalogue
