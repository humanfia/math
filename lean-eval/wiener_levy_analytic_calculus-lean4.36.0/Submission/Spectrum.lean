import Submission.Synthesis

open Set
open scoped ComplexConjugate ENNReal lp Real

namespace Submission.Wiener

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- Evaluation of a synthesized Fourier series at a circle point. -/
def evalAlgHom (x : AddCircle T) : WienerSeq →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).comp synthAlgHom

@[simp]
theorem evalAlgHom_apply (x : AddCircle T) (a : WienerSeq) :
    evalAlgHom x a = synth a x :=
  rfl

/-- Point evaluation, regarded as a character of the convolution algebra. -/
def evalCharacter (x : AddCircle T) : WeakDual.characterSpace ℂ WienerSeq :=
  WeakDual.CharacterSpace.equivAlgHom.symm (evalAlgHom x)

@[simp]
theorem evalCharacter_apply (x : AddCircle T) (a : WienerSeq) :
    evalCharacter x a = synth a x := by
  change evalAlgHom x a = _
  rfl

/-- The positive generator of the group convolution algebra. -/
def generator : WienerSeq :=
  basis 1 1

/-- The inverse of `generator`. -/
def generatorInv : WienerSeq :=
  basis (-1) 1

@[simp]
theorem generator_mul_generatorInv : generator * generatorInv = 1 := by
  change conv (basis 1 1) (basis (-1) 1) = (1 : WienerSeq)
  rw [conv_basis, one_def]
  norm_num

theorem generator_pow (n : ℕ) :
    generator ^ n = basis (n : ℤ) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      change conv (basis (n : ℤ) 1) (basis 1 1) =
        basis ((n + 1 : ℕ) : ℤ) 1
      rw [conv_basis]
      simp

theorem generatorInv_pow (n : ℕ) :
    generatorInv ^ n = basis (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      change conv (basis (-(n : ℤ)) 1) (basis (-1) 1) =
        basis (-((n + 1 : ℕ) : ℤ)) 1
      rw [conv_basis]
      have hindex : -(n : ℤ) + (-1 : ℤ) = -(Nat.succ n : ℤ) := by
        omega
      rw [hindex]
      simp

private theorem character_generator_norm
    (χ : WeakDual.characterSpace ℂ WienerSeq) :
    ‖χ generator‖ = 1 := by
  have hle : ‖χ generator‖ ≤ 1 := by
    simpa [generator] using AlgHom.norm_apply_le_self χ generator
  have hile : ‖χ generatorInv‖ ≤ 1 := by
    simpa [generatorInv] using AlgHom.norm_apply_le_self χ generatorInv
  have hmul : χ generator * χ generatorInv = 1 := by
    rw [← map_mul, generator_mul_generatorInv, map_one]
  have hnorm : ‖χ generator‖ * ‖χ generatorInv‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hge : 1 ≤ ‖χ generator‖ := by
    nlinarith [norm_nonneg (χ generator), norm_nonneg (χ generatorInv)]
  exact le_antisymm hle hge

private def characterCircle
    (χ : WeakDual.characterSpace ℂ WienerSeq) : Circle :=
  ⟨χ generator,
    mem_sphere_zero_iff_norm.mpr (character_generator_norm χ)⟩

/-- The point of the additive circle represented by a character's value on
the convolution generator. -/
def characterPoint (χ : WeakDual.characterSpace ℂ WienerSeq) : AddCircle T :=
  (AddCircle.homeomorphCircle (ne_of_gt (Fact.out : 0 < T))).symm
    (characterCircle χ)

theorem fourier_one_characterPoint
    (χ : WeakDual.characterSpace ℂ WienerSeq) :
    fourier 1 (characterPoint (T := T) χ) = χ generator := by
  rw [fourier_one]
  rw [← AddCircle.homeomorphCircle_apply
    (ne_of_gt (Fact.out : 0 < T))]
  change (((AddCircle.homeomorphCircle
    (ne_of_gt (Fact.out : 0 < T)))
      ((AddCircle.homeomorphCircle
        (ne_of_gt (Fact.out : 0 < T))).symm
          (characterCircle χ)) : Circle) : ℂ) = χ generator
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem character_generatorInv
    (χ : WeakDual.characterSpace ℂ WienerSeq) :
    χ generatorInv = (χ generator)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, generator_mul_generatorInv, map_one]

theorem character_basis_one
    (χ : WeakDual.characterSpace ℂ WienerSeq) (n : ℤ) :
    χ (basis n 1) = fourier n (characterPoint (T := T) χ) := by
  rw [fourier_apply, AddCircle.toCircle_zsmul]
  rw [Circle.coe_zpow]
  rw [← fourier_one, fourier_one_characterPoint]
  cases n with
  | ofNat n =>
      rw [show basis (Int.ofNat n) 1 = generator ^ n by
        exact (generator_pow n).symm, map_pow]
      simp
  | negSucc n =>
      have hb :
          basis (Int.negSucc n) 1 = generatorInv ^ (n + 1) := by
        rw [generatorInv_pow]
        congr 2
      rw [hb, map_pow, character_generatorInv]
      simp [zpow_negSucc]

theorem character_basis
    (χ : WeakDual.characterSpace ℂ WienerSeq) (n : ℤ) (z : ℂ) :
    χ (basis n z) = z * fourier n (characterPoint (T := T) χ) := by
  have hbasis : basis n z = z • basis n 1 := by
    simp [← basis_smul]
  rw [hbasis]
  rw [map_smul, smul_eq_mul, character_basis_one (T := T)]

/-- Every character of `ℓ¹(ℤ)` is evaluation at a unique point of the
circle.  Only existence is needed for spectral permanence. -/
theorem character_eq_eval
    (χ : WeakDual.characterSpace ℂ WienerSeq) (a : WienerSeq) :
    χ a = synth a (characterPoint (T := T) χ) := by
  have hχ : HasSum (fun n : ℤ ↦ χ (basis n (a n))) (χ a) := by
    exact (WeakDual.CharacterSpace.toCLM χ).hasSum
      (by
        simpa only [basis] using
          (lp.hasSum_single (E := fun _ : ℤ ↦ ℂ)
            (p := (1 : ℝ≥0∞)) (by norm_num) a))
  have hs : HasSum
      (fun n : ℤ ↦ a n * fourier n (characterPoint (T := T) χ))
      (synth a (characterPoint (T := T) χ)) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
      smul_eq_mul] using
      (ContinuousMap.evalCLM ℂ (characterPoint (T := T) χ)).hasSum
        (hasSum_synth (T := T) (Memℓp.summable_of_one a.2))
  apply hχ.unique
  convert hs using 1
  ext n
  exact character_basis (T := T) χ n (a n)

/-- The spectrum of an absolutely summable Fourier series is precisely its
pointwise range on the circle. -/
theorem spectrum_eq_range_synth (a : WienerSeq) :
    spectrum ℂ a = range fun x : AddCircle T ↦ synth a x := by
  ext z
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨characterPoint (T := T) χ, (character_eq_eval χ a).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨evalCharacter x, evalCharacter_apply x a⟩

end

end Submission.Wiener
