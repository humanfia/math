import Submission.Basic

open scoped ENNReal lp

namespace Submission.Wiener

noncomputable section

/-- Absolutely summable complex sequences, equipped below with convolution. -/
abbrev WienerSeq := ℓ¹(ℤ, ℂ)

/-- The elementary sequence supported at one integer. -/
def basis (n : ℤ) (z : ℂ) : WienerSeq :=
  lp.single 1 n z

@[simp]
theorem basis_apply (n : ℤ) (z : ℂ) (k : ℤ) :
    basis n z k = if n = k then z else 0 := by
  rw [basis, lp.single_apply, Pi.single_apply]
  by_cases h : n = k
  · subst k
    simp
  · simp [h, Ne.symm h]

@[simp]
theorem basis_zero (n : ℤ) : basis n 0 = 0 := by
  simp [basis]

@[simp]
theorem basis_add (n : ℤ) (z w : ℂ) :
    basis n (z + w) = basis n z + basis n w := by
  simp [basis]

@[simp]
theorem basis_smul (c : ℂ) (n : ℤ) (z : ℂ) :
    basis n (c * z) = c • basis n z := by
  simpa only [basis, smul_eq_mul] using
    lp.single_smul (𝕜 := ℂ) (E := fun _ : ℤ ↦ ℂ) 1 n c z

@[simp]
theorem norm_basis (n : ℤ) (z : ℂ) : ‖basis n z‖ = ‖z‖ := by
  exact lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num) n z

theorem summable_norm (a : WienerSeq) : Summable fun n ↦ ‖a n‖ :=
  (Memℓp.summable_of_one a.2).norm

theorem norm_eq_tsum_norm (a : WienerSeq) : ‖a‖ = ∑' n, ‖a n‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) a

/-- Convolution, written as an unconditional double series of elementary
sequences.  This presentation makes convergence in `ℓ¹` immediate. -/
def conv (a b : WienerSeq) : WienerSeq :=
  ∑' mn : ℤ × ℤ, basis (mn.1 + mn.2) (a mn.1 * b mn.2)

theorem summable_norm_conv_terms (a b : WienerSeq) :
    Summable fun mn : ℤ × ℤ ↦
      ‖basis (mn.1 + mn.2) (a mn.1 * b mn.2)‖ := by
  simpa only [norm_basis, norm_mul] using
    (summable_norm a).mul_of_nonneg (summable_norm b)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

theorem summable_conv_terms (a b : WienerSeq) :
    Summable fun mn : ℤ × ℤ ↦ basis (mn.1 + mn.2) (a mn.1 * b mn.2) := by
  exact (summable_norm_conv_terms a b).of_norm

theorem norm_conv_le (a b : WienerSeq) : ‖conv a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc
    ‖conv a b‖ ≤ ∑' mn : ℤ × ℤ,
        ‖basis (mn.1 + mn.2) (a mn.1 * b mn.2)‖ :=
      norm_tsum_le_tsum_norm (summable_norm_conv_terms a b)
    _ = ∑' mn : ℤ × ℤ, ‖a mn.1‖ * ‖b mn.2‖ := by
      apply tsum_congr
      intro mn
      simp only [norm_basis, norm_mul]
    _ = (∑' m, ‖a m‖) * ∑' n, ‖b n‖ := by
      symm
      exact (summable_norm a).tsum_mul_tsum (summable_norm b)
        ((summable_norm a).mul_of_nonneg (summable_norm b)
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    _ = ‖a‖ * ‖b‖ := by rw [norm_eq_tsum_norm, norm_eq_tsum_norm]

theorem conv_add_left (a a' b : WienerSeq) :
    conv (a + a') b = conv a b + conv a' b := by
  rw [conv, conv, conv, ← (summable_conv_terms a b).tsum_add
    (summable_conv_terms a' b)]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [lp.coeFn_add, Pi.add_apply, add_mul, basis_add]

theorem conv_add_right (a b b' : WienerSeq) :
    conv a (b + b') = conv a b + conv a b' := by
  rw [conv, conv, conv, ← (summable_conv_terms a b).tsum_add
    (summable_conv_terms a b')]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [lp.coeFn_add, Pi.add_apply, mul_add, basis_add]

theorem conv_smul_left (c : ℂ) (a b : WienerSeq) :
    conv (c • a) b = c • conv a b := by
  rw [conv, conv, ← Summable.tsum_const_smul c (summable_conv_terms a b)]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, basis_smul]

theorem conv_smul_right (c : ℂ) (a b : WienerSeq) :
    conv a (c • b) = c • conv a b := by
  rw [conv, conv, ← Summable.tsum_const_smul c (summable_conv_terms a b)]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, basis_smul]

/-- Convolution as a bilinear map. -/
def convLinear : WienerSeq →ₗ[ℂ] WienerSeq →ₗ[ℂ] WienerSeq where
  toFun a :=
    { toFun := conv a
      map_add' := conv_add_right a
      map_smul' := fun c b ↦ conv_smul_right c a b }
  map_add' a a' := by
    apply LinearMap.ext
    intro b
    exact conv_add_left a a' b
  map_smul' c a := by
    apply LinearMap.ext
    intro b
    exact conv_smul_left c a b

/-- Convolution is a bounded bilinear map of norm at most one. -/
def convCLM : WienerSeq →L[ℂ] WienerSeq →L[ℂ] WienerSeq :=
  convLinear.mkContinuous₂ 1 fun a b ↦ by
    change ‖conv a b‖ ≤ 1 * ‖a‖ * ‖b‖
    simpa only [one_mul] using norm_conv_le a b

@[simp]
theorem convCLM_apply (a b : WienerSeq) : convCLM a b = conv a b :=
  rfl

theorem conv_basis (m n : ℤ) (z w : ℂ) :
    conv (basis m z) (basis n w) = basis (m + n) (z * w) := by
  rw [conv, tsum_eq_single (m, n)]
  · simp
  · rintro ⟨i, j⟩ hij
    by_cases hi : i = m
    · subst i
      have hj : j ≠ n := by
        intro h
        exact hij (Prod.ext rfl h)
      simp [Ne.symm hj]
    · simp [Ne.symm hi]

theorem conv_comm (a b : WienerSeq) : conv a b = conv b a := by
  rw [conv, conv, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [add_comm, mul_comm]

private theorem conv_assoc (a b c : WienerSeq) :
    conv (conv a b) c = conv a (conv b c) := by
  let leftA : WienerSeq →L[ℂ] WienerSeq :=
    (convCLM.flip c).comp (convCLM.flip b)
  let rightA : WienerSeq →L[ℂ] WienerSeq :=
    convCLM.flip (conv b c)
  have hA : leftA = rightA := lp.ext_continuousLinearMap
      (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun i ↦ by
    apply ContinuousLinearMap.ext
    intro z
    let ai := basis i z
    let leftB : WienerSeq →L[ℂ] WienerSeq :=
      (convCLM.flip c).comp (convCLM ai)
    let rightB : WienerSeq →L[ℂ] WienerSeq :=
      (convCLM ai).comp (convCLM.flip c)
    have hB : leftB = rightB := lp.ext_continuousLinearMap
        (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun j ↦ by
      apply ContinuousLinearMap.ext
      intro w
      let bj := basis j w
      let leftC : WienerSeq →L[ℂ] WienerSeq := convCLM (conv ai bj)
      let rightC : WienerSeq →L[ℂ] WienerSeq := (convCLM ai).comp (convCLM bj)
      have hC : leftC = rightC := lp.ext_continuousLinearMap
          (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun k ↦ by
        apply ContinuousLinearMap.ext
        intro v
        change conv (conv (basis i z) (basis j w)) (basis k v) =
          conv (basis i z) (conv (basis j w) (basis k v))
        rw [conv_basis, conv_basis, conv_basis, conv_basis, add_assoc, mul_assoc]
      exact DFunLike.congr_fun hC c
    exact DFunLike.congr_fun hB b
  exact DFunLike.congr_fun hA a

noncomputable instance instMulWienerSeq : Mul WienerSeq :=
  ⟨conv⟩

@[simp]
theorem mul_def (a b : WienerSeq) : a * b = conv a b :=
  rfl

@[simp]
theorem basis_mul_basis (m n : ℤ) (z w : ℂ) :
    basis m z * basis n w = basis (m + n) (z * w) :=
  conv_basis m n z w

noncomputable instance instNonUnitalCommRingWienerSeq :
    NonUnitalCommRing WienerSeq where
  mul_assoc := conv_assoc
  zero_mul a := by
    change conv 0 a = 0
    simpa using conv_smul_left (0 : ℂ) (0 : WienerSeq) a
  mul_zero a := by
    change conv a 0 = 0
    simpa using conv_smul_right (0 : ℂ) a (0 : WienerSeq)
  left_distrib := conv_add_right
  right_distrib := conv_add_left
  mul_comm := conv_comm

/-- The convolution identity. -/
def convOne : WienerSeq :=
  basis 0 1

private theorem conv_one_left (a : WienerSeq) : conv convOne a = a := by
  let left : WienerSeq →L[ℂ] WienerSeq := convCLM convOne
  let right : WienerSeq →L[ℂ] WienerSeq := ContinuousLinearMap.id ℂ WienerSeq
  have h : left = right := lp.ext_continuousLinearMap
      (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun n ↦ by
    apply ContinuousLinearMap.ext
    intro z
    change conv (basis 0 1) (basis n z) = basis n z
    rw [conv_basis]
    simp
  exact DFunLike.congr_fun h a

noncomputable instance instOneWienerSeq : One WienerSeq :=
  ⟨convOne⟩

@[simp]
theorem one_def : (1 : WienerSeq) = basis 0 1 :=
  rfl

noncomputable instance instCommRingWienerSeq : CommRing WienerSeq where
  one_mul a := by
    change conv convOne a = a
    exact conv_one_left a
  mul_one a := by
    change conv a convOne = a
    rw [conv_comm, conv_one_left]

noncomputable instance instNormedCommRingWienerSeq : NormedCommRing WienerSeq where
  norm_mul_le := norm_conv_le
  dist_eq := dist_eq_norm_neg_add

noncomputable instance instNormOneClassWienerSeq : NormOneClass WienerSeq where
  norm_one := by simp

noncomputable instance instAlgebraWienerSeq : Algebra ℂ WienerSeq where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : WienerSeq)
      map_one' := one_smul ℂ (1 : WienerSeq)
      map_mul' c d := by
        change (c * d) • convOne = conv (c • convOne) (d • convOne)
        rw [conv_smul_left, conv_smul_right, conv_one_left, smul_smul]
      map_zero' := zero_smul ℂ (1 : WienerSeq)
      map_add' := fun c d ↦ add_smul c d (1 : WienerSeq) }
  commutes' c a := mul_comm _ _
  smul_def' c a := by
    change c • a = conv (c • convOne) a
    rw [conv_smul_left, conv_one_left]

noncomputable instance instNormedAlgebraWienerSeq : NormedAlgebra ℂ WienerSeq where
  __ := instAlgebraWienerSeq
  norm_smul_le := fun c a ↦ norm_smul_le c a

end

end Submission.Wiener
