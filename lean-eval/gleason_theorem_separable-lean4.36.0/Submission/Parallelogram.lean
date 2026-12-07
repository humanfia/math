import Submission.Homogeneous

open scoped InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis

/-- The defect in the quadratic functional equation. -/
noncomputable def frameDefect (f : SphereFrameFunction.{u, v} H) (x y : H) : ℝ :=
  frameQuadratic f (x + y) + frameQuadratic f (x - y) -
    2 * (frameQuadratic f x + frameQuadratic f y)

omit [TopologicalSpace.SeparableSpace H] in
theorem frameDefect_eq_zero_iff (f : SphereFrameFunction.{u, v} H) (x y : H) :
    frameDefect f x y = 0 ↔
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y) := by
  simp only [frameDefect, sub_eq_zero]

@[simp]
theorem frameDefect_zero_left (f : SphereFrameFunction.{u, v} H) (y : H) :
    frameDefect f 0 y = 0 := by
  simp [frameDefect]
  ring

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem frameDefect_zero_right (f : SphereFrameFunction.{u, v} H) (x : H) :
    frameDefect f x 0 = 0 := by
  simp [frameDefect]
  ring

theorem frameDefect_comm (f : SphereFrameFunction.{u, v} H) (x y : H) :
    frameDefect f x y = frameDefect f y x := by
  unfold frameDefect
  rw [add_comm x y, show y - x = -(x - y) by abel, frameQuadratic_neg]
  ring

theorem frameDefect_smul (f : SphereFrameFunction.{u, v} H) (c : ℂ) (x y : H) :
    frameDefect f (c • x) (c • y) = ‖c‖ ^ 2 * frameDefect f x y := by
  unfold frameDefect
  rw [← smul_add, ← smul_sub, frameQuadratic_smul, frameQuadratic_smul,
    frameQuadratic_smul, frameQuadratic_smul]
  ring

/-- A Hadamard change of variables exchanges norm imbalance with correlation and
multiplies the quadratic defect by `-2`. -/
theorem frameDefect_hadamard (f : SphereFrameFunction.{u, v} H) (x y : H) :
    frameDefect f (x + y) (x - y) = -2 * frameDefect f x y := by
  unfold frameDefect
  rw [show x + y + (x - y) = (2 : ℂ) • x by module,
    show x + y - (x - y) = (2 : ℂ) • y by module,
    frameQuadratic_smul, frameQuadratic_smul]
  norm_num
  ring

/-- Uniform quadratic growth of the defect; this is the boundedness input in the
three-dimensional frame-function argument. -/
theorem abs_frameDefect_le (f : SphereFrameFunction.{u, v} H) (x y : H) :
    |frameDefect f x y| ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hxy0 := frameQuadratic_nonneg f (x + y)
  have hxm0 := frameQuadratic_nonneg f (x - y)
  have hx0 := frameQuadratic_nonneg f x
  have hy0 := frameQuadratic_nonneg f y
  have hxy := frameQuadratic_le_norm_sq f (x + y)
  have hxm := frameQuadratic_le_norm_sq f (x - y)
  have hx := frameQuadratic_le_norm_sq f x
  have hy := frameQuadratic_le_norm_sq f y
  have hnorm := parallelogram_law_with_norm ℂ x y
  rw [abs_le]
  constructor <;> unfold frameDefect <;> nlinarith

/-- Commutativity of second quadratic differences. This algebraic cocycle identity is
independent of the frame-function regularity argument. -/
theorem frameDefect_cocycle (f : SphereFrameFunction.{u, v} H) (x y z : H) :
    frameDefect f (x + y) z + frameDefect f (x - y) z -
        2 * frameDefect f x z - 2 * frameDefect f y z =
      frameDefect f (x + z) y + frameDefect f (x - z) y -
        2 * frameDefect f x y - 2 * frameDefect f z y := by
  unfold frameDefect
  have h₁ : x + y - z = x - z + y := by abel
  have h₂ : x - y + z = x + z - y := by abel
  have h₃ : x - y - z = x - z - y := by abel
  have h₄ : z - y = -(y - z) := by abel
  have h₅ : x + y + z = x + z + y := by abel
  have h₆ : y + z = z + y := by abel
  rw [h₁, h₂, h₃, h₄, h₅, h₆, frameQuadratic_neg]
  ring

/-- The quadratic functional equation already holds when one vector is a scalar multiple
of the other. -/
theorem frameQuadratic_parallelogram_smul (f : SphereFrameFunction.{u, v} H)
    (c : ℂ) (x : H) :
    frameQuadratic f (x + c • x) + frameQuadratic f (x - c • x) =
      2 * (frameQuadratic f x + frameQuadratic f (c • x)) := by
  have hnorm := parallelogram_law_with_norm ℂ (1 : ℂ) c
  rw [show x + c • x = (1 + c) • x by module,
    show x - c • x = (1 - c) • x by module,
    frameQuadratic_smul, frameQuadratic_smul, frameQuadratic_smul]
  norm_num at hnorm
  calc
    ‖1 + c‖ ^ 2 * frameQuadratic f x + ‖1 - c‖ ^ 2 * frameQuadratic f x =
        (‖1 + c‖ ^ 2 + ‖1 - c‖ ^ 2) * frameQuadratic f x := by ring
    _ = (2 * (1 + ‖c‖ ^ 2)) * frameQuadratic f x := by rw [hnorm]
    _ = 2 * (frameQuadratic f x + ‖c‖ ^ 2 * frameQuadratic f x) := by ring

theorem frameDefect_smul_right_eq_zero (f : SphereFrameFunction.{u, v} H)
    (c : ℂ) (x : H) : frameDefect f x (c • x) = 0 :=
  (frameDefect_eq_zero_iff f x (c • x)).2 (frameQuadratic_parallelogram_smul f c x)

theorem frameDefect_smul_left_eq_zero (f : SphereFrameFunction.{u, v} H)
    (c : ℂ) (x : H) : frameDefect f (c • x) x = 0 := by
  rw [frameDefect_comm]
  exact frameDefect_smul_right_eq_zero f c x

/-- On an orthonormal coordinate plane, exchanging the two real rotation coefficients
negates the quadratic defect. -/
theorem frameDefect_rotation_coeff_swap {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    frameDefect f ((a : ℂ) • b i) ((d : ℂ) • b j) +
        frameDefect f ((d : ℂ) • b i) ((a : ℂ) • b j) = 0 := by
  have h₁ := frameQuadratic_planeRotation_pair f b i j hij a d had
  have had' : a ^ 2 + (-d) ^ 2 = 1 := by nlinarith
  have h₂ := frameQuadratic_planeRotation_pair f b i j hij a (-d) had'
  have hneg :
      frameQuadratic f ((d : ℂ) • b i - (a : ℂ) • b j) =
        frameQuadratic f ((-(d : ℂ)) • b i + (a : ℂ) • b j) := by
    rw [show (d : ℂ) • b i - (a : ℂ) • b j =
      -((-(d : ℂ)) • b i + (a : ℂ) • b j) by module, frameQuadratic_neg]
  have hsub :
      frameQuadratic f ((a : ℂ) • b i - (d : ℂ) • b j) =
        frameQuadratic f ((a : ℂ) • b i + -((d : ℂ) • b j)) := by
    congr 1
    abel
  unfold frameDefect
  rw [frameQuadratic_smul, frameQuadratic_smul,
    frameQuadratic_smul, frameQuadratic_smul, hneg, hsub]
  norm_num at h₁ h₂ ⊢
  linear_combination h₁ + h₂ +
    (-2) * (frameQuadratic f (b i) + frameQuadratic f (b j)) * had

/-- The coefficient-swap identity without a normalization hypothesis. -/
theorem frameDefect_rotation_coeff_swap' {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) (a d : ℝ) :
    frameDefect f ((a : ℂ) • b i) ((d : ℂ) • b j) +
        frameDefect f ((d : ℂ) • b i) ((a : ℂ) • b j) = 0 := by
  by_cases hz : a ^ 2 + d ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    simp [ha, hd]
  · let r : ℝ := Real.sqrt (a ^ 2 + d ^ 2)
    have hspos : 0 < a ^ 2 + d ^ 2 := lt_of_le_of_ne
      (add_nonneg (sq_nonneg a) (sq_nonneg d)) (Ne.symm hz)
    have hrpos : 0 < r := Real.sqrt_pos.2 hspos
    have hrne : r ≠ 0 := ne_of_gt hrpos
    have hrsq : r ^ 2 = a ^ 2 + d ^ 2 := by
      exact Real.sq_sqrt (le_of_lt hspos)
    have had : (a / r) ^ 2 + (d / r) ^ 2 = 1 := by
      field_simp
      nlinarith
    have h := frameDefect_rotation_coeff_swap f b i j hij (a / r) (d / r) had
    have h₁ := frameDefect_smul f (r : ℂ)
      (((a / r : ℝ) : ℂ) • b i) (((d / r : ℝ) : ℂ) • b j)
    have h₂ := frameDefect_smul f (r : ℂ)
      (((d / r : ℝ) : ℂ) • b i) (((a / r : ℝ) : ℂ) • b j)
    have hra (t : ℝ) :
        (r : ℂ) • (((t / r : ℝ) : ℂ) • b i) = (t : ℂ) • b i := by
      rw [smul_smul]
      congr 1
      push_cast
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ (t : ℂ) (Complex.ofReal_ne_zero.mpr hrne)
    have hrb (t : ℝ) :
        (r : ℂ) • (((t / r : ℝ) : ℂ) • b j) = (t : ℂ) • b j := by
      rw [smul_smul]
      congr 1
      push_cast
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ (t : ℂ) (Complex.ofReal_ne_zero.mpr hrne)
    rw [hra, hrb] at h₁ h₂
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos] at h₁ h₂
    nlinarith

/-- Complex coefficient swapping. The conjugates are the coefficients in the
orthogonal companion column of a two-by-two unitary matrix. -/
theorem frameDefect_rotation_complex_coeff_swap' {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) (a d : ℂ) :
    frameDefect f (a • b i) (d • b j) +
        frameDefect f ((starRingEnd ℂ d) • b i)
          ((starRingEnd ℂ a) • b j) = 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hd : d = 0
  · subst d
    simp
  let pa : ℂ := scalarPhase a ha
  let pd : ℂ := scalarPhase d hd
  have hpa : ‖pa‖ = 1 := norm_scalarPhase a ha
  have hpd : ‖pd‖ = 1 := norm_scalarPhase d hd
  let b₁ : HilbertBasis ι ℂ H := phaseHilbertBasis b i pa hpa
  let b₂ : HilbertBasis ι ℂ H := phaseHilbertBasis b₁ j pd hpd
  have hb₁i : b₁ i = pa • b i := by
    simp [b₁, phaseFamily]
  have hb₁j : b₁ j = b j := by
    simp [b₁, phaseFamily, Ne.symm hij]
  have hb₂i : b₂ i = pa • b i := by
    simp [b₂, phaseFamily, hij, hb₁i]
  have hb₂j : b₂ j = pd • b j := by
    simp [b₂, phaseFamily, hb₁j]
  have hswap := frameDefect_rotation_coeff_swap' f b₂ i j hij ‖a‖ ‖d‖
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnormd : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hnormaC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorma
  have hnormdC : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormd
  have ha_phase : (‖a‖ : ℂ) * pa = a := by
    change (‖a‖ : ℂ) * (a * (‖a‖ : ℂ)⁻¹) = a
    calc
      _ = a * ((‖a‖ : ℂ) * (‖a‖ : ℂ)⁻¹) := by ring
      _ = a := by rw [mul_inv_cancel₀ hnormaC, mul_one]
  have hd_phase : (‖d‖ : ℂ) * pd = d := by
    change (‖d‖ : ℂ) * (d * (‖d‖ : ℂ)⁻¹) = d
    calc
      _ = d * ((‖d‖ : ℂ) * (‖d‖ : ℂ)⁻¹) := by ring
      _ = d := by rw [mul_inv_cancel₀ hnormdC, mul_one]
  have hlefta : (‖a‖ : ℂ) • b₂ i = a • b i := by
    rw [hb₂i, smul_smul, ha_phase]
  have hleftd : (‖d‖ : ℂ) • b₂ j = d • b j := by
    rw [hb₂j, smul_smul, hd_phase]
  let c : ℂ := (starRingEnd ℂ pa) * (starRingEnd ℂ pd)
  have hc : ‖c‖ = 1 := by simp [c, hpa, hpd]
  have hpa_star : (starRingEnd ℂ pa) * pa = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hpa]
    norm_num
  have hpd_star : (starRingEnd ℂ pd) * pd = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hpd]
    norm_num
  have ha_conj_phase :
      (‖a‖ : ℂ) * (starRingEnd ℂ pa) = starRingEnd ℂ a := by
    have h := congrArg (starRingEnd ℂ) ha_phase
    simpa [map_mul, mul_comm] using h
  have hd_conj_phase :
      (‖d‖ : ℂ) * (starRingEnd ℂ pd) = starRingEnd ℂ d := by
    have h := congrArg (starRingEnd ℂ) hd_phase
    simpa [map_mul, mul_comm] using h
  have hrighta :
      c • ((‖d‖ : ℂ) • b₂ i) = (starRingEnd ℂ d) • b i := by
    rw [hb₂i, smul_smul, smul_smul]
    congr 1
    calc
      (c * (‖d‖ : ℂ)) * pa =
          ((‖d‖ : ℂ) * (starRingEnd ℂ pd)) *
            ((starRingEnd ℂ pa) * pa) := by
        simp only [c]
        ring
      _ = starRingEnd ℂ d := by rw [hpa_star, mul_one, hd_conj_phase]
  have hrightd :
      c • ((‖a‖ : ℂ) • b₂ j) = (starRingEnd ℂ a) • b j := by
    rw [hb₂j, smul_smul, smul_smul]
    congr 1
    calc
      (c * (‖a‖ : ℂ)) * pd =
          ((‖a‖ : ℂ) * (starRingEnd ℂ pa)) *
            ((starRingEnd ℂ pd) * pd) := by
        simp only [c]
        ring
      _ = starRingEnd ℂ a := by rw [hpd_star, mul_one, ha_conj_phase]
  have hscale := frameDefect_smul f c
    ((‖d‖ : ℂ) • b₂ i) ((‖a‖ : ℂ) • b₂ j)
  rw [hrighta, hrightd, hc, one_pow, one_mul] at hscale
  rw [hlefta, hleftd, ← hscale] at hswap
  exact hswap

theorem frameDefect_orthonormalTriple_coeff_swap
    (f : SphereFrameFunction.{u, v} H) (p : Fin 3 → H) (hp : Orthonormal ℂ p)
    (i j : Fin 3) (hij : i ≠ j) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    frameDefect f ((a : ℂ) • p i) ((d : ℂ) • p j) +
        frameDefect f ((d : ℂ) • p i) ((a : ℂ) • p j) = 0 := by
  let b : HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H := hilbertBasisWithTriple p
  let i' : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp i
  let j' : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp j
  have hbi : b i' = p i := by
    change hilbertBasisWithTriple p (tripleIndex p hp i) = p i
    exact hilbertBasisWithTriple_tripleIndex p hp i
  have hbj : b j' = p j := by
    change hilbertBasisWithTriple p (tripleIndex p hp j) = p j
    exact hilbertBasisWithTriple_tripleIndex p hp j
  have hne : i' ≠ j' := by
    intro h
    have hpij : p i = p j := by rw [← hbi, ← hbj, h]
    have horth := hp.2 hij
    change inner ℂ (p i) (p j) = 0 at horth
    rw [hpij, inner_self_eq_norm_sq_to_K, hp.1 j] at horth
    norm_num at horth
  simpa only [hbi, hbj] using
    frameDefect_rotation_coeff_swap f b i' j' hne a d had

/-- Hence only linearly independent pairs remain in the global parallelogram problem. -/
theorem frameQuadratic_parallelogram_of_not_linearIndependent
    (f : SphereFrameFunction.{u, v} H) (x y : H)
    (hxy : ¬ LinearIndependent ℂ ![x, y]) :
    frameQuadratic f (x + y) + frameQuadratic f (x - y) =
      2 * (frameQuadratic f x + frameQuadratic f y) := by
  by_cases hx : x = 0
  · subst x
    exact (frameDefect_eq_zero_iff f 0 y).1 (frameDefect_zero_left f y)
  rw [LinearIndependent.pair_iff' hx] at hxy
  push Not at hxy
  obtain ⟨c, rfl⟩ := hxy
  exact frameQuadratic_parallelogram_smul f c x

end Submission.Helpers
