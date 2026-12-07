import Submission.ThreeFrame

open scoped InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis

/-- The average over the four coordinate-sign choices, modulo the global sign. -/
noncomputable def signAverage3 (q : H → ℝ) (x y z : H) : ℝ :=
  (q (x + y + z) + q (x + y - z) +
    q (x - y + z) + q (x - y - z)) / 4

/-- The part of the three-coordinate sign average not accounted for by the
three coordinate axes. -/
noncomputable def signResidual3 (q : H → ℝ) (x y z : H) : ℝ :=
  signAverage3 q x y z - q x - q y - q z

/-- Multiply three complex coordinates independently. -/
def coordinateTwist3 (s : Fin 3 → ℂ)
    (x : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ s i * x i)

theorem inner_coordinateTwist3
    (s : Fin 3 → ℂ) (hs : ∀ i, starRingEnd ℂ (s i) * s i = 1)
    (x y : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (coordinateTwist3 s x) (coordinateTwist3 s y) =
      inner ℂ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply', RCLike.inner_apply']
  simp only [coordinateTwist3, PiLp.toLp_apply, map_mul,
    starRingEnd_apply]
  calc
    star (s i) * star (x i) * (s i * y i) =
        (star (s i) * s i) * (star (x i) * y i) := by ring
    _ = star (x i) * y i := by
      rw [show star (s i) * s i = 1 by
        simpa only [starRingEnd_apply] using hs i]
      simp

/-- The sign-averaged residuals of the three vectors in a unitary coordinate
frame sum to zero. -/
theorem sum_signResidual3_orthonormalBasis {ι : Type v}
    (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    ∑ j : Fin 3,
        signResidual3 (frameQuadratic f)
          ((d j 0) • b i₀) ((d j 1) • b i₁) ((d j 2) • b i₂) = 0 := by
  classical
  let s₁ : Fin 3 → ℂ := ![1, 1, 1]
  let s₂ : Fin 3 → ℂ := ![1, 1, -1]
  let s₃ : Fin 3 → ℂ := ![1, -1, 1]
  let s₄ : Fin 3 → ℂ := ![1, -1, -1]
  have hs₁ (i : Fin 3) : starRingEnd ℂ (s₁ i) * s₁ i = 1 := by
    fin_cases i <;> norm_num [s₁]
  have hs₂ (i : Fin 3) : starRingEnd ℂ (s₂ i) * s₂ i = 1 := by
    fin_cases i <;> norm_num [s₂]
  have hs₃ (i : Fin 3) : starRingEnd ℂ (s₃ i) * s₃ i = 1 := by
    fin_cases i <;> norm_num [s₃]
  have hs₄ (i : Fin 3) : starRingEnd ℂ (s₄ i) * s₄ i = 1 := by
    fin_cases i <;> norm_num [s₄]
  have htwist (s : Fin 3 → ℂ)
      (hs : ∀ i, starRingEnd ℂ (s i) * s i = 1) :
      Orthonormal ℂ (fun j ↦ coordinateTwist3 s (d j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_coordinateTwist3 s hs]
    exact orthonormal_iff_ite.mp d.orthonormal i j
  have hsum (s : Fin 3 → ℂ)
      (hs : ∀ i, starRingEnd ℂ (s i) * s i = 1) :
      ∑ j : Fin 3, frameQuadratic f
          ((s 0 * d j 0) • b i₀ + (s 1 * d j 1) • b i₁ +
            (s 2 * d j 2) • b i₂) =
        frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
          frameQuadratic f (b i₂) := by
    have h := frameQuadratic_threeCoordinate_sum_of_orthonormal
      f b i₀ i₁ i₂ h01 h02 h12
      (fun j ↦ coordinateTwist3 s (d j)) (htwist s hs)
    simpa [threeCoordinateLinearIsometry_apply, coordinateTwist3] using h
  have h₁ :
      ∑ j, frameQuadratic f
        ((d j 0) • b i₀ + (d j 1) • b i₁ + (d j 2) • b i₂) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
    simpa [s₁] using hsum s₁ hs₁
  have h₂ :
      ∑ j, frameQuadratic f
        ((d j 0) • b i₀ + (d j 1) • b i₁ - (d j 2) • b i₂) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
    simpa [s₂, sub_eq_add_neg] using hsum s₂ hs₂
  have h₃ :
      ∑ j, frameQuadratic f
        ((d j 0) • b i₀ - (d j 1) • b i₁ + (d j 2) • b i₂) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
    simpa [s₃, sub_eq_add_neg] using hsum s₃ hs₃
  have h₄ :
      ∑ j, frameQuadratic f
        ((d j 0) • b i₀ - (d j 1) • b i₁ - (d j 2) • b i₂) =
      frameQuadratic f (b i₀) + frameQuadratic f (b i₁) +
        frameQuadratic f (b i₂) := by
    simpa [s₄, sub_eq_add_neg] using hsum s₄ hs₄
  have hrow (i : Fin 3) : ∑ j, ‖d j i‖ ^ 2 = 1 := by
    simpa only [EuclideanSpace.basisFun_inner,
      (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one i, one_pow] using
      d.sum_sq_norm_inner_left (EuclideanSpace.basisFun (Fin 3) ℂ i)
  have haxis (i : Fin 3) :
      ∑ j, frameQuadratic f
          ((d j i) • (![b i₀, b i₁, b i₂] i)) =
        frameQuadratic f (![b i₀, b i₁, b i₂] i) := by
    simp_rw [frameQuadratic_smul]
    rw [← Finset.sum_mul, hrow]
    ring
  rw [show (∑ j, signResidual3 (frameQuadratic f)
      ((d j 0) • b i₀) ((d j 1) • b i₁) ((d j 2) • b i₂)) =
      ((∑ j, frameQuadratic f
          ((d j 0) • b i₀ + (d j 1) • b i₁ + (d j 2) • b i₂)) +
        (∑ j, frameQuadratic f
          ((d j 0) • b i₀ + (d j 1) • b i₁ - (d j 2) • b i₂)) +
        (∑ j, frameQuadratic f
          ((d j 0) • b i₀ - (d j 1) • b i₁ + (d j 2) • b i₂)) +
        (∑ j, frameQuadratic f
          ((d j 0) • b i₀ - (d j 1) • b i₁ - (d j 2) • b i₂))) / 4 -
        (∑ j, frameQuadratic f ((d j 0) • b i₀)) -
        (∑ j, frameQuadratic f ((d j 1) • b i₁)) -
        (∑ j, frameQuadratic f ((d j 2) • b i₂)) by
      simp only [signResidual3, signAverage3, Finset.sum_sub_distrib]
      simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]]
  rw [h₁, h₂, h₃, h₄]
  have haxis0 := haxis 0
  have haxis1 := haxis 1
  have haxis2 := haxis 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    at haxis0 haxis1 haxis2
  rw [haxis0, haxis1, haxis2]
  ring

/-- Cyclically permute three complex coordinates. -/
def cycleCoordinates3
    (x : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![x 2, x 0, x 1]

@[simp]
theorem cycleCoordinates3_apply_zero
    (x : EuclideanSpace ℂ (Fin 3)) : cycleCoordinates3 x 0 = x 2 := by
  simp [cycleCoordinates3]

@[simp]
theorem cycleCoordinates3_apply_one
    (x : EuclideanSpace ℂ (Fin 3)) : cycleCoordinates3 x 1 = x 0 := by
  simp [cycleCoordinates3]

@[simp]
theorem cycleCoordinates3_apply_two
    (x : EuclideanSpace ℂ (Fin 3)) : cycleCoordinates3 x 2 = x 1 := by
  simp [cycleCoordinates3]

theorem inner_cycleCoordinates3
    (x y : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (cycleCoordinates3 x) (cycleCoordinates3 y) = inner ℂ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [cycleCoordinates3, Fin.sum_univ_succ]
  ring

theorem orthonormal_cycleCoordinates3
    (d : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    Orthonormal ℂ (fun j ↦ cycleCoordinates3 (d j)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_cycleCoordinates3]
  exact orthonormal_iff_ite.mp d.orthonormal i j

theorem sum_signResidual3_orthonormal {ι : Type v}
    (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i₀ i₁ i₂ : ι)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (d : Fin 3 → EuclideanSpace ℂ (Fin 3)) (hd : Orthonormal ℂ d) :
    ∑ j : Fin 3,
        signResidual3 (frameQuadratic f)
          ((d j 0) • b i₀) ((d j 1) • b i₁) ((d j 2) • b i₂) = 0 := by
  classical
  have hcard :
      Fintype.card (Fin 3) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  let d₀ : Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    basisOfOrthonormalOfCardEqFinrank hd hcard
  have hd₀ : (d₀ : Fin 3 → EuclideanSpace ℂ (Fin 3)) = d :=
    coe_basisOfOrthonormalOfCardEqFinrank hd hcard
  let d' : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    d₀.toOrthonormalBasis (by simpa [hd₀] using hd)
  have hd' : (d' : Fin 3 → EuclideanSpace ℂ (Fin 3)) = d := by
    dsimp only [d']
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact hd₀
  simpa only [hd'] using
    sum_signResidual3_orthonormalBasis f b i₀ i₁ i₂ h01 h02 h12 d'

/-
The earlier right-cone edge experiment is retained here only as inactive
development history.  The completed proof in `Submission.Bridge` instead uses
the balanced three-edge cocycle directly.

/-- A probability vector with its first coordinate equal to one half. -/
noncomputable def rightConeWeights₁ (t : ℝ) : Fin 3 → ℝ :=
  ![(1 : ℝ) / 2, t / 2, (1 - t) / 2]

/-- A probability vector with its second coordinate equal to one half. -/
noncomputable def rightConeWeights₂ (t : ℝ) : Fin 3 → ℝ :=
  ![t / 2, (1 : ℝ) / 2, (1 - t) / 2]

/-- A probability vector with its third coordinate equal to one half. -/
noncomputable def rightConeWeights₃ (t : ℝ) : Fin 3 → ℝ :=
  ![t / 2, (1 - t) / 2, (1 : ℝ) / 2]

/-- The coordinate identity underlying the four-ray probability trade. -/
theorem rightConeWeights_trade (a b : ℝ) :
    rightConeWeights₁ a + rightConeWeights₂ b =
      rightConeWeights₂ (a + b) + rightConeWeights₃ (1 - a) := by
  funext i
  fin_cases i <;>
    simp [rightConeWeights₁, rightConeWeights₂, rightConeWeights₃] <;> ring

/-- The normalized defect on an edge of an orthonormal coordinate simplex.
The parameter is the squared coefficient on the first coordinate. -/
noncomputable def frameEdge {ι : Type v} (f : SphereFrameFunction.{u, v} H)
    (b : HilbertBasis ι ℂ H) (i j : ι) (t : ℝ) : ℝ :=
  frameDefect f ((Real.sqrt t : ℂ) • b i)
    ((Real.sqrt (1 - t) : ℂ) • b j) / 2

theorem frameEdge_add_one_sub {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frameEdge f b i j t + frameEdge f b i j (1 - t) = 0 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
  have hsq1 : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt ht1
  have hnorm : (Real.sqrt t) ^ 2 + (Real.sqrt (1 - t)) ^ 2 = 1 := by
    linarith
  have hswap := frameDefect_rotation_coeff_swap f b i j hij
    (Real.sqrt t) (Real.sqrt (1 - t)) hnorm
  rw [frameEdge, frameEdge, show 1 - (1 - t) = t by ring]
  linarith

@[simp]
theorem frameEdge_zero {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) : frameEdge f b i j 0 = 0 := by
  simp [frameEdge]

@[simp]
omit [TopologicalSpace.SeparableSpace H] in
theorem frameEdge_one {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) : frameEdge f b i j 1 = 0 := by
  simp [frameEdge]

theorem frameEdge_half {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) : frameEdge f b i j (1 / 2 : ℝ) = 0 := by
  have h := frameEdge_add_one_sub f b i j hij
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  norm_num at h
  linarith

theorem frameEdge_reverse {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (t : ℝ) :
    frameEdge f b j i t = frameEdge f b i j (1 - t) := by
  rw [frameEdge, frameEdge, frameDefect_comm,
    show 1 - (1 - t) = t by ring]

theorem frameEdge_reverse_eq_neg {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frameEdge f b j i t = -frameEdge f b i j t := by
  rw [frameEdge_reverse]
  have h := frameEdge_add_one_sub f b i j hij ht
  linarith

theorem abs_frameEdge_le_one {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |frameEdge f b i j t| ≤ 1 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hi : ‖(Real.sqrt t : ℂ) • b i‖ ^ 2 = t := by
    rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht0]
  have hj : ‖(Real.sqrt (1 - t) : ℂ) • b j‖ ^ 2 = 1 - t := by
    rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht1]
  have hbound := abs_frameDefect_le f
    ((Real.sqrt t : ℂ) • b i) ((Real.sqrt (1 - t) : ℂ) • b j)
  rw [hi, hj] at hbound
  rw [frameEdge, abs_div]
  norm_num
  linarith

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem signResidual3_zero_right (q : H → ℝ) (hzero : q 0 = 0) (x y : H) :
    signResidual3 q x y 0 =
      (q (x + y) + q (x - y) - 2 * (q x + q y)) / 2 := by
  rw [signResidual3, signAverage3, hzero]
  simp only [add_zero, sub_zero]
  ring

-/

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem signResidual3_swap_first_two (q : H → ℝ)
    (heven : ∀ w, q (-w) = q w) (x y z : H) :
    signResidual3 q x y z = signResidual3 q y x z := by
  rw [signResidual3, signResidual3, signAverage3, signAverage3,
    show y + x + z = x + y + z by abel,
    show y + x - z = x + y - z by abel]
  have h₁ : q (y - x + z) = q (x - y - z) := by
    rw [show y - x + z = -(x - y - z) by abel, heven]
  have h₂ : q (y - x - z) = q (x - y + z) := by
    rw [show y - x - z = -(x - y + z) by abel, heven]
  rw [h₁, h₂]
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem signResidual3_swap_last_two (q : H → ℝ) (x y z : H) :
    signResidual3 q x y z = signResidual3 q x z y := by
  rw [signResidual3, signResidual3, signAverage3, signAverage3,
    show x + z + y = x + y + z by abel,
    show x + z - y = x - y + z by abel,
    show x - z + y = x + y - z by abel,
    show x - z - y = x - y - z by abel]
  ring

/-
The two-rotation and amplification route below was superseded by the
phase-aware balanced-basis argument.  None of these declarations is imported
by the active proof.

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem signResidual3_swap_first_last (q : H → ℝ)
    (heven : ∀ w, q (-w) = q w) (x y z : H) :
    signResidual3 q x y z = signResidual3 q z y x := by
  calc
    signResidual3 q x y z = signResidual3 q y x z :=
      signResidual3_swap_first_two q heven x y z
    _ = signResidual3 q y z x := signResidual3_swap_last_two q y x z
    _ = signResidual3 q z y x :=
      signResidual3_swap_first_two q heven y z x

theorem signResidual3_frameQuadratic_smul
    (f : SphereFrameFunction.{u, v} H) (c : ℂ) (x y z : H) :
    signResidual3 (frameQuadratic f) (c • x) (c • y) (c • z) =
      ‖c‖ ^ 2 * signResidual3 (frameQuadratic f) x y z := by
  rw [signResidual3, signResidual3, signAverage3, signAverage3,
    show c • x + c • y + c • z = c • (x + y + z) by module,
    show c • x + c • y - c • z = c • (x + y - z) by module,
    show c • x - c • y + c • z = c • (x - y + z) by module,
    show c • x - c • y - c • z = c • (x - y - z) by module]
  simp only [frameQuadratic_smul]
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The three-coordinate residual is the symmetrized second difference in
either order. This is the algebraic bridge between the scalar residual and
the defect cocycle. -/
theorem signResidual3_eq_defects (q : H → ℝ) (x y z : H) :
    4 * signResidual3 q x y z =
      (q (x + y + z) + q (x + y - z) - 2 * (q (x + y) + q z)) +
      (q (x - y + z) + q (x - y - z) - 2 * (q (x - y) + q z)) +
      2 * (q (x + y) + q (x - y) - 2 * (q x + q y)) := by
  rw [signResidual3, signAverage3]
  ring

theorem signResidual3_frameQuadratic_eq_frameDefects
    (f : SphereFrameFunction.{u, v} H) (x y z : H) :
    4 * signResidual3 (frameQuadratic f) x y z =
      frameDefect f (x + y) z + frameDefect f (x - y) z +
        2 * frameDefect f x y := by
  rw [signResidual3_eq_defects]
  rfl

theorem abs_signResidual3_frameQuadratic_le_of_orthogonal
    (f : SphereFrameFunction.{u, v} H) {x y z : H}
    (hxy : inner ℂ x y = 0) (hxz : inner ℂ x z = 0)
    (hyz : inner ℂ y z = 0) :
    |signResidual3 (frameQuadratic f) x y z| ≤
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have hxyz₁ :
      ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc
      ‖x + y + z‖ ^ 2 =
          ‖x + y‖ ^ 2 + 2 * RCLike.re (inner ℂ (x + y) z) + ‖z‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) (x + y) z
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), inner_add_left, hxy, hxz, hyz]
        norm_num
  have hxyz₂ :
      ‖x + y - z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc
      ‖x + y - z‖ ^ 2 =
          ‖x + y‖ ^ 2 - 2 * RCLike.re (inner ℂ (x + y) z) + ‖z‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) (x + y) z
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), inner_add_left, hxy, hxz, hyz]
        norm_num
  have hxyz₃ :
      ‖x - y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc
      ‖x - y + z‖ ^ 2 =
          ‖x - y‖ ^ 2 + 2 * RCLike.re (inner ℂ (x - y) z) + ‖z‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) (x - y) z
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), inner_sub_left, hxy, hxz, hyz]
        norm_num
  have hxyz₄ :
      ‖x - y - z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    calc
      ‖x - y - z‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * RCLike.re (inner ℂ (x - y) z) + ‖z‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) (x - y) z
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), inner_sub_left, hxy, hxz, hyz]
        norm_num
  have havg_nonneg : 0 ≤ signAverage3 (frameQuadratic f) x y z := by
    rw [signAverage3]
    positivity [frameQuadratic_nonneg f]
  have havg_le : signAverage3 (frameQuadratic f) x y z ≤
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [signAverage3]
    nlinarith [frameQuadratic_le_norm_sq f (x + y + z),
      frameQuadratic_le_norm_sq f (x + y - z),
      frameQuadratic_le_norm_sq f (x - y + z),
      frameQuadratic_le_norm_sq f (x - y - z)]
  have haxes_nonneg : 0 ≤ frameQuadratic f x + frameQuadratic f y +
      frameQuadratic f z := by
    positivity [frameQuadratic_nonneg f]
  have haxes_le : frameQuadratic f x + frameQuadratic f y +
      frameQuadratic f z ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    linarith [frameQuadratic_le_norm_sq f x,
      frameQuadratic_le_norm_sq f y, frameQuadratic_le_norm_sq f z]
  rw [signResidual3, abs_le]
  constructor <;> linarith

theorem frameQuadratic_twoPlaneRotations_triple {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a d c s : ℝ) (had : a ^ 2 + d ^ 2 = 1)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    frameQuadratic f
          ((c : ℂ) • ((a : ℂ) • b i + (d : ℂ) • b j) + (s : ℂ) • b k) +
        frameQuadratic f ((-(d : ℂ)) • b i + (a : ℂ) • b j) +
        frameQuadratic f
          ((-(s : ℂ)) • ((a : ℂ) • b i + (d : ℂ) • b j) + (c : ℂ) • b k) =
      frameQuadratic f (b i) + frameQuadratic f (b j) +
        frameQuadratic f (b k) := by
  let b₁ : HilbertBasis ι ℂ H :=
    planeRotationHilbertBasis b i j hij a d had
  have h₁ := frameQuadratic_planeRotation_pair f b i j hij a d had
  have h₂ := frameQuadratic_planeRotation_pair f b₁ i k hik c s hcs
  have hb₁i :
      b₁ i = (a : ℂ) • b i + (d : ℂ) • b j := by
    simp [b₁, planeRotationFamily, hij]
  have hb₁k : b₁ k = b k := by
    simp [b₁, planeRotationFamily, Ne.symm hik, Ne.symm hjk]
  rw [hb₁i, hb₁k] at h₂
  linarith

/-- Averaging the four coordinate-sign choices in two successive real plane
rotations gives the scalar three-coordinate frame equation. -/
theorem signResidual3_twoPlaneRotations {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a d c s : ℝ) (had : a ^ 2 + d ^ 2 = 1)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    signResidual3 (frameQuadratic f)
          (((c * a : ℝ) : ℂ) • b i)
          (((c * d : ℝ) : ℂ) • b j)
          ((s : ℂ) • b k) +
        signResidual3 (frameQuadratic f)
          (((s * a : ℝ) : ℂ) • b i)
          (((s * d : ℝ) : ℂ) • b j)
          ((c : ℂ) • b k) =
      signResidual3 (frameQuadratic f)
        ((a : ℂ) • b i) ((d : ℂ) • b j) 0 := by
  have had_neg : a ^ 2 + (-d) ^ 2 = 1 := by nlinarith
  have hcs_neg : c ^ 2 + (-s) ^ 2 = 1 := by nlinarith
  have hpp := frameQuadratic_twoPlaneRotations_triple
    f b i j k hij hik hjk a d c s had hcs
  have hmp := frameQuadratic_twoPlaneRotations_triple
    f b i j k hij hik hjk a (-d) c s had_neg hcs
  have hpm := frameQuadratic_twoPlaneRotations_triple
    f b i j k hij hik hjk a d c (-s) had hcs_neg
  have hmm := frameQuadratic_twoPlaneRotations_triple
    f b i j k hij hik hjk a (-d) c (-s) had_neg hcs_neg
  have hsum :
      signAverage3 (frameQuadratic f)
          (((c * a : ℝ) : ℂ) • b i)
          (((c * d : ℝ) : ℂ) • b j)
          ((s : ℂ) • b k) +
        signAverage3 (frameQuadratic f)
          ((d : ℂ) • b i) ((a : ℂ) • b j) 0 +
        signAverage3 (frameQuadratic f)
          (((s * a : ℝ) : ℂ) • b i)
          (((s * d : ℝ) : ℂ) • b j)
          ((c : ℂ) • b k) =
      frameQuadratic f (b i) + frameQuadratic f (b j) +
        frameQuadratic f (b k) := by
    rw [signAverage3, signAverage3, signAverage3]
    simp only [add_zero, sub_zero]
    have hi₁ :
        (c : ℂ) • ((a : ℂ) • b i + (d : ℂ) • b j) + (s : ℂ) • b k =
          (((c * a : ℝ) : ℂ) • b i) +
            (((c * d : ℝ) : ℂ) • b j) + (s : ℂ) • b k := by
      module
    have hi₂ :
        (c : ℂ) • ((a : ℂ) • b i + (-(d : ℂ)) • b j) + (s : ℂ) • b k =
          (((c * a : ℝ) : ℂ) • b i) -
            (((c * d : ℝ) : ℂ) • b j) + (s : ℂ) • b k := by
      module
    have hi₃ :
        (c : ℂ) • ((a : ℂ) • b i + (d : ℂ) • b j) + (-(s : ℂ)) • b k =
          (((c * a : ℝ) : ℂ) • b i) +
            (((c * d : ℝ) : ℂ) • b j) - (s : ℂ) • b k := by
      module
    have hi₄ :
        (c : ℂ) • ((a : ℂ) • b i + (-(d : ℂ)) • b j) + (-(s : ℂ)) • b k =
          (((c * a : ℝ) : ℂ) • b i) -
            (((c * d : ℝ) : ℂ) • b j) - (s : ℂ) • b k := by
      module
    have hk₁ :
        (-(s : ℂ)) • ((a : ℂ) • b i + (d : ℂ) • b j) + (c : ℂ) • b k =
          -((((s * a : ℝ) : ℂ) • b i) +
              (((s * d : ℝ) : ℂ) • b j) - (c : ℂ) • b k) := by
      module
    have hk₂ :
        (-(s : ℂ)) • ((a : ℂ) • b i + (-(d : ℂ)) • b j) + (c : ℂ) • b k =
          -((((s * a : ℝ) : ℂ) • b i) -
              (((s * d : ℝ) : ℂ) • b j) - (c : ℂ) • b k) := by
      module
    have hk₃ :
        (-(-(s : ℂ))) • ((a : ℂ) • b i + (d : ℂ) • b j) + (c : ℂ) • b k =
          (((s * a : ℝ) : ℂ) • b i) +
            (((s * d : ℝ) : ℂ) • b j) + (c : ℂ) • b k := by
      module
    have hk₄ :
        (-(-(s : ℂ))) • ((a : ℂ) • b i + (-(d : ℂ)) • b j) + (c : ℂ) • b k =
          (((s * a : ℝ) : ℂ) • b i) -
            (((s * d : ℝ) : ℂ) • b j) + (c : ℂ) • b k := by
      module
    have hj₁ :
        (-(d : ℂ)) • b i + (a : ℂ) • b j =
          -((d : ℂ) • b i - (a : ℂ) • b j) := by
      module
    have hj₂ :
        (-(-(d : ℂ))) • b i + (a : ℂ) • b j =
          (d : ℂ) • b i + (a : ℂ) • b j := by
      module
    push_cast at hmp hpm hmm
    rw [hi₁] at hpp
    rw [hi₂] at hmp
    rw [hi₃] at hpm
    rw [hi₄] at hmm
    rw [hk₁, frameQuadratic_neg, hj₁, frameQuadratic_neg] at hpp
    rw [hk₂, frameQuadratic_neg, hj₂] at hmp
    rw [hk₃] at hpm
    rw [hk₄, hj₁, frameQuadratic_neg] at hmm
    linarith
  have haxes :
      frameQuadratic f (((c * a : ℝ) : ℂ) • b i) +
          frameQuadratic f (((c * d : ℝ) : ℂ) • b j) +
          frameQuadratic f ((s : ℂ) • b k) +
        (frameQuadratic f ((d : ℂ) • b i) +
          frameQuadratic f ((a : ℂ) • b j) + frameQuadratic f 0) +
        (frameQuadratic f (((s * a : ℝ) : ℂ) • b i) +
          frameQuadratic f (((s * d : ℝ) : ℂ) • b j) +
          frameQuadratic f ((c : ℂ) • b k)) =
      frameQuadratic f (b i) + frameQuadratic f (b j) +
        frameQuadratic f (b k) := by
    simp only [frameQuadratic_smul, frameQuadratic_zero,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ = ((c ^ 2 + s ^ 2) * a ^ 2 + d ^ 2) *
            frameQuadratic f (b i) +
          ((c ^ 2 + s ^ 2) * d ^ 2 + a ^ 2) *
            frameQuadratic f (b j) +
          (s ^ 2 + c ^ 2) * frameQuadratic f (b k) := by ring
      _ = frameQuadratic f (b i) + frameQuadratic f (b j) +
          frameQuadratic f (b k) := by rw [hcs, had]; ring
  have hresidual :
      signResidual3 (frameQuadratic f)
          (((c * a : ℝ) : ℂ) • b i)
          (((c * d : ℝ) : ℂ) • b j)
          ((s : ℂ) • b k) +
        signResidual3 (frameQuadratic f)
          ((d : ℂ) • b i) ((a : ℂ) • b j) 0 +
        signResidual3 (frameQuadratic f)
          (((s * a : ℝ) : ℂ) • b i)
          (((s * d : ℝ) : ℂ) • b j)
          ((c : ℂ) • b k) = 0 := by
    rw [signResidual3, signResidual3, signResidual3]
    linarith
  have hswap := frameDefect_rotation_coeff_swap f b i j hij a d had
  have hzero := frameQuadratic_zero f
  have hedge₁ := signResidual3_zero_right
    (frameQuadratic f) hzero ((d : ℂ) • b i) ((a : ℂ) • b j)
  have hedge₂ := signResidual3_zero_right
    (frameQuadratic f) hzero ((a : ℂ) • b i) ((d : ℂ) • b j)
  change signResidual3 (frameQuadratic f)
      ((d : ℂ) • b i) ((a : ℂ) • b j) 0 =
        frameDefect f ((d : ℂ) • b i) ((a : ℂ) • b j) / 2 at hedge₁
  change signResidual3 (frameQuadratic f)
      ((a : ℂ) • b i) ((d : ℂ) • b j) 0 =
        frameDefect f ((a : ℂ) • b i) ((d : ℂ) • b j) / 2 at hedge₂
  linarith

-/

/-- If the middle squared norm is the sum of the other two, the
three-coordinate sign residual collapses to the residual on the opposite
edge. -/
theorem signResidual3_of_orthogonal_norm_add
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y z : H} (hxy : inner ℂ x y = 0) (hxz : inner ℂ x z = 0)
    (hyz : inner ℂ y z = 0)
    (hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2) :
    signResidual3 (frameQuadratic f) x y z = frameDefect f x z / 2 := by
  have hyx : inner ℂ y x = 0 := inner_eq_zero_symm.mp hxy
  have hzx : inner ℂ z x = 0 := inner_eq_zero_symm.mp hxz
  have hzy : inner ℂ z y = 0 := inner_eq_zero_symm.mp hyz
  have hnormC :
      ((‖y‖ : ℂ) ^ 2) = (‖x‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  have huv₁ : inner ℂ (x + y + z) (x - y + z) = 0 := by
    simp only [inner_add_left, inner_add_right, inner_sub_right,
      hxy, hxz, hyz, hyx, hzx, hzy,
      inner_self_eq_norm_sq_to_K]
    norm_num
    linear_combination -hnormC
  have huv₂ : inner ℂ (x + y - z) (x - y - z) = 0 := by
    simp only [inner_add_left, inner_sub_left, inner_sub_right,
      hxy, hxz, hyz, hyx, hzx, hzy,
      inner_self_eq_norm_sq_to_K]
    norm_num
    linear_combination -hnormC
  have hnorm₁ : ‖x + y + z‖ = ‖x - y + z‖ := by
    have h₁ := norm_add_sq (𝕜 := ℂ) (x + z) y
    have h₂ := norm_sub_sq (𝕜 := ℂ) (x + z) y
    have horth : inner ℂ (x + z) y = 0 := by simp [hxy, hzy]
    rw [horth] at h₁ h₂
    norm_num at h₁ h₂
    rw [show x + y + z = (x + z) + y by abel,
      show x - y + z = (x + z) - y by abel]
    nlinarith [norm_nonneg ((x + z) + y), norm_nonneg ((x + z) - y)]
  have hnorm₂ : ‖x + y - z‖ = ‖x - y - z‖ := by
    have h₁ := norm_add_sq (𝕜 := ℂ) (x - z) y
    have h₂ := norm_sub_sq (𝕜 := ℂ) (x - z) y
    have horth : inner ℂ (x - z) y = 0 := by simp [hxy, hzy]
    rw [horth] at h₁ h₂
    norm_num at h₁ h₂
    rw [show x + y - z = (x - z) + y by abel,
      show x - y - z = (x - z) - y by abel]
    nlinarith [norm_nonneg ((x - z) + y), norm_nonneg ((x - z) - y)]
  have hpara₁ := frameDefect_eq_zero_of_orthogonal_of_norm_eq
    f hdim huv₁ hnorm₁
  have hpara₂ := frameDefect_eq_zero_of_orthogonal_of_norm_eq
    f hdim huv₂ hnorm₂
  rw [frameDefect_eq_zero_iff] at hpara₁ hpara₂
  rw [show x + y + z + (x - y + z) = (2 : ℂ) • (x + z) by module,
    show x + y + z - (x - y + z) = (2 : ℂ) • y by module,
    frameQuadratic_smul, frameQuadratic_smul] at hpara₁
  rw [show x + y - z + (x - y - z) = (2 : ℂ) • (x - z) by module,
    show x + y - z - (x - y - z) = (2 : ℂ) • y by module,
    frameQuadratic_smul, frameQuadratic_smul] at hpara₂
  norm_num at hpara₁ hpara₂
  rw [signResidual3, signAverage3, frameDefect]
  linarith

/-- The right-cone collapse with the third coordinate carrying the sum of the
other two squared norms. -/
theorem signResidual3_of_orthogonal_norm_add_third
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y z : H} (hxy : inner ℂ x y = 0) (hxz : inner ℂ x z = 0)
    (hyz : inner ℂ y z = 0)
    (hnorm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    signResidual3 (frameQuadratic f) x y z = frameDefect f x y / 2 := by
  rw [signResidual3_swap_last_two]
  exact signResidual3_of_orthogonal_norm_add f hdim hxz hxy
    (inner_eq_zero_symm.mp hyz) hnorm

/-- The right-cone collapse with the first coordinate carrying the sum of the
other two squared norms. -/
theorem signResidual3_of_orthogonal_norm_add_first
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y z : H} (hxy : inner ℂ x y = 0) (hxz : inner ℂ x z = 0)
    (hyz : inner ℂ y z = 0)
    (hnorm : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2) :
    signResidual3 (frameQuadratic f) x y z = frameDefect f y z / 2 := by
  rw [signResidual3_swap_first_two (frameQuadratic f)
    (frameQuadratic_neg f)]
  exact signResidual3_of_orthogonal_norm_add f hdim
    (inner_eq_zero_symm.mp hxy) hyz hxz hnorm

theorem eq_zero_of_abs_two_pow_mul_le (a C : ℝ)
    (h : ∀ n : ℕ, |(2 : ℝ) ^ n * a| ≤ C) : a = 0 := by
  by_contra ha
  have habs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C / |a| < (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
      (C / |a|) |>.exists
  have hlarge : C < (2 : ℝ) ^ n * |a| :=
    (div_lt_iff₀ habs).mp hn
  have hbound := h n
  rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hbound
  linarith

/-
The generic amplification and tent-doubling endpoints belonged to the same
retired route.  The active balanced cocycle invokes only
`eq_zero_of_abs_two_pow_mul_le` above.

theorem frameDefect_eq_zero_of_iterated_amplification
    (f : SphereFrameFunction.{u, v} H) {x y : H}
    (hamp : ∀ n : ℕ, ∃ u w : H,
      inner ℂ u w = 0 ∧
      ‖u‖ ^ 2 + ‖w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
      frameDefect f u w = (2 : ℝ) ^ n * frameDefect f x y) :
    frameDefect f x y = 0 := by
  apply eq_zero_of_abs_two_pow_mul_le _
    (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
  intro n
  obtain ⟨u, w, _huw, hnorm, hdefect⟩ := hamp n
  rw [← hdefect]
  exact (abs_frameDefect_le f u w).trans_eq (congrArg (2 * ·) hnorm)

theorem frameDefect_eq_zero_of_amplification
    (f : SphereFrameFunction.{u, v} H) {x y : H}
    (hxy : inner ℂ x y = 0)
    (hamp : ∀ {u w : H}, inner ℂ u w = 0 → ∃ u' w' : H,
      inner ℂ u' w' = 0 ∧
      ‖u'‖ ^ 2 + ‖w'‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 ∧
      frameDefect f u' w' = 2 * frameDefect f u w) :
    frameDefect f x y = 0 := by
  apply frameDefect_eq_zero_of_iterated_amplification f
  intro n
  induction n with
  | zero =>
      exact ⟨x, y, hxy, rfl, by norm_num⟩
  | succ n ih =>
      obtain ⟨u, w, huw, hnorm, hdefect⟩ := ih
      obtain ⟨u', w', hu'w', hnorm', hdefect'⟩ := hamp huw
      refine ⟨u', w', hu'w', hnorm'.trans hnorm, ?_⟩
      rw [hdefect', hdefect, pow_succ]
      ring

/-- It is enough to kill the scalar edge defects on the axes of Hilbert
bases: normalization and completion of an orthogonal pair then give the
orthogonal parallelogram law in the ambient space. -/
theorem frameDefect_eq_zero_of_coordinate_axes
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (hcoord : ∀ {ι : Type v} (b : HilbertBasis ι ℂ H)
      (i j : ι), i ≠ j → ∀ a d : ℝ,
        frameDefect f ((a : ℂ) • b i) ((d : ℂ) • b j) = 0)
    {x y : H} (hxy : inner ℂ x y = 0) :
    frameDefect f x y = 0 := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  let e : H := ((‖x‖ : ℂ)⁻¹) • x
  let d : H := ((‖y‖ : ℂ)⁻¹) • y
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hxnorm]
  have hd : ‖d‖ = 1 := by simp [d, norm_smul, hynorm]
  have hed : inner ℂ e d = 0 := by simp [e, d, hxy]
  obtain ⟨p, hp, hp0, hp1⟩ := exists_orthonormalTriple_of_pair hdim he hd hed
  let b : HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H :=
    hilbertBasisWithTriple p
  let i : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp 0
  let j : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp 1
  have hbi : b i = e := by
    change hilbertBasisWithTriple p (tripleIndex p hp 0) = e
    rw [hilbertBasisWithTriple_tripleIndex, hp0]
  have hbj : b j = d := by
    change hilbertBasisWithTriple p (tripleIndex p hp 1) = d
    rw [hilbertBasisWithTriple_tripleIndex, hp1]
  have hij : i ≠ j := by
    intro hij
    have : e = d := by rw [← hbi, ← hbj, hij]
    rw [this, inner_self_eq_norm_sq_to_K, hd] at hed
    norm_num at hed
  have h := hcoord b i j hij ‖x‖ ‖y‖
  have hxe : (‖x‖ : ℂ) • e = x := by simp [e, hxnorm]
  have hyd : (‖y‖ : ℂ) • d = y := by simp [d, hynorm]
  simpa only [hbi, hbj, hxe, hyd] using h

/-- The doubling map on the circle, represented on the unit interval. -/
noncomputable def tentDouble (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * t else 2 * t - 1

theorem tentDouble_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tentDouble t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tentDouble]
  split_ifs with hhalf
  · constructor <;> linarith [ht.1, ht.2]
  · constructor <;> linarith [ht.1, ht.2]

/-- A bounded edge satisfying the local Cauchy law vanishes. The proof
iterates circle doubling, which multiplies its value by two without leaving
the compact parameter interval. -/
theorem frameEdge_eq_zero_of_add {ι : Type v}
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H)
    (i j : ι) (hij : i ≠ j)
    (hadd : ∀ {a d : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
      d ∈ Set.Icc (0 : ℝ) 1 → a + d ≤ 1 →
      frameEdge f b i j (a + d) =
        frameEdge f b i j a + frameEdge f b i j d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frameEdge f b i j t = 0 := by
  have hdouble : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      frameEdge f b i j (tentDouble s) = 2 * frameEdge f b i j s := by
    intro s hs
    rw [tentDouble]
    split_ifs with hhalf
    · have hadd' := hadd hs hs (by linarith)
      simpa [two_mul] using hadd'
    · have hsub : 1 - s ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hs.1, hs.2]
      have hadd' := hadd hsub hsub (by linarith)
      have hreverse := frameEdge_add_one_sub f b i j hij
        (show 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 by
          constructor <;> linarith [hs.1, hs.2])
      have hone := frameEdge_add_one_sub f b i j hij hs
      rw [show 1 - (2 * s - 1) = (1 - s) + (1 - s) by ring] at hreverse
      linarith
  have horbit : ∀ n : ℕ,
      (tentDouble^[n]) t ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ n hn =>
        rw [Function.iterate_succ_apply]
        exact tentDouble_mem_Icc hn
  apply eq_zero_of_abs_two_pow_mul_le _ 1
  intro n
  have hvalue :
      frameEdge f b i j ((tentDouble^[n]) t) =
        (2 : ℝ) ^ n * frameEdge f b i j t := by
    induction n with
    | zero => simp
    | succ n hn =>
        rw [Function.iterate_succ_apply, hdouble (horbit n), hn, pow_succ]
        ring
  rw [← hvalue]
  exact abs_frameEdge_le_one f b i j (horbit n)

-/

end Submission.Helpers
