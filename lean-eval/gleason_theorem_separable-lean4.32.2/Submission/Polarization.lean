import Submission.Homogeneous

open scoped ComplexConjugate InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis RCLike

local notation "𝓒" => algebraMap ℝ ℂ

/-- Complex polarization of the homogeneous extension of a frame function. -/
noncomputable def framePolarization (f : SphereFrameFunction.{u, v} H) (x y : H) : ℂ :=
  4⁻¹ *
    (𝓒 (frameQuadratic f (x + y)) - 𝓒 (frameQuadratic f (x - y)) +
      (I : ℂ) * 𝓒 (frameQuadratic f ((I : ℂ) • x + y)) -
      (I : ℂ) * 𝓒 (frameQuadratic f ((I : ℂ) • x - y)))

@[simp]
theorem frameQuadratic_I_smul (f : SphereFrameFunction.{u, v} H) (x : H) :
    frameQuadratic f ((I : ℂ) • x) = frameQuadratic f x := by
  simpa using frameQuadratic_smul f (I : ℂ) x

theorem framePolarization_self (f : SphereFrameFunction.{u, v} H) (x : H) :
    framePolarization f x x = frameQuadratic f x := by
  have hI := I_mul_I_of_nonzero (show (I : ℂ) ≠ 0 by norm_num)
  have htwo : frameQuadratic f (x + x) = 4 * frameQuadratic f x := by
    rw [show x + x = (2 : ℂ) • x by module, frameQuadratic_smul]
    norm_num
  have him : frameQuadratic f ((I : ℂ) • x + x) =
      frameQuadratic f ((I : ℂ) • x - x) := by
    rw [← frameQuadratic_I_smul f ((I : ℂ) • x + x)]
    congr 1
    rw [smul_add, smul_smul, hI, neg_one_smul]
    abel
  rw [framePolarization, sub_self, frameQuadratic_zero, htwo, him]
  push_cast
  ring_nf
  rfl

theorem framePolarization_conj_symm (f : SphereFrameFunction.{u, v} H) (x y : H) :
    conj (framePolarization f y x) = framePolarization f x y := by
  have hI := I_mul_I_of_nonzero (show (I : ℂ) ≠ 0 by norm_num)
  have h₁ : frameQuadratic f ((I : ℂ) • y - x) =
      frameQuadratic f ((I : ℂ) • x + y) := by
    rw [← frameQuadratic_I_smul f ((I : ℂ) • x + y)]
    congr 1
    rw [smul_add, smul_smul, hI, neg_one_smul]
    abel
  have h₂ : frameQuadratic f ((I : ℂ) • y + x) =
      frameQuadratic f ((I : ℂ) • x - y) := by
    rw [← frameQuadratic_I_smul f ((I : ℂ) • y + x)]
    congr 1
    rw [smul_add, smul_smul, hI, neg_one_smul]
    abel
  simp only [framePolarization, map_mul, map_inv₀, map_ofNat, map_sub, map_add,
    conj_ofReal, conj_I]
  rw [add_comm y x, show y - x = -(x - y) by abel, frameQuadratic_neg, h₁, h₂]
  ring

theorem norm_framePolarization_le (f : SphereFrameFunction.{u, v} H) (x y : H) :
    ‖framePolarization f x y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  let q₁ := frameQuadratic f (x + y)
  let q₂ := frameQuadratic f (x - y)
  let q₃ := frameQuadratic f ((I : ℂ) • x + y)
  let q₄ := frameQuadratic f ((I : ℂ) • x - y)
  have hinner :
      ‖𝓒 q₁ - 𝓒 q₂ + (I : ℂ) * 𝓒 q₃ - (I : ℂ) * 𝓒 q₄‖ ≤
        |q₁| + |q₂| + |q₃| + |q₄| := by
    calc
      ‖𝓒 q₁ - 𝓒 q₂ + (I : ℂ) * 𝓒 q₃ - (I : ℂ) * 𝓒 q₄‖
          ≤ ‖𝓒 q₁ - 𝓒 q₂ + (I : ℂ) * 𝓒 q₃‖ + ‖(I : ℂ) * 𝓒 q₄‖ :=
        norm_sub_le _ _
      _ ≤ (‖𝓒 q₁ - 𝓒 q₂‖ + ‖(I : ℂ) * 𝓒 q₃‖) + ‖(I : ℂ) * 𝓒 q₄‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ ((‖𝓒 q₁‖ + ‖𝓒 q₂‖) + ‖(I : ℂ) * 𝓒 q₃‖) +
          ‖(I : ℂ) * 𝓒 q₄‖ := by
        gcongr
        exact norm_sub_le _ _
      _ = |q₁| + |q₂| + |q₃| + |q₄| := by
        simp
  have hq₁ : |q₁| ≤ ‖x + y‖ ^ 2 := abs_frameQuadratic_le_norm_sq f (x + y)
  have hq₂ : |q₂| ≤ ‖x - y‖ ^ 2 := abs_frameQuadratic_le_norm_sq f (x - y)
  have hq₃ : |q₃| ≤ ‖(I : ℂ) • x + y‖ ^ 2 :=
    abs_frameQuadratic_le_norm_sq f ((I : ℂ) • x + y)
  have hq₄ : |q₄| ≤ ‖(I : ℂ) • x - y‖ ^ 2 :=
    abs_frameQuadratic_le_norm_sq f ((I : ℂ) • x - y)
  have hp₁ := parallelogram_law_with_norm ℂ x y
  have hp₂ := parallelogram_law_with_norm ℂ ((I : ℂ) • x) y
  have hsum :
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 +
          ‖(I : ℂ) • x + y‖ ^ 2 + ‖(I : ℂ) • x - y‖ ^ 2 =
        4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hnormI : ‖(I : ℂ)‖ = 1 := by norm_num
    rw [norm_smul, hnormI, one_mul] at hp₂
    nlinarith
  rw [framePolarization, norm_mul]
  have hfour : ‖(4 : ℂ)⁻¹‖ = (1 : ℝ) / 4 := by norm_num
  rw [hfour]
  calc
    (1 / 4 : ℝ) *
          ‖𝓒 q₁ - 𝓒 q₂ + (I : ℂ) * 𝓒 q₃ - (I : ℂ) * 𝓒 q₄‖
        ≤ (1 / 4 : ℝ) * (|q₁| + |q₂| + |q₃| + |q₄|) := by gcongr
    _ ≤ (1 / 4 : ℝ) *
          (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 +
            ‖(I : ℂ) • x + y‖ ^ 2 + ‖(I : ℂ) • x - y‖ ^ 2) := by
      gcongr
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [hsum]; ring

omit [TopologicalSpace.SeparableSpace H] in
theorem framePolarization_add_left (f : SphereFrameFunction.{u, v} H)
    (hpar : ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y))
    (x y z : H) :
    framePolarization f (x + y) z = framePolarization f x z + framePolarization f y z := by
  unfold framePolarization
  have h1 := hpar (x + y + z) (x - z)
  have h2 := hpar (x + y - z) (x + z)
  have h3 := hpar (y + z) z
  have h4 := hpar (y - z) z
  have h5 := hpar ((I : ℂ) • (x + y) + z) ((I : ℂ) • x - z)
  have h6 := hpar ((I : ℂ) • (x + y) - z) ((I : ℂ) • x + z)
  have h7 := hpar ((I : ℂ) • y + z) z
  have h8 := hpar ((I : ℂ) • y - z) z
  apply_fun 𝓒 at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [map_add, map_mul, map_ofNat, smul_add] at *
  abel_nf at *
  linear_combination (-h1 + h2 + h3 - h4 + (I : ℂ) * (-h5 + h6 + h7 - h8)) / 8

omit [TopologicalSpace.SeparableSpace H] in
noncomputable def framePolarizationAddHom (f : SphereFrameFunction.{u, v} H)
    (hpar : ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y))
    (y : H) : H →+ ℂ :=
  AddMonoidHom.mk' (fun x => framePolarization f x y)
    (fun x x' => framePolarization_add_left f hpar x x' y)

theorem continuous_framePolarizationAddHom (f : SphereFrameFunction.{u, v} H)
    (hpar : ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y))
    (y : H) : Continuous (framePolarizationAddHom f hpar y) := by
  apply AddMonoidHom.continuous_of_isBounded_nhds_zero
    (s := Metric.ball (0 : H) 1) (framePolarizationAddHom f hpar y)
  · exact Metric.ball_mem_nhds _ one_pos
  · refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : ℂ) (2 + ‖y‖ ^ 2))).subset ?_
    rintro z ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖framePolarization f x y‖ ≤ 2 + ‖y‖ ^ 2
    calc
      ‖framePolarization f x y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
        norm_framePolarization_le f x y
      _ ≤ 2 + ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]

theorem framePolarization_real_smul_left (f : SphereFrameFunction.{u, v} H)
    (hpar : ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y))
    (r : ℝ) (x y : H) :
    framePolarization f ((r : ℂ) • x) y = (r : ℂ) * framePolarization f x y := by
  calc
    framePolarization f ((r : ℂ) • x) y = framePolarization f (r • x) y := by
      congr 2
    _ = r • framePolarization f x y :=
      map_real_smul (framePolarizationAddHom f hpar y)
        (continuous_framePolarizationAddHom f hpar y) r x
    _ = (r : ℂ) * framePolarization f x y :=
      RCLike.real_smul_eq_coe_mul r (framePolarization f x y)

theorem framePolarization_I_smul_left (f : SphereFrameFunction.{u, v} H) (x y : H) :
    framePolarization f ((I : ℂ) • x) y = -(I : ℂ) * framePolarization f x y := by
  have hI := I_mul_I_of_nonzero (show (I : ℂ) ≠ 0 by norm_num)
  rw [framePolarization, framePolarization, smul_smul, hI, neg_one_smul]
  have h₁ : frameQuadratic f (-x - y) = frameQuadratic f (x + y) := by
    rw [show -x - y = -(x + y) by abel, frameQuadratic_neg]
  have h₂ : frameQuadratic f (-x + y) = frameQuadratic f (x - y) := by
    rw [show -x + y = -(x - y) by abel, frameQuadratic_neg]
  rw [h₁, h₂]
  linear_combination
    (-(𝓒 (frameQuadratic f ((I : ℂ) • x - y))) +
      𝓒 (frameQuadratic f ((I : ℂ) • x + y))) * hI / 4

theorem framePolarization_smul_left (f : SphereFrameFunction.{u, v} H)
    (hpar : ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y))
    (c : ℂ) (x y : H) :
    framePolarization f (c • x) y = conj c * framePolarization f x y := by
  have hre : framePolarization f ((re c : ℂ) • x) y =
      (re c : ℂ) * framePolarization f x y :=
    framePolarization_real_smul_left f hpar (re c) x y
  have him : framePolarization f (((im c : ℂ) * I) • x) y =
      (im c : ℂ) * (-(I : ℂ) * framePolarization f x y) := by
    calc
      framePolarization f (((im c : ℂ) * I) • x) y =
          framePolarization f ((im c : ℂ) • ((I : ℂ) • x)) y := by
        exact congrArg (fun z : H => framePolarization f z y)
          (smul_smul (im c : ℂ) (I : ℂ) x).symm
      _ = (im c : ℂ) * framePolarization f ((I : ℂ) • x) y :=
        framePolarization_real_smul_left f hpar (im c) ((I : ℂ) • x) y
      _ = (im c : ℂ) * (-(I : ℂ) * framePolarization f x y) := by
        rw [framePolarization_I_smul_left]
  calc
    framePolarization f (c • x) y =
        framePolarization f (((re c : ℂ) + (im c : ℂ) * I) • x) y := by
      exact congrArg (fun z : H => framePolarization f z y)
        (congrArg (fun a : ℂ => a • x) (re_add_im c).symm)
    _ = framePolarization f
        ((re c : ℂ) • x + ((im c : ℂ) * I) • x) y := by
      rw [add_smul]
    _ = framePolarization f ((re c : ℂ) • x) y +
        framePolarization f (((im c : ℂ) * I) • x) y :=
      framePolarization_add_left f hpar _ _ _
    _ = (re c : ℂ) * framePolarization f x y +
        (im c : ℂ) * (-(I : ℂ) * framePolarization f x y) :=
      congrArg₂ (fun a b : ℂ => a + b) hre him
    _ = conj c * framePolarization f x y := by
      rw [conj_eq_re_sub_im, sub_mul, neg_mul, mul_neg, mul_assoc, sub_eq_add_neg]
      rfl

end Submission.Helpers
