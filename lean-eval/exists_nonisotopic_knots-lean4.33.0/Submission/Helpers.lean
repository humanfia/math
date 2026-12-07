import ChallengeDeps

open LeanEval.KnotTheory

namespace Submission.Helpers

noncomputable section

private abbrev e0 : R3 := EuclideanSpace.single (0 : Fin 3) 1
private abbrev e1 : R3 := EuclideanSpace.single (1 : Fin 3) 1
private abbrev e2 : R3 := EuclideanSpace.single (2 : Fin 3) 1

/-- A convenient constructor for vectors in `R3`. -/
def r3 (x y z : ℝ) : R3 := x • e0 + y • e1 + z • e2

@[simp]
theorem r3_apply_zero (x y z : ℝ) : (r3 x y z).ofLp 0 = x := by
  simp [r3]

@[simp]
theorem r3_apply_one (x y z : ℝ) : (r3 x y z).ofLp 1 = y := by
  simp [r3]

@[simp]
theorem r3_apply_two (x y z : ℝ) : (r3 x y z).ofLp 2 = z := by
  simp [r3]

theorem r3_norm_sq (x y z : ℝ) : ‖r3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, r3, Real.norm_eq_abs, sq_abs]
  ring

theorem contDiff_r3 {x y z : ℝ → ℝ}
    (hx : ContDiff ℝ (⊤ : ℕ∞) x) (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (hz : ContDiff ℝ (⊤ : ℕ∞) z) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => r3 (x s) (y s) (z s)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun s => (x s • e0 + y s • e1) + z s • e2)
  exact ((hx.smul_const e0).add (hy.smul_const e1)).add (hz.smul_const e2)

theorem hasDerivAt_r3 {x y z : ℝ → ℝ} {dx dy dz t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun s => r3 (x s) (y s) (z s)) (r3 dx dy dz) t := by
  change HasDerivAt (fun s => (x s • e0 + y s • e1) + z s • e2)
    ((dx • e0 + dy • e1) + dz • e2) t
  exact ((hx.smul_const e0).add (hy.smul_const e1)).add (hz.smul_const e2)

theorem eq_mod_two_pi_of_cos_sin {s t : ℝ}
    (hcos : Real.cos s = Real.cos t) (hsin : Real.sin s = Real.sin t) :
    ∃ k : ℤ, s - t = 2 * Real.pi * (k : ℝ) := by
  have ha : (s : Real.Angle) = (t : Real.Angle) := Real.Angle.cos_sin_inj hcos hsin
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp ha

theorem eq_of_mem_Ico_of_eq_mod_two_pi {s t : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi))
    (hmod : ∃ k : ℤ, s - t = 2 * Real.pi * (k : ℝ)) : s = t := by
  rcases hmod with ⟨k, hk⟩
  have hp : 0 < 2 * Real.pi := by positivity
  have hdlo : -(2 * Real.pi) < s - t := by nlinarith [hs.1, ht.2]
  have hdhi : s - t < 2 * Real.pi := by nlinarith [hs.2, ht.1]
  have hkloR : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hkhiR : (k : ℝ) < 1 := by nlinarith
  have hklo : (-1 : ℤ) < k := by exact_mod_cast hkloR
  have hkhi : k < (1 : ℤ) := by exact_mod_cast hkhiR
  have hkzero : k = 0 := by omega
  subst k
  norm_num at hk
  linarith

/-- The standard round unit circle in the `xy`-plane. -/
def roundCurve (t : ℝ) : R3 := r3 (Real.cos t) (Real.sin t) 0

/-- The velocity vector of `roundCurve`. -/
def roundVelocity (t : ℝ) : R3 := r3 (-Real.sin t) (Real.cos t) 0

theorem roundCurve_smooth : ContDiff ℝ (⊤ : ℕ∞) roundCurve := by
  exact contDiff_r3 Real.contDiff_cos Real.contDiff_sin contDiff_const

theorem roundCurve_periodic (t : ℝ) : roundCurve (t + 2 * Real.pi) = roundCurve t := by
  ext i
  fin_cases i <;> simp [roundCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem roundCurve_injOn : Set.InjOn roundCurve (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  have hcos := congrArg (fun p : R3 => p.ofLp 0) hst
  have hsin := congrArg (fun p : R3 => p.ofLp 1) hst
  simp only [roundCurve, r3_apply_zero] at hcos
  simp only [roundCurve, r3_apply_one] at hsin
  exact eq_of_mem_Ico_of_eq_mod_two_pi hs ht (eq_mod_two_pi_of_cos_sin hcos hsin)

theorem roundCurve_hasDerivAt (t : ℝ) : HasDerivAt roundCurve (roundVelocity t) t := by
  exact hasDerivAt_r3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (hasDerivAt_const t 0)

theorem roundCurve_deriv (t : ℝ) : deriv roundCurve t = roundVelocity t :=
  (roundCurve_hasDerivAt t).deriv

theorem roundCurve_immersion (t : ℝ) : deriv roundCurve t ≠ 0 := by
  rw [roundCurve_deriv]
  intro hzero
  have h0 := congrArg (fun p : R3 => p.ofLp 0) hzero
  have h1 := congrArg (fun p : R3 => p.ofLp 1) hzero
  have hsin : -Real.sin t = 0 := by simpa [roundVelocity] using h0
  have hcos : Real.cos t = 0 := by simpa [roundVelocity] using h1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The standard oriented unknot. -/
def roundKnot : Knot where
  curve := roundCurve
  smooth := roundCurve_smooth
  periodic := roundCurve_periodic
  injOn := roundCurve_injOn
  immersion := roundCurve_immersion

/-- A radius-two round unknot, adapted to stereographic compactification. -/
def scaledRoundCurve (t : ℝ) : R3 := (2 : ℝ) • roundCurve t

theorem scaledRoundCurve_smooth : ContDiff ℝ (⊤ : ℕ∞) scaledRoundCurve := by
  exact ContDiff.const_smul (2 : ℝ) roundCurve_smooth

theorem scaledRoundCurve_periodic (t : ℝ) :
    scaledRoundCurve (t + 2 * Real.pi) = scaledRoundCurve t := by
  simp only [scaledRoundCurve, roundCurve_periodic]

theorem scaledRoundCurve_injOn :
    Set.InjOn scaledRoundCurve (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  apply roundCurve_injOn hs ht
  exact smul_right_injective R3 (by norm_num : (2 : ℝ) ≠ 0) hst

theorem scaledRoundCurve_hasDerivAt (t : ℝ) :
    HasDerivAt scaledRoundCurve ((2 : ℝ) • roundVelocity t) t := by
  exact HasDerivAt.const_smul (2 : ℝ) (roundCurve_hasDerivAt t)

theorem scaledRoundCurve_immersion (t : ℝ) : deriv scaledRoundCurve t ≠ 0 := by
  rw [(scaledRoundCurve_hasDerivAt t).deriv]
  apply smul_ne_zero (by norm_num)
  intro h
  apply roundCurve_immersion t
  rw [roundCurve_deriv]
  exact h

def scaledRoundKnot : Knot where
  curve := scaledRoundCurve
  smooth := scaledRoundCurve_smooth
  periodic := scaledRoundCurve_periodic
  injOn := scaledRoundCurve_injOn
  immersion := scaledRoundCurve_immersion

theorem contDiff_sin_mul (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sin (a * t)) := by
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem contDiff_cos_mul (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.cos (a * t)) := by
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (a * x)) (Real.cos (a * t) * a) t := by
  exact (Real.hasDerivAt_sin (a * t)).comp t (hasDerivAt_const_mul a)

theorem hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (a * x)) (-Real.sin (a * t) * a) t := by
  exact (Real.hasDerivAt_cos (a * t)).comp t (hasDerivAt_const_mul a)

theorem sin_int_mul_periodic (n : ℤ) (t : ℝ) :
    Real.sin ((n : ℝ) * (t + 2 * Real.pi)) = Real.sin ((n : ℝ) * t) := by
  simpa only [mul_add] using Real.sin_add_int_mul_two_pi ((n : ℝ) * t) n

theorem cos_int_mul_periodic (n : ℤ) (t : ℝ) :
    Real.cos ((n : ℝ) * (t + 2 * Real.pi)) = Real.cos ((n : ℝ) * t) := by
  simpa only [mul_add] using Real.cos_add_int_mul_two_pi ((n : ℝ) * t) n

def torusRadius (t : ℝ) : ℝ := 2 + Real.cos (3 * t)

/-- The standard `(2,3)` torus-knot parametrization. -/
def torusCurve (t : ℝ) : R3 :=
  r3 (torusRadius t * Real.cos (2 * t))
    (torusRadius t * Real.sin (2 * t)) (Real.sin (3 * t))

theorem torusCurve_smooth : ContDiff ℝ (⊤ : ℕ∞) torusCurve := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) torusRadius :=
    contDiff_const.add (contDiff_cos_mul 3)
  exact contDiff_r3 (hr.mul (contDiff_cos_mul 2)) (hr.mul (contDiff_sin_mul 2))
    (contDiff_sin_mul 3)

theorem torusCurve_periodic (t : ℝ) : torusCurve (t + 2 * Real.pi) = torusCurve t := by
  have hc2 := cos_int_mul_periodic 2 t
  have hs2 := sin_int_mul_periodic 2 t
  have hc3 := cos_int_mul_periodic 3 t
  have hs3 := sin_int_mul_periodic 3 t
  norm_num at hc2 hs2 hc3 hs3
  ext i
  fin_cases i <;> simp [torusCurve, torusRadius, hc2, hs2, hc3, hs3]

theorem torusCurve_eq_mod_two_pi {s t : ℝ} (hst : torusCurve s = torusCurve t) :
    ∃ k : ℤ, s - t = 2 * Real.pi * (k : ℝ) := by
  have hx := congrArg (fun p : R3 => p.ofLp 0) hst
  have hy := congrArg (fun p : R3 => p.ofLp 1) hst
  have hz := congrArg (fun p : R3 => p.ofLp 2) hst
  simp only [torusCurve, r3_apply_zero] at hx
  simp only [torusCurve, r3_apply_one] at hy
  simp only [torusCurve, r3_apply_two] at hz
  let rs := torusRadius s
  let rt := torusRadius t
  have hrs : 1 ≤ rs := by
    dsimp [rs, torusRadius]
    nlinarith [Real.neg_one_le_cos (3 * s)]
  have hrt : 1 ≤ rt := by
    dsimp [rt, torusRadius]
    nlinarith [Real.neg_one_le_cos (3 * t)]
  have hsrad :
      (rs * Real.cos (2 * s)) ^ 2 + (rs * Real.sin (2 * s)) ^ 2 = rs ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (2 * s)]
  have htrad :
      (rt * Real.cos (2 * t)) ^ 2 + (rt * Real.sin (2 * t)) ^ 2 = rt ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (2 * t)]
  change rs * Real.cos (2 * s) = rt * Real.cos (2 * t) at hx
  change rs * Real.sin (2 * s) = rt * Real.sin (2 * t) at hy
  change Real.sin (3 * s) = Real.sin (3 * t) at hz
  have hxeq := congrArg (fun x : ℝ => x ^ 2) hx
  have hyeq := congrArg (fun x : ℝ => x ^ 2) hy
  have hrsq : rs ^ 2 = rt ^ 2 := by nlinarith [hsrad, htrad, hxeq, hyeq]
  have hfactor : (rs - rt) * (rs + rt) = 0 := by nlinarith [hrsq]
  have hr : rs = rt := by
    rcases mul_eq_zero.mp hfactor with hdiff | hsum
    · linarith
    · nlinarith
  have hcos3 : Real.cos (3 * s) = Real.cos (3 * t) := by
    dsimp [rs, rt, torusRadius] at hr
    linarith
  have hangle3 : ((3 * s : ℝ) : Real.Angle) = ((3 * t : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj hcos3 hz
  rcases Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle3 with ⟨k3, hk3⟩
  have hrtne : rt ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hrt)
  have hcos2 : Real.cos (2 * s) = Real.cos (2 * t) := by
    rw [hr] at hx
    exact mul_left_cancel₀ hrtne hx
  have hsin2 : Real.sin (2 * s) = Real.sin (2 * t) := by
    rw [hr] at hy
    exact mul_left_cancel₀ hrtne hy
  have hangle2 : ((2 * s : ℝ) : Real.Angle) = ((2 * t : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj hcos2 hsin2
  rcases Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle2 with ⟨k2, hk2⟩
  refine ⟨k3 - k2, ?_⟩
  push_cast
  nlinarith

theorem torusCurve_injOn : Set.InjOn torusCurve (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  exact eq_of_mem_Ico_of_eq_mod_two_pi hs ht (torusCurve_eq_mod_two_pi hst)

/-- The velocity vector of `torusCurve`. -/
def torusVelocity (t : ℝ) : R3 :=
  r3 ((-Real.sin (3 * t) * 3) * Real.cos (2 * t) +
      torusRadius t * (-Real.sin (2 * t) * 2))
    ((-Real.sin (3 * t) * 3) * Real.sin (2 * t) +
      torusRadius t * (Real.cos (2 * t) * 2))
    (Real.cos (3 * t) * 3)

theorem torusCurve_hasDerivAt (t : ℝ) : HasDerivAt torusCurve (torusVelocity t) t := by
  have hr := (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_cos_mul 3 t)
  have hx := hr.mul (hasDerivAt_cos_mul 2 t)
  have hy := hr.mul (hasDerivAt_sin_mul 2 t)
  have hz := hasDerivAt_sin_mul 3 t
  have hdr3 := hasDerivAt_r3 hx hy hz
  convert hdr3 using 1
  · funext s
    rfl
  · simp [torusRadius, torusVelocity]

theorem torusCurve_deriv (t : ℝ) : deriv torusCurve t = torusVelocity t :=
  (torusCurve_hasDerivAt t).deriv

theorem torusVelocity_norm_sq (t : ℝ) :
    ‖torusVelocity t‖ ^ 2 = 4 * torusRadius t ^ 2 + 9 := by
  rw [torusVelocity, r3_norm_sq]
  nlinarith [Real.cos_sq_add_sin_sq (2 * t), Real.sin_sq_add_cos_sq (3 * t)]

theorem torusCurve_deriv_norm_sq (t : ℝ) :
    ‖deriv torusCurve t‖ ^ 2 = 4 * torusRadius t ^ 2 + 9 := by
  rw [torusCurve_deriv, torusVelocity_norm_sq]

theorem torusCurve_immersion (t : ℝ) : deriv torusCurve t ≠ 0 := by
  intro hzero
  have hnorm := torusCurve_deriv_norm_sq t
  rw [hzero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hnorm
  have hradius : 1 ≤ torusRadius t := by
    dsimp [torusRadius]
    nlinarith [Real.neg_one_le_cos (3 * t)]
  nlinarith [sq_nonneg (torusRadius t)]

/-- The oriented `(2,3)` torus knot. -/
def torusKnot : Knot where
  curve := torusCurve
  smooth := torusCurve_smooth
  periodic := torusCurve_periodic
  injOn := torusCurve_injOn
  immersion := torusCurve_immersion

end

end Submission.Helpers
