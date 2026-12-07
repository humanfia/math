import Mathlib

open MeasureTheory Metric Topology Filter
open scoped RealInnerProductSpace

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def e0 : E3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private def rotMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cos θ, -Real.sin θ, 0],
    ![Real.sin θ, Real.cos θ, 0],
    ![0, 0, 1]]

private def rotLinIso (θ : ℝ) : E3 →ₗᵢ[ℝ] E3 where
  toLinearMap := Matrix.toEuclideanLin (rotMat θ)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ i, ‖(Matrix.mulVec (rotMat θ) (WithLp.ofLp x)) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2
    simp [Matrix.mulVec, dotProduct, rotMat, Fin.sum_univ_three]
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq θ]

private def rot (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  (rotLinIso θ).toLinearIsometryEquiv (by rfl)

private def swap12 : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

private lemma swap12_apply_zero (x : E3) : swap12 x 0 = x 0 := by
  change x ((Equiv.swap (1 : Fin 3) 2) 0) = x 0
  rw [Equiv.swap_apply_of_ne_of_ne] <;> decide

private lemma swap12_apply_one (x : E3) : swap12 x 1 = x 2 := by
  change x ((Equiv.swap (1 : Fin 3) 2) 1) = x 2
  rw [Equiv.swap_apply_left]

private lemma rot_apply_zero (θ : ℝ) (x : E3) :
    rot θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  change (Matrix.mulVec (rotMat θ) (WithLp.ofLp x)) 0 = _
  simp [Matrix.mulVec, dotProduct, rotMat, Fin.sum_univ_three]
  ring

private lemma coord_bound_ae (ν : Measure E3) (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (i : Fin 3) :
    ∀ᵐ x ∂ν, ‖x i‖ ≤ (1 : ℝ) := by
  filter_upwards [hsupp] with x hx
  calc
    ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    _ = 1 := hx

private lemma integrable_cos_coord (ν : Measure E3) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x : E3 => Real.cos (t * x 0)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x 0)

private lemma integrable_sin_coord (ν : Measure E3) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x : E3 => Real.sin (t * x 0)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (t * x 0)

private lemma integrable_neg_coord_sin (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (t : ℝ) :
    Integrable (fun x : E3 => -x 0 * Real.sin (t * x 0)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [coord_bound_ae ν hsupp 0] with x hx
  calc
    ‖-x 0 * Real.sin (t * x 0)‖ = ‖x 0‖ * ‖Real.sin (t * x 0)‖ := by
      simp [norm_mul]
    _ ≤ 1 * 1 := by
      exact mul_le_mul hx
        (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (t * x 0))
        (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

private lemma integrable_coord_sq_cos (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (i : Fin 3) (t : ℝ) :
    Integrable (fun x : E3 => (x i) ^ 2 * Real.cos (t * x 0)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [coord_bound_ae ν hsupp i] with x hx
  have hsq : ‖(x i) ^ 2‖ ≤ (1 : ℝ) := by
    rw [norm_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg (x i)) hx 2
    norm_num at hsq ⊢
    exact hsq
  calc
    ‖(x i) ^ 2 * Real.cos (t * x 0)‖ =
        ‖(x i) ^ 2‖ * ‖Real.cos (t * x 0)‖ := by
      simp [norm_mul]
    _ ≤ 1 * 1 := by
      exact mul_le_mul hsq
        (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x 0))
        (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

private lemma coord_squares_sum_eq_one {x : E3} (hx : ‖x‖ = 1) :
    (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
  have hxnorm : ‖x‖ ^ 2 = (1 : ℝ) := by
    rw [hx]
    norm_num
  rw [EuclideanSpace.norm_sq_eq] at hxnorm
  simp [Fin.sum_univ_three] at hxnorm
  nlinarith

private lemma plane_closedBall_hausdorffMeasure_lt_top {v : E3} (hv : ‖v‖ = 1) :
    (μH[2] : Measure (ℝ ∙ v)ᗮ) (closedBall (0 : (ℝ ∙ v)ᗮ) 2) < ⊤ := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
  have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
    haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1
      rw [finrank_euclideanSpace_fin]⟩
    simpa using
      (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := E3) (n := 2) hv0)
  simpa [hfin] using
    ((isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) 2).measure_lt_top
      (μ := (μH[Module.finrank ℝ (ℝ ∙ v)ᗮ] : Measure (ℝ ∙ v)ᗮ)))

private lemma stereo_patch_hausdorffMeasure_lt_top {v : E3} (hv : ‖v‖ = 1) :
    (μH[2] : Measure E3)
      ((fun w : (ℝ ∙ v)ᗮ => (stereoInvFun hv w : E3)) ''
        closedBall (0 : (ℝ ∙ v)ᗮ) 2) < ⊤ := by
  have hdom :
      (μH[2] : Measure (ℝ ∙ v)ᗮ) (closedBall (0 : (ℝ ∙ v)ᗮ) 2) < ⊤ :=
    plane_closedBall_hausdorffMeasure_lt_top hv
  have hcd :
      ContDiffOn ℝ (1 : ℕ∞)
        (fun w : (ℝ ∙ v)ᗮ => (stereoInvFun hv w : E3))
        (closedBall (0 : (ℝ ∙ v)ᗮ) 2) := by
    change ContDiffOn ℝ (1 : ℕ∞)
      (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E3))
      (closedBall (0 : (ℝ ∙ v)ᗮ) 2)
    exact ((contDiff_stereoInvFunAux (v := v) (m := (1 : ℕ∞))).comp
      (ℝ ∙ v)ᗮ.subtypeL.contDiff).contDiffOn
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : (ℝ ∙ v)ᗮ) 2) (isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) 2)
  have hle := hK.hausdorffMeasure_image_le (f := fun w : (ℝ ∙ v)ᗮ =>
    (stereoInvFun hv w : E3)) (d := (2 : ℝ)) (by norm_num)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (by finiteness) hdom)

private lemma stereoToFun_mem_closedBall_two {v : E3}
    (x : sphere (0 : E3) 1) (ha : innerSL ℝ v (x : E3) ≤ 0) :
    stereoToFun v (x : E3) ∈ closedBall (0 : (ℝ ∙ v)ᗮ) 2 := by
  rw [mem_closedBall_zero_iff]
  have hxnorm : ‖(x : E3)‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp x.2
  have hproj : ‖((ℝ ∙ v)ᗮ.orthogonalProjection (x : E3) : (ℝ ∙ v)ᗮ)‖ ≤ 1 := by
    simpa [hxnorm] using
      (Submodule.norm_orthogonalProjection_apply_le ((ℝ ∙ v)ᗮ) (x : E3))
  let a : ℝ := innerSL ℝ v (x : E3)
  have ha' : a ≤ 0 := by
    simpa [a] using ha
  have hden : 0 < 1 - a := by
    linarith
  have hcoef : 2 / |1 - a| ≤ 2 := by
    rw [abs_of_pos hden]
    rw [div_le_iff₀ hden]
    nlinarith
  calc
    ‖stereoToFun v (x : E3)‖ =
        (2 / |1 - a|) *
          ‖((ℝ ∙ v)ᗮ.orthogonalProjection (x : E3) : (ℝ ∙ v)ᗮ)‖ := by
      simp [stereoToFun, a, norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * 1 := by
      exact mul_le_mul hcoef hproj (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

private lemma sphere_subset_stereo_patches {v : E3} (hv : ‖v‖ = 1) :
    sphere (0 : E3) 1 ⊆
      ((fun w : (ℝ ∙ v)ᗮ => (stereoInvFun hv w : E3)) ''
        closedBall (0 : (ℝ ∙ v)ᗮ) 2) ∪
      ((fun w : (ℝ ∙ (-v))ᗮ => (stereoInvFun (by simpa using hv) w : E3)) ''
        closedBall (0 : (ℝ ∙ (-v))ᗮ) 2) := by
  intro x hx
  let xs : sphere (0 : E3) 1 := ⟨x, hx⟩
  by_cases ha : innerSL ℝ v x ≤ 0
  · refine Or.inl ?_
    refine ⟨stereoToFun v (xs : E3), stereoToFun_mem_closedBall_two xs ha, ?_⟩
    have hxne : (xs : E3) ≠ v := by
      intro h
      have hinner : innerSL ℝ v (xs : E3) = 1 := by
        rw [h]
        simp [innerSL_apply_apply, hv]
      linarith
    simpa [xs] using congrArg Subtype.val (stereo_left_inv hv hxne)
  · refine Or.inr ?_
    have hvneg : ‖(-v : E3)‖ = 1 := by simpa using hv
    have ha_neg : innerSL ℝ (-v) x ≤ 0 := by
      have hpos : 0 < innerSL ℝ v x := lt_of_not_ge ha
      have hneg : innerSL ℝ (-v) x = -innerSL ℝ v x := by
        simp [innerSL_apply_apply]
      rw [hneg]
      linarith
    refine ⟨stereoToFun (-v) (xs : E3), stereoToFun_mem_closedBall_two xs ha_neg, ?_⟩
    have hxne : (xs : E3) ≠ -v := by
      intro h
      have hinner : innerSL ℝ v (xs : E3) = -1 := by
        rw [h]
        simp [innerSL_apply_apply, hv]
      have hpos : 0 < innerSL ℝ v x := lt_of_not_ge ha
      have hinnerx : innerSL ℝ v x = -1 := by simpa [xs] using hinner
      linarith
    simpa [xs] using congrArg Subtype.val (stereo_left_inv hvneg hxne)

private lemma sphere_hausdorffMeasure_lt_top {v : E3} (hv : ‖v‖ = 1) :
    (μH[2] : Measure E3) (sphere (0 : E3) 1) < ⊤ := by
  have hvneg : ‖(-v : E3)‖ = 1 := by simpa using hv
  exact (measure_mono (sphere_subset_stereo_patches hv)).trans_lt
    (measure_union_lt_top (stereo_patch_hausdorffMeasure_lt_top hv)
      (stereo_patch_hausdorffMeasure_lt_top hvneg))

private lemma hasDerivAt_cos_integral (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ x, Real.cos (u * x 0) ∂ν)
      (∫ x, -x 0 * Real.sin (t * x 0) ∂ν) t := by
  have hcoord : ∀ᵐ x ∂ν, ‖x 0‖ ≤ (1 : ℝ) := coord_bound_ae ν hsupp 0
  have hF_int : Integrable (fun x : E3 => Real.cos (t * x 0)) ν :=
    integrable_cos_coord ν t
  have hF'_meas : AEStronglyMeasurable (fun x : E3 => -x 0 * Real.sin (t * x 0)) ν := by
    fun_prop
  have hbound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖-x 0 * Real.sin (u * x 0)‖ ≤ (1 : ℝ) := by
    filter_upwards [hcoord] with x hx u hu
    calc
      ‖-x 0 * Real.sin (u * x 0)‖ = ‖x 0‖ * ‖Real.sin (u * x 0)‖ := by
        simp [norm_mul]
      _ ≤ 1 * 1 := mul_le_mul hx (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u * x 0))
        (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hdiff :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun v : ℝ => Real.cos (v * x 0))
          (-x 0 * Real.sin (u * x 0)) u := by
    filter_upwards with x u hu
    convert (Real.hasDerivAt_cos (u * x 0)).comp u (hasDerivAt_mul_const (x 0)) using 1
    all_goals first | ring1 | (funext v; simp [Function.comp_def, mul_comm])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := (Set.univ : Set ℝ)) (x₀ := t) (F := fun u x => Real.cos (u * x 0))
    (F' := fun u x => -x 0 * Real.sin (u * x 0)) (bound := fun _ : E3 => (1 : ℝ))
    (by simp) (by filter_upwards with u; fun_prop) hF_int hF'_meas hbound
    (integrable_const (1 : ℝ)) hdiff).2

private lemma hasDerivAt_rotated_cos_integral (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (t θ : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ x, Real.cos (t * (rot u x 0)) ∂ν)
      (∫ x, -t * (-Real.sin θ * x 0 - Real.cos θ * x 1) *
        Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1)) ∂ν) θ := by
  have hF_int : Integrable (fun x : E3 => Real.cos (t * (rot θ x 0))) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * (rot θ x 0))
  have hF'_meas :
      AEStronglyMeasurable
        (fun x : E3 => -t * (-Real.sin θ * x 0 - Real.cos θ * x 1) *
          Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1))) ν := by
    fun_prop
  have hbound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖-t * (-Real.sin u * x 0 - Real.cos u * x 1) *
          Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ 2 * |t| := by
    filter_upwards [coord_bound_ae ν hsupp 0, coord_bound_ae ν hsupp 1] with x hx0 hx1 u hu
    have hb : ‖-Real.sin u * x 0 - Real.cos u * x 1‖ ≤ (2 : ℝ) := by
      calc
        ‖-Real.sin u * x 0 - Real.cos u * x 1‖
            ≤ ‖-Real.sin u * x 0‖ + ‖Real.cos u * x 1‖ := norm_sub_le _ _
        _ = ‖Real.sin u‖ * ‖x 0‖ + ‖Real.cos u‖ * ‖x 1‖ := by simp [norm_mul]
        _ ≤ 1 * 1 + 1 * 1 := by
          have hsin : ‖Real.sin u‖ ≤ (1 : ℝ) := by
            simpa [Real.norm_eq_abs] using Real.abs_sin_le_one u
          have hcos : ‖Real.cos u‖ ≤ (1 : ℝ) := by
            simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u
          exact add_le_add
            (mul_le_mul hsin hx0 (norm_nonneg _) zero_le_one)
            (mul_le_mul hcos hx1 (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    calc
      ‖-t * (-Real.sin u * x 0 - Real.cos u * x 1) *
          Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖
          = |t| * ‖-Real.sin u * x 0 - Real.cos u * x 1‖ *
            ‖Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ := by
        simp [Real.norm_eq_abs, norm_mul]
      _ ≤ |t| * 2 * 1 := by
        have hsin : ‖Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using
            Real.abs_sin_le_one (t * (Real.cos u * x 0 - Real.sin u * x 1))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hb (abs_nonneg t)) hsin
          (norm_nonneg _) (by positivity)
      _ = 2 * |t| := by ring
  have hdiff :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun v : ℝ => Real.cos (t * (rot v x 0)))
          (-t * (-Real.sin u * x 0 - Real.cos u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))) u := by
    filter_upwards with x u hu
    have hcoord :
        HasDerivAt (fun v : ℝ => Real.cos v * x 0 - Real.sin v * x 1)
          (-Real.sin u * x 0 - Real.cos u * x 1) u := by
      exact ((Real.hasDerivAt_cos u).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin u).mul_const (x 1))
    have hrotfun : (fun v : ℝ => Real.cos (t * (rot v x 0))) =
        fun v => Real.cos (t * (Real.cos v * x 0 - Real.sin v * x 1)) := by
      funext v
      rw [rot_apply_zero]
    rw [hrotfun]
    have hin : HasDerivAt (fun v : ℝ => t * (Real.cos v * x 0 - Real.sin v * x 1))
        (t * (-Real.sin u * x 0 - Real.cos u * x 1)) u := hcoord.const_mul t
    have hc := hin.cos
    exact hc.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := (Set.univ : Set ℝ)) (x₀ := θ)
    (F := fun u x => Real.cos (t * (rot u x 0)))
    (F' := fun u x => -t * (-Real.sin u * x 0 - Real.cos u * x 1) *
      Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)))
    (bound := fun _ : E3 => (2 * |t| : ℝ))
    (by simp) (by filter_upwards with u; fun_prop) hF_int hF'_meas hbound
    (integrable_const (2 * |t| : ℝ)) hdiff).2

private lemma hasDerivAt_rotated_cos_integral_deriv (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (t θ : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ x, -t * (-Real.sin u * x 0 - Real.cos u * x 1) *
        Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)) ∂ν)
      (∫ x, t * (Real.cos θ * x 0 - Real.sin θ * x 1) *
          Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1)) -
        t ^ 2 * (-Real.sin θ * x 0 - Real.cos θ * x 1) ^ 2 *
          Real.cos (t * (Real.cos θ * x 0 - Real.sin θ * x 1)) ∂ν) θ := by
  have habound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖Real.cos u * x 0 - Real.sin u * x 1‖ ≤ (2 : ℝ) := by
    filter_upwards [coord_bound_ae ν hsupp 0, coord_bound_ae ν hsupp 1] with x hx0 hx1 u hu
    calc
      ‖Real.cos u * x 0 - Real.sin u * x 1‖
          ≤ ‖Real.cos u * x 0‖ + ‖Real.sin u * x 1‖ := norm_sub_le _ _
      _ = ‖Real.cos u‖ * ‖x 0‖ + ‖Real.sin u‖ * ‖x 1‖ := by simp [norm_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
        have hcos : ‖Real.cos u‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u
        have hsin : ‖Real.sin u‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one u
        exact add_le_add
          (mul_le_mul hcos hx0 (norm_nonneg _) zero_le_one)
          (mul_le_mul hsin hx1 (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  have hbbound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖-Real.sin u * x 0 - Real.cos u * x 1‖ ≤ (2 : ℝ) := by
    filter_upwards [coord_bound_ae ν hsupp 0, coord_bound_ae ν hsupp 1] with x hx0 hx1 u hu
    calc
      ‖-Real.sin u * x 0 - Real.cos u * x 1‖
          ≤ ‖-Real.sin u * x 0‖ + ‖Real.cos u * x 1‖ := norm_sub_le _ _
      _ = ‖Real.sin u‖ * ‖x 0‖ + ‖Real.cos u‖ * ‖x 1‖ := by simp [norm_mul]
      _ ≤ 1 * 1 + 1 * 1 := by
        have hsin : ‖Real.sin u‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one u
        have hcos : ‖Real.cos u‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u
        exact add_le_add
          (mul_le_mul hsin hx0 (norm_nonneg _) zero_le_one)
          (mul_le_mul hcos hx1 (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  have hF_int :
      Integrable (fun x : E3 => -t * (-Real.sin θ * x 0 - Real.cos θ * x 1) *
        Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1))) ν := by
    refine Integrable.mono' (integrable_const (2 * |t| : ℝ)) (by fun_prop) ?_
    filter_upwards [hbbound] with x hb
    have hbθ := hb θ trivial
    calc
      ‖-t * (-Real.sin θ * x 0 - Real.cos θ * x 1) *
          Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1))‖
          = |t| * ‖-Real.sin θ * x 0 - Real.cos θ * x 1‖ *
            ‖Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1))‖ := by
        simp [Real.norm_eq_abs, norm_mul]
      _ ≤ |t| * 2 * 1 := by
        have hsin : ‖Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1))‖ ≤ (1 : ℝ) := by
          simpa [Real.norm_eq_abs] using
            Real.abs_sin_le_one (t * (Real.cos θ * x 0 - Real.sin θ * x 1))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hbθ (abs_nonneg t)) hsin
          (norm_nonneg _) (by positivity)
      _ = 2 * |t| := by ring
  have hF'_meas :
      AEStronglyMeasurable
        (fun x : E3 => t * (Real.cos θ * x 0 - Real.sin θ * x 1) *
            Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1)) -
          t ^ 2 * (-Real.sin θ * x 0 - Real.cos θ * x 1) ^ 2 *
            Real.cos (t * (Real.cos θ * x 0 - Real.sin θ * x 1))) ν := by
    fun_prop
  have hbound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖t * (Real.cos u * x 0 - Real.sin u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)) -
          t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
            Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤
          2 * |t| + 4 * t ^ 2 := by
    filter_upwards [habound, hbbound] with x ha hb u hu
    have ha2 := ha u hu
    have hb2 := hb u hu
    have hterm1 :
        ‖t * (Real.cos u * x 0 - Real.sin u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ 2 * |t| := by
      calc
        ‖t * (Real.cos u * x 0 - Real.sin u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖
            = |t| * ‖Real.cos u * x 0 - Real.sin u * x 1‖ *
              ‖Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ := by
          simp [Real.norm_eq_abs, norm_mul]
        _ ≤ |t| * 2 * 1 := by
          have hsin : ‖Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ (1 : ℝ) := by
            simpa [Real.norm_eq_abs] using
              Real.abs_sin_le_one (t * (Real.cos u * x 0 - Real.sin u * x 1))
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left ha2 (abs_nonneg t)) hsin
            (norm_nonneg _) (by positivity)
        _ = 2 * |t| := by ring
    have hbsq : ‖(-Real.sin u * x 0 - Real.cos u * x 1) ^ 2‖ ≤ (4 : ℝ) := by
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hb2 2
      norm_num at hsq ⊢
      exact hsq
    have hterm2 :
        ‖t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
            Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ 4 * t ^ 2 := by
      calc
        ‖t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
            Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖
            = t ^ 2 * ‖(-Real.sin u * x 0 - Real.cos u * x 1) ^ 2‖ *
              ‖Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ := by
          simp [Real.norm_eq_abs, norm_mul]
        _ ≤ t ^ 2 * 4 * 1 := by
          have hcos : ‖Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ ≤ (1 : ℝ) := by
            simpa [Real.norm_eq_abs] using
              Real.abs_cos_le_one (t * (Real.cos u * x 0 - Real.sin u * x 1))
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hbsq (sq_nonneg t)) hcos
            (norm_nonneg _) (by positivity)
        _ = 4 * t ^ 2 := by ring
    calc
      ‖t * (Real.cos u * x 0 - Real.sin u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)) -
          t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
            Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖
          ≤ ‖t * (Real.cos u * x 0 - Real.sin u * x 1) *
            Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ +
            ‖t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
            Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))‖ := norm_sub_le _ _
      _ ≤ 2 * |t| + 4 * t ^ 2 := add_le_add hterm1 hterm2
  have hdiff :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        HasDerivAt
          (fun v : ℝ => -t * (-Real.sin v * x 0 - Real.cos v * x 1) *
            Real.sin (t * (Real.cos v * x 0 - Real.sin v * x 1)))
          (t * (Real.cos u * x 0 - Real.sin u * x 1) *
              Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)) -
            t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
              Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1))) u := by
    filter_upwards with x u hu
    let a : ℝ → ℝ := fun v => Real.cos v * x 0 - Real.sin v * x 1
    let b : ℝ → ℝ := fun v => -Real.sin v * x 0 - Real.cos v * x 1
    have ha : HasDerivAt a (b u) u := by
      exact ((Real.hasDerivAt_cos u).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin u).mul_const (x 1))
    have hb : HasDerivAt b (-(a u)) u := by
      dsimp [a, b]
      convert ((((Real.hasDerivAt_sin u).const_mul (x 0)).neg).sub
        ((Real.hasDerivAt_cos u).const_mul (x 1))) using 1
      · funext v
        simp only [Pi.sub_apply, Pi.neg_apply]
        ring_nf
      · ring_nf
    have hsin : HasDerivAt (fun v : ℝ => Real.sin (t * a v))
        (Real.cos (t * a u) * (t * b u)) u := by
      have hin : HasDerivAt (fun v : ℝ => t * a v) (t * b u) u := ha.const_mul t
      exact hin.sin
    have hmul := hb.mul hsin
    have hfun : (fun v : ℝ => -t * (-Real.sin v * x 0 - Real.cos v * x 1) *
        Real.sin (t * (Real.cos v * x 0 - Real.sin v * x 1))) =
        fun v => -t * (b v * Real.sin (t * a v)) := by
      funext v
      simp only [a, b]
      ring
    rw [hfun]
    exact (hmul.const_mul (-t)).congr_deriv (by simp only [a, b]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := (Set.univ : Set ℝ)) (x₀ := θ)
    (F := fun u x => -t * (-Real.sin u * x 0 - Real.cos u * x 1) *
      Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)))
    (F' := fun u x => t * (Real.cos u * x 0 - Real.sin u * x 1) *
        Real.sin (t * (Real.cos u * x 0 - Real.sin u * x 1)) -
      t ^ 2 * (-Real.sin u * x 0 - Real.cos u * x 1) ^ 2 *
        Real.cos (t * (Real.cos u * x 0 - Real.sin u * x 1)))
    (bound := fun _ : E3 => (2 * |t| + 4 * t ^ 2 : ℝ))
    (by simp) (by filter_upwards with u; fun_prop) hF_int hF'_meas hbound
    (integrable_const (2 * |t| + 4 * t ^ 2 : ℝ)) hdiff).2

private lemma hasDerivAt_neg_sin_integral (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ x, -x 0 * Real.sin (u * x 0) ∂ν)
      (∫ x, -(x 0) ^ 2 * Real.cos (t * x 0) ∂ν) t := by
  have hcoord : ∀ᵐ x ∂ν, ‖x 0‖ ≤ (1 : ℝ) := coord_bound_ae ν hsupp 0
  have hF_int : Integrable (fun x : E3 => -x 0 * Real.sin (t * x 0)) ν :=
    integrable_neg_coord_sin ν hsupp t
  have hF'_meas : AEStronglyMeasurable (fun x : E3 => -(x 0) ^ 2 * Real.cos (t * x 0)) ν := by
    fun_prop
  have hbound :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        ‖-(x 0) ^ 2 * Real.cos (u * x 0)‖ ≤ (1 : ℝ) := by
    filter_upwards [hcoord] with x hx u hu
    have hx2 : ‖(x 0) ^ 2‖ ≤ (1 : ℝ) := by
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg (x 0)) hx 2
      norm_num at hsq ⊢
      exact hsq
    calc
      ‖-(x 0) ^ 2 * Real.cos (u * x 0)‖ = ‖(x 0) ^ 2‖ * ‖Real.cos (u * x 0)‖ := by
        simp [norm_mul]
      _ ≤ 1 * 1 := mul_le_mul hx2 (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * x 0))
        (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hdiff :
      ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun v : ℝ => -x 0 * Real.sin (v * x 0))
          (-(x 0) ^ 2 * Real.cos (u * x 0)) u := by
    filter_upwards with x u hu
    convert (((Real.hasDerivAt_sin (u * x 0)).comp u
      (hasDerivAt_mul_const (x 0))).const_mul (-x 0)) using 1
    all_goals first | ring1 | (funext v; simp [Function.comp_def, mul_comm])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := (Set.univ : Set ℝ)) (x₀ := t)
    (F := fun u x => -x 0 * Real.sin (u * x 0))
    (F' := fun u x => -(x 0) ^ 2 * Real.cos (u * x 0))
    (bound := fun _ : E3 => (1 : ℝ))
    (by simp) (by filter_upwards with u; fun_prop) hF_int hF'_meas hbound
    (integrable_const (1 : ℝ)) hdiff).2

private lemma rotation_relation_x1 (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (t : ℝ)
    (hrot : ∀ θ : ℝ,
      ∫ x, Real.cos (t * (rot θ x 0)) ∂ν =
        ∫ x, Real.cos (t * x 0) ∂ν) :
    ∫ x, t * x 0 * Real.sin (t * x 0) -
      t ^ 2 * (x 1) ^ 2 * Real.cos (t * x 0) ∂ν = 0 := by
  let H : ℝ → ℝ := fun θ => ∫ x, Real.cos (t * (rot θ x 0)) ∂ν
  let Hp : ℝ → ℝ := fun θ => ∫ x, -t * (-Real.sin θ * x 0 - Real.cos θ * x 1) *
    Real.sin (t * (Real.cos θ * x 0 - Real.sin θ * x 1)) ∂ν
  have hH_deriv (θ : ℝ) : HasDerivAt H (Hp θ) θ := by
    simpa [H, Hp] using hasDerivAt_rotated_cos_integral ν hsupp t θ
  have hHp_zero (θ : ℝ) : Hp θ = 0 := by
    have hH_fun : H = fun _ : ℝ => ∫ x, Real.cos (t * x 0) ∂ν := by
      funext u
      exact hrot u
    have hc : HasDerivAt H 0 θ := by
      rw [hH_fun]
      exact hasDerivAt_const (x := θ) (c := ∫ x, Real.cos (t * x 0) ∂ν)
    exact (hH_deriv θ).unique hc
  have hHp_deriv : HasDerivAt Hp
      (∫ x, t * (Real.cos 0 * x 0 - Real.sin 0 * x 1) *
          Real.sin (t * (Real.cos 0 * x 0 - Real.sin 0 * x 1)) -
        t ^ 2 * (-Real.sin 0 * x 0 - Real.cos 0 * x 1) ^ 2 *
          Real.cos (t * (Real.cos 0 * x 0 - Real.sin 0 * x 1)) ∂ν) 0 := by
    simpa [Hp] using hasDerivAt_rotated_cos_integral_deriv ν hsupp t 0
  have hcHp : HasDerivAt Hp 0 0 := by
    have hHp_fun : Hp = fun _ : ℝ => 0 := funext hHp_zero
    simpa [hHp_fun] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  have hzero := hHp_deriv.unique hcHp
  simpa using hzero

private lemma second_order_ode_zero_at_pi {Q Q' : ℝ → ℝ}
    (hQ : ∀ t : ℝ, HasDerivAt Q (Q' t) t)
    (hQ' : ∀ t : ℝ, HasDerivAt Q' (-Q t) t)
    (hQ0 : Q 0 = 0) :
    Q Real.pi = 0 := by
  let R : ℝ → ℝ := fun t => Q t * Real.cos t - Q' t * Real.sin t
  have hR_deriv (t : ℝ) : HasDerivAt R 0 t := by
    have hmul1 := (hQ t).mul (Real.hasDerivAt_cos t)
    have hmul2 := (hQ' t).mul (Real.hasDerivAt_sin t)
    convert hmul1.sub hmul2 using 1
    · ring
  have hR_diff : Differentiable ℝ R := fun t => (hR_deriv t).differentiableAt
  have hR_deriv_zero (t : ℝ) : deriv R t = 0 := (hR_deriv t).deriv
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ) hR_diff hR_deriv_zero Real.pi 0
  have hR0 : R 0 = 0 := by
    simp [R, hQ0]
  have hRpi : R Real.pi = 0 := by
    rw [hconst, hR0]
  simpa [R, Real.sin_pi, Real.cos_pi] using hRpi

private lemma cos_integral_pi_zero_of_rot_invariant (ν : Measure E3) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hrot : ∀ t θ : ℝ,
      ∫ x, Real.cos (t * (rot θ x 0)) ∂ν =
        ∫ x, Real.cos (t * x 0) ∂ν)
    (hsq12 : ∀ t : ℝ,
      ∫ x, (x 1) ^ 2 * Real.cos (t * x 0) ∂ν =
        ∫ x, (x 2) ^ 2 * Real.cos (t * x 0) ∂ν) :
    ∫ x, Real.cos (Real.pi * x 0) ∂ν = 0 := by
  let G : ℝ → ℝ := fun t => ∫ x, Real.cos (t * x 0) ∂ν
  let A : ℝ → ℝ := fun t => ∫ x, -x 0 * Real.sin (t * x 0) ∂ν
  let B0 : ℝ → ℝ := fun t => ∫ x, (x 0) ^ 2 * Real.cos (t * x 0) ∂ν
  let B1 : ℝ → ℝ := fun t => ∫ x, (x 1) ^ 2 * Real.cos (t * x 0) ∂ν
  let B2 : ℝ → ℝ := fun t => ∫ x, (x 2) ^ 2 * Real.cos (t * x 0) ∂ν
  let Q : ℝ → ℝ := fun t => t * G t
  let Q' : ℝ → ℝ := fun t => G t + t * A t
  have hG_sum (t : ℝ) : G t = B0 t + B1 t + B2 t := by
    have h0 : Integrable (fun x : E3 => (x 0) ^ 2 * Real.cos (t * x 0)) ν :=
      integrable_coord_sq_cos ν hsupp 0 t
    have h1 : Integrable (fun x : E3 => (x 1) ^ 2 * Real.cos (t * x 0)) ν :=
      integrable_coord_sq_cos ν hsupp 1 t
    have h2 : Integrable (fun x : E3 => (x 2) ^ 2 * Real.cos (t * x 0)) ν :=
      integrable_coord_sq_cos ν hsupp 2 t
    have hae :
        (fun x : E3 => Real.cos (t * x 0)) =ᵐ[ν]
          fun x : E3 => ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) *
            Real.cos (t * x 0) := by
      filter_upwards [hsupp] with x hx
      have hs := coord_squares_sum_eq_one hx
      rw [hs]
      ring
    calc
      G t = ∫ x, ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) *
          Real.cos (t * x 0) ∂ν := by
        exact integral_congr_ae hae
      _ = ∫ x, (x 0) ^ 2 * Real.cos (t * x 0) +
            (x 1) ^ 2 * Real.cos (t * x 0) +
            (x 2) ^ 2 * Real.cos (t * x 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = B0 t + B1 t + B2 t := by
        have hadd01 :
            ∫ x, (x 0) ^ 2 * Real.cos (t * x 0) +
              (x 1) ^ 2 * Real.cos (t * x 0) ∂ν = B0 t + B1 t := by
          simpa [B0, B1] using integral_add h0 h1
        have hadd012 :
            ∫ x, ((x 0) ^ 2 * Real.cos (t * x 0) +
              (x 1) ^ 2 * Real.cos (t * x 0)) +
              (x 2) ^ 2 * Real.cos (t * x 0) ∂ν =
              (∫ x, (x 0) ^ 2 * Real.cos (t * x 0) +
                (x 1) ^ 2 * Real.cos (t * x 0) ∂ν) + B2 t := by
          simpa [B2] using integral_add (h0.add h1) h2
        calc
          ∫ x, (x 0) ^ 2 * Real.cos (t * x 0) +
              (x 1) ^ 2 * Real.cos (t * x 0) +
              (x 2) ^ 2 * Real.cos (t * x 0) ∂ν =
              (∫ x, (x 0) ^ 2 * Real.cos (t * x 0) +
                (x 1) ^ 2 * Real.cos (t * x 0) ∂ν) + B2 t := by
            simpa [add_assoc] using hadd012
          _ = B0 t + B1 t + B2 t := by
            rw [hadd01]
  have hrelation (t : ℝ) : 2 * A t + t * (B1 t + B2 t) = 0 := by
    by_cases ht : t = 0
    · subst t
      simp [A]
    · have hr1 := rotation_relation_x1 ν hsupp t (hrot t)
      have hrel1 : -t * A t - t ^ 2 * B1 t = 0 := by
        have hform :
            ∫ x, (-t) * (-x 0 * Real.sin (t * x 0)) -
              t ^ 2 * ((x 1) ^ 2 * Real.cos (t * x 0)) ∂ν = 0 := by
          rw [← hr1]
          apply integral_congr_ae
          filter_upwards with x
          ring
        have hAint : Integrable (fun x : E3 => -x 0 * Real.sin (t * x 0)) ν :=
          integrable_neg_coord_sin ν hsupp t
        have hB1int : Integrable (fun x : E3 => (x 1) ^ 2 * Real.cos (t * x 0)) ν :=
          integrable_coord_sq_cos ν hsupp 1 t
        rw [integral_sub (hAint.const_mul (-t)) (hB1int.const_mul (t ^ 2)),
          integral_const_mul, integral_const_mul] at hform
        simpa [A, B1] using hform
      have hdiv : A t + t * B1 t = 0 := by
        have hfact : -t * (A t + t * B1 t) = 0 := by
          nlinarith
        exact (mul_eq_zero.mp hfact).resolve_left (neg_ne_zero.mpr ht)
      have hB : B1 t = B2 t := by
        simpa [B1, B2] using hsq12 t
      rw [← hB]
      nlinarith
  have hQ_deriv (t : ℝ) : HasDerivAt Q (Q' t) t := by
    have hG := hasDerivAt_cos_integral ν hsupp t
    convert (hasDerivAt_id t).mul hG using 1
    all_goals first | (funext v; simp [Q, G]) | simp [Q', G, A]
  have hQ'_deriv (t : ℝ) : HasDerivAt Q' (-Q t) t := by
    have hG := hasDerivAt_cos_integral ν hsupp t
    have hA := hasDerivAt_neg_sin_integral ν hsupp t
    have hraw : HasDerivAt Q'
        (A t + (A t + t * (∫ x, -((x 0) ^ 2 * Real.cos (t * x 0)) ∂ν))) t := by
      convert hG.add ((hasDerivAt_id t).mul hA) using 1
      all_goals first | (funext v; simp [Q', G, A]) | simp [A]
    have htarget :
        A t + (A t + t * (∫ x, -((x 0) ^ 2 * Real.cos (t * x 0)) ∂ν)) = -Q t := by
      have hB0neg :
          (∫ x, -((x 0) ^ 2 * Real.cos (t * x 0)) ∂ν) = -B0 t := by
        rw [← integral_neg]
      have hrel := hrelation t
      have hsum := hG_sum t
      rw [hB0neg]
      change A t + (A t + t * (-B0 t)) = -(t * G t)
      rw [hsum]
      ring_nf at hrel ⊢
      nlinarith
    simpa [htarget] using hraw
  have hQ0 : Q 0 = 0 := by
    simp [Q]
  have hQpi := second_order_ode_zero_at_pi hQ_deriv hQ'_deriv hQ0
  have hGpi : G Real.pi = 0 := by
    have hmul : Real.pi * G Real.pi = 0 := by
      simpa [Q] using hQpi
    exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
  simpa [G] using hGpi

private lemma centered_cos_sphere_integral_zero :
    ∫ x in sphere (0 : E3) 1, Real.cos (Real.pi * x 0) ∂μH[2] = 0 := by
  let S : Set E3 := sphere (0 : E3) 1
  let ν : Measure E3 := (μH[2] : Measure E3).restrict S
  have hfin : (μH[2] : Measure E3) S < ⊤ := by
    simpa [S] using sphere_hausdorffMeasure_lt_top norm_e0
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν, S] using hfin⟩
  have hsupp : ∀ᵐ x ∂ν, ‖x‖ = 1 := by
    have hmem : ∀ᵐ x ∂ν, x ∈ S := by
      simpa [ν] using!
        (ae_restrict_mem (μ := (μH[2] : Measure E3)) isClosed_sphere.measurableSet)
    filter_upwards [hmem] with x hx
    simpa [S, mem_sphere_zero_iff_norm] using hx
  have hrot : ∀ t θ : ℝ,
      ∫ x, Real.cos (t * (rot θ x 0)) ∂ν =
        ∫ x, Real.cos (t * x 0) ∂ν := by
    intro t θ
    let e : E3 ≃ᵢ E3 := (rot θ).toIsometryEquiv
    have hmp : MeasurePreserving (fun x : E3 => rot θ x) μH[2] μH[2] := by
      simpa [e] using e.measurePreserving_hausdorffMeasure (2 : ℝ)
    have hpre : (fun x : E3 => rot θ x) ⁻¹' S = S := by
      ext x
      simp [S]
    have h := hmp.setIntegral_preimage_emb
      (rot θ).toHomeomorph.measurableEmbedding
      (fun y : E3 => Real.cos (t * y 0)) S
    rw [hpre] at h
    simpa [ν, S] using h
  have hsq12 : ∀ t : ℝ,
      ∫ x, (x 1) ^ 2 * Real.cos (t * x 0) ∂ν =
        ∫ x, (x 2) ^ 2 * Real.cos (t * x 0) ∂ν := by
    intro t
    let e : E3 ≃ᵢ E3 := swap12.toIsometryEquiv
    have hmp : MeasurePreserving (fun x : E3 => swap12 x) μH[2] μH[2] := by
      simpa [e] using e.measurePreserving_hausdorffMeasure (2 : ℝ)
    have hpre : (fun x : E3 => swap12 x) ⁻¹' S = S := by
      ext x
      simp [S]
    have h := hmp.setIntegral_preimage_emb
      swap12.toHomeomorph.measurableEmbedding
      (fun y : E3 => (y 1) ^ 2 * Real.cos (t * y 0)) S
    rw [hpre] at h
    simpa [ν, S, swap12_apply_zero, swap12_apply_one] using h.symm
  have hzero := cos_integral_pi_zero_of_rot_invariant ν hsupp hrot hsq12
  simpa [ν, S] using hzero

abbrev putnam_2019_a4_solution : Prop := False

private def putnam_2019_a4_counterexample : E3 → ℝ :=
  fun x => Real.sin (Real.pi * x 0)

private lemma putnam_2019_a4_counterexample_continuous :
    Continuous putnam_2019_a4_counterexample := by
  unfold putnam_2019_a4_counterexample
  fun_prop

private lemma putnam_2019_a4_counterexample_ne_zero :
    putnam_2019_a4_counterexample ≠ 0 := by
  intro h
  let x : E3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 / 2 : ℝ))
  have hx := congr_fun h x
  simp [putnam_2019_a4_counterexample, x] at hx
  rw [show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring] at hx
  norm_num [Real.sin_pi_div_two] at hx

private lemma centered_sin_sphere_integral_zero :
    ∫ x in sphere (0 : E3) 1, Real.sin (Real.pi * x 0) ∂μH[2] = 0 := by
  let negE : E3 ≃ᵢ E3 := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have hmp : MeasurePreserving (fun x : E3 => -x) μH[2] μH[2] := by
    simpa [negE] using negE.measurePreserving_hausdorffMeasure (2 : ℝ)
  have hpre : (fun x : E3 => -x) ⁻¹' sphere (0 : E3) 1 = sphere (0 : E3) 1 := by
    ext x
    simp
  have h := hmp.setIntegral_preimage_emb
    (Homeomorph.neg E3).measurableEmbedding
    (fun y : E3 => Real.sin (Real.pi * y 0))
    (sphere (0 : E3) 1)
  rw [hpre] at h
  have hodd (x : E3) :
      Real.sin (Real.pi * (-x) 0) = -Real.sin (Real.pi * x 0) := by
    simp [Real.sin_neg]
  have hneg :
      - (∫ x in sphere (0 : E3) 1, Real.sin (Real.pi * x 0) ∂μH[2]) =
        ∫ x in sphere (0 : E3) 1, Real.sin (Real.pi * x 0) ∂μH[2] := by
    simpa [hodd, integral_neg] using h
  linarith

private lemma centered_cos_integrableOn :
    IntegrableOn (fun y : E3 => Real.cos (Real.pi * y 0)) (sphere (0 : E3) 1) μH[2] := by
  let S : Set E3 := sphere (0 : E3) 1
  let ν : Measure E3 := (μH[2] : Measure E3).restrict S
  have hfin : (μH[2] : Measure E3) S < ⊤ := by
    simpa [S] using sphere_hausdorffMeasure_lt_top norm_e0
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν, S] using hfin⟩
  change Integrable (fun y : E3 => Real.cos (Real.pi * y 0)) ν
  exact integrable_cos_coord ν Real.pi

private lemma centered_sin_integrableOn :
    IntegrableOn (fun y : E3 => Real.sin (Real.pi * y 0)) (sphere (0 : E3) 1) μH[2] := by
  let S : Set E3 := sphere (0 : E3) 1
  let ν : Measure E3 := (μH[2] : Measure E3).restrict S
  have hfin : (μH[2] : Measure E3) S < ⊤ := by
    simpa [S] using sphere_hausdorffMeasure_lt_top norm_e0
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν, S] using hfin⟩
  change Integrable (fun y : E3 => Real.sin (Real.pi * y 0)) ν
  exact integrable_sin_coord ν Real.pi

private lemma putnam_2019_a4_counterexample_sphere_integral_zero (C : E3) :
    ∫ x in sphere C 1, putnam_2019_a4_counterexample x ∂μH[2] = 0 := by
  let tr : E3 ≃ᵢ E3 := IsometryEquiv.vaddConst C
  have hmp : MeasurePreserving (fun y : E3 => y + C) μH[2] μH[2] := by
    simpa [tr] using! tr.measurePreserving_hausdorffMeasure (2 : ℝ)
  have hpre : (fun y : E3 => y + C) ⁻¹' sphere C 1 = sphere (0 : E3) 1 := by
    ext y
    simp
  have h := hmp.setIntegral_preimage_emb
    (Homeomorph.addRight C).measurableEmbedding
    putnam_2019_a4_counterexample
    (sphere C 1)
  rw [hpre] at h
  rw [← h]
  unfold putnam_2019_a4_counterexample
  have htrig (x : E3) :
      Real.sin (Real.pi * ((x + C) 0)) =
        Real.sin (Real.pi * C 0) * Real.cos (Real.pi * x 0) +
          Real.cos (Real.pi * C 0) * Real.sin (Real.pi * x 0) := by
    rw [PiLp.add_apply]
    rw [show Real.pi * (x 0 + C 0) = Real.pi * C 0 + Real.pi * x 0 by ring]
    rw [Real.sin_add]
  simp_rw [htrig]
  rw [integral_add]
  · rw [integral_const_mul, integral_const_mul, centered_cos_sphere_integral_zero,
      centered_sin_sphere_integral_zero]
    ring
  · exact centered_cos_integrableOn.const_mul _
  · exact centered_sin_integrableOn.const_mul _

/--
Let $f$ be a continuous real-valued function on $\mathbb{R}^3$. Suppose that for every sphere $S$ of radius $1$, the integral of $f(x,y,z)$ over the surface of $S$ equals $0$. Must $f(x,y,z)$ be identically 0?
-/
theorem putnam_2019_a4
    (P : (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop)
    (P_def : ∀ f, P f ↔ ∀ C, ∫ x in sphere C 1, f x ∂μH[2] = 0) :
    (∀ f, Continuous f → P f → f = 0) ↔ putnam_2019_a4_solution := by
  constructor
  · intro h
    exact putnam_2019_a4_counterexample_ne_zero
      (h putnam_2019_a4_counterexample
        putnam_2019_a4_counterexample_continuous
        ((P_def putnam_2019_a4_counterexample).mpr
          putnam_2019_a4_counterexample_sphere_integral_zero))
  · intro h
    exact False.elim h
