import Mathlib

set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedRCasesPattern false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Filter Topology Metric MeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def putnam_2021_b3_toC : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private noncomputable def putnam_2021_b3_rot (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (putnam_2021_b3_toC.trans (_root_.rotation (Circle.exp θ))).trans
    putnam_2021_b3_toC.symm

private noncomputable def putnam_2021_b3_rotDeriv (h : Plane → ℝ) (θ : ℝ)
    (p : Plane) : ℝ :=
  (fderiv ℝ h (putnam_2021_b3_rot θ p))
    (!₂[-(putnam_2021_b3_rot θ p) 1, (putnam_2021_b3_rot θ p) 0] : Plane)

private noncomputable def putnam_2021_b3_diskMeasure (a : Plane) (r : ℝ) : Measure Plane :=
  volume.restrict (ball a r)

private noncomputable def putnam_2021_b3_F (h : Plane → ℝ) (a : Plane) (r θ : ℝ) : ℝ :=
  ∫ p, h (putnam_2021_b3_rot θ p) ∂putnam_2021_b3_diskMeasure a r

private noncomputable def putnam_2021_b3_G (h : Plane → ℝ) (a : Plane) (r θ : ℝ) : ℝ :=
  ∫ p, putnam_2021_b3_rotDeriv h θ p ∂putnam_2021_b3_diskMeasure a r

private lemma putnam_2021_b3_rot_apply (θ : ℝ) (p : Plane) :
    putnam_2021_b3_rot θ p =
      !₂[Real.cos θ * p 0 - Real.sin θ * p 1,
         Real.sin θ * p 0 + Real.cos θ * p 1] := by
  ext i <;> fin_cases i <;>
    simp [putnam_2021_b3_rot, putnam_2021_b3_toC, rotation_apply, Circle.coe_exp,
      Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  all_goals ring_nf

private lemma putnam_2021_b3_rot_two_pi :
    putnam_2021_b3_rot (2 * Real.pi) = putnam_2021_b3_rot 0 := by
  ext p i <;> fin_cases i <;>
    simp [putnam_2021_b3_rot_apply, Real.cos_two_pi, Real.sin_two_pi]

private lemma putnam_2021_b3_coordPath_hasDerivAt (p : Plane) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ => !₂[Real.cos t * p 0 - Real.sin t * p 1,
        Real.sin t * p 0 + Real.cos t * p 1] : ℝ → Plane)
      (!₂[-(Real.sin θ * p 0 + Real.cos θ * p 1),
        Real.cos θ * p 0 - Real.sin θ * p 1] : Plane) θ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  rw [← hasFDerivWithinAt_univ]
  rw [hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  · have h1 : HasDerivAt
        (fun t : ℝ => Real.cos t * p 0 - Real.sin t * p 1)
        (-(Real.sin θ) * p 0 - Real.cos θ * p 1) θ := by
      simpa using
        ((Real.hasDerivAt_cos θ).mul_const (p 0)).fun_sub
          ((Real.hasDerivAt_sin θ).mul_const (p 1))
    rw [hasDerivAt_iff_hasFDerivAt] at h1
    convert h1.hasFDerivWithinAt using 1 <;> ext z <;> simp <;> ring
  · have h2 : HasDerivAt
        (fun t : ℝ => Real.sin t * p 0 + Real.cos t * p 1)
        (Real.cos θ * p 0 + (-(Real.sin θ)) * p 1) θ := by
      simpa using
        ((Real.hasDerivAt_sin θ).mul_const (p 0)).fun_add
          ((Real.hasDerivAt_cos θ).mul_const (p 1))
    rw [hasDerivAt_iff_hasFDerivAt] at h2
    convert h2.hasFDerivWithinAt using 1 <;> ext z <;> simp <;> ring

private lemma putnam_2021_b3_rot_hasDerivAt (p : Plane) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => putnam_2021_b3_rot t p)
      (!₂[-(putnam_2021_b3_rot θ p) 1, (putnam_2021_b3_rot θ p) 0] : Plane) θ := by
  convert putnam_2021_b3_coordPath_hasDerivAt p θ using 1
  · ext t i <;> rw [putnam_2021_b3_rot_apply]
  · rw [putnam_2021_b3_rot_apply]
    ext i <;> fin_cases i <;> simp <;> ring

private lemma putnam_2021_b3_plane_eta (q : Plane) : (!₂[q 0, q 1] : Plane) = q := by
  ext i <;> fin_cases i <;> simp

private lemma putnam_2021_b3_hasDerivAt_mk_x (q : Plane) :
    HasDerivAt (fun x : ℝ => (!₂[x, q 1] : Plane)) (!₂[(1 : ℝ), 0] : Plane)
      (q 0) := by
  rw [hasDerivAt_iff_hasFDerivAt]
  rw [← hasFDerivWithinAt_univ]
  rw [hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  · have hid : ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (!₂[(1 : ℝ), 0] : Plane))) =
        ContinuousLinearMap.id ℝ ℝ := by
      ext z
      simp
    simpa [hid] using! (hasFDerivAt_id (𝕜 := ℝ) (x := q 0))
  · have hz : ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (!₂[(1 : ℝ), 0] : Plane))) =
        (0 : ℝ →L[ℝ] ℝ) := by
      ext z
      simp
    simpa [hz] using (hasFDerivAt_const (x := q 0) (c := q 1) (𝕜 := ℝ))

private lemma putnam_2021_b3_hasDerivAt_mk_y (q : Plane) :
    HasDerivAt (fun y : ℝ => (!₂[q 0, y] : Plane)) (!₂[(0 : ℝ), 1] : Plane)
      (q 1) := by
  rw [hasDerivAt_iff_hasFDerivAt]
  rw [← hasFDerivWithinAt_univ]
  rw [hasFDerivWithinAt_piLp]
  intro i
  fin_cases i
  · have hz : ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (!₂[(0 : ℝ), 1] : Plane))) =
        (0 : ℝ →L[ℝ] ℝ) := by
      ext z
      simp
    simpa [hz] using (hasFDerivAt_const (x := q 1) (c := q 0) (𝕜 := ℝ))
  · have hid : ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (!₂[(0 : ℝ), 1] : Plane))) =
        ContinuousLinearMap.id ℝ ℝ := by
      ext z
      simp
    simpa [hid] using! (hasFDerivAt_id (𝕜 := ℝ) (x := q 1))

private lemma putnam_2021_b3_dir_eq (v : Plane) :
    v = (v 0) • (!₂[(1 : ℝ), 0] : Plane) +
        (v 1) • (!₂[(0 : ℝ), 1] : Plane) := by
  ext i <;> fin_cases i <;> simp

private lemma putnam_2021_b3_fderiv_apply_eq_partials (h : Plane → ℝ)
    (hh : ContDiff ℝ 2 h) (q v : Plane) :
    (fderiv ℝ h q) v =
      v 0 * deriv (fun x : ℝ => h !₂[x, q 1]) (q 0) +
        v 1 * deriv (fun y : ℝ => h !₂[q 0, y]) (q 1) := by
  have hdiff : DifferentiableAt ℝ h q := (hh.differentiable (by norm_num)) q
  have hdiff_eta : DifferentiableAt ℝ h (!₂[q 0, q 1] : Plane) := by
    simpa [putnam_2021_b3_plane_eta q] using hdiff
  have hxHas :=
    hdiff_eta.hasFDerivAt.comp_hasDerivAt (q 0) (putnam_2021_b3_hasDerivAt_mk_x q)
  have hyHas :=
    hdiff_eta.hasFDerivAt.comp_hasDerivAt (q 1) (putnam_2021_b3_hasDerivAt_mk_y q)
  have hx : deriv (fun x : ℝ => h !₂[x, q 1]) (q 0) =
      (fderiv ℝ h q) (!₂[(1 : ℝ), 0] : Plane) := by
    simpa [Function.comp_def, putnam_2021_b3_plane_eta q] using hxHas.deriv
  have hy : deriv (fun y : ℝ => h !₂[q 0, y]) (q 1) =
      (fderiv ℝ h q) (!₂[(0 : ℝ), 1] : Plane) := by
    simpa [Function.comp_def, putnam_2021_b3_plane_eta q] using hyHas.deriv
  conv_lhs => rw [putnam_2021_b3_dir_eq v]
  rw [map_add, map_smul]
  rw [hx, hy]
  simp [smul_eq_mul]

private lemma putnam_2021_b3_rotDeriv_eq_neg_rho
    (rho : (Plane → ℝ) → Plane → ℝ)
    (rho_def : ∀ (h : Plane → ℝ) (p : Plane),
      rho h p = (p 1) * deriv (fun x' : ℝ => h !₂[x', p 1]) (p 0) -
        (p 0) * deriv (fun y' : ℝ => h !₂[p 0, y']) (p 1))
    (h : Plane → ℝ) (hh : ContDiff ℝ 2 h) (p : Plane) (θ : ℝ) :
    putnam_2021_b3_rotDeriv h θ p = -rho h (putnam_2021_b3_rot θ p) := by
  let q : Plane := putnam_2021_b3_rot θ p
  rw [putnam_2021_b3_rotDeriv]
  rw [putnam_2021_b3_fderiv_apply_eq_partials h hh q
    (!₂[-q 1, q 0] : Plane)]
  rw [rho_def h q]
  simp
  ring

private lemma putnam_2021_b3_continuous_rot_eval :
    Continuous (fun xp : ℝ × Plane => putnam_2021_b3_rot xp.1 xp.2) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).comp_continuous_iff]
  apply continuous_pi
  intro i
  fin_cases i
  · convert
      (Real.continuous_cos.comp continuous_fst).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp
          continuous_snd) |>.sub
        ((Real.continuous_sin.comp continuous_fst).mul
          ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp
            continuous_snd)) using 1
    ext xp
    simp only [Function.comp_apply, PiLp.continuousLinearEquiv_apply]
    rw [putnam_2021_b3_rot_apply]
    simp
  · convert
      (Real.continuous_sin.comp continuous_fst).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp
          continuous_snd) |>.add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp
            continuous_snd)) using 1
    ext xp
    simp only [Function.comp_apply, PiLp.continuousLinearEquiv_apply]
    rw [putnam_2021_b3_rot_apply]
    simp

private lemma putnam_2021_b3_continuous_rot_vel :
    Continuous (fun xp : ℝ × Plane =>
      (!₂[-(putnam_2021_b3_rot xp.1 xp.2) 1, (putnam_2021_b3_rot xp.1 xp.2) 0] :
        Plane)) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).comp_continuous_iff]
  apply continuous_pi
  intro i
  fin_cases i
  · convert
      (((Real.continuous_sin.comp continuous_fst).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp
          continuous_snd) |>.add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp
            continuous_snd))).neg) using 1
    ext xp
    simp only [Function.comp_apply, PiLp.continuousLinearEquiv_apply]
    rw [putnam_2021_b3_rot_apply]
    simp
  · convert
      (Real.continuous_cos.comp continuous_fst).mul
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp
          continuous_snd) |>.sub
        ((Real.continuous_sin.comp continuous_fst).mul
          ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp
            continuous_snd)) using 1
    ext xp
    simp only [Function.comp_apply, PiLp.continuousLinearEquiv_apply]
    rw [putnam_2021_b3_rot_apply]
    simp

private lemma putnam_2021_b3_continuous_rotDeriv (h : Plane → ℝ) (hh : ContDiff ℝ 2 h) :
    Continuous (fun xp : ℝ × Plane => putnam_2021_b3_rotDeriv h xp.1 xp.2) := by
  have hfd : Continuous (fun qv : Plane × Plane => (fderiv ℝ h qv.1) qv.2) := by
    exact (hh.contDiff_fderiv_apply (m := 0) (by norm_num)).continuous
  have hc := hfd.comp (putnam_2021_b3_continuous_rot_eval.prodMk
    putnam_2021_b3_continuous_rot_vel)
  unfold putnam_2021_b3_rotDeriv
  exact hc

private lemma putnam_2021_b3_finite_restrict_ball (a : Plane) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball a r) : Measure Plane) := by
  rw [isFiniteMeasure_restrict]
  exact (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := a) (r := r)).ne

private lemma putnam_2021_b3_integrable_h_rot_ball (h : Plane → ℝ) (hh : ContDiff ℝ 2 h)
    (a : Plane) (r θ : ℝ) :
    Integrable (fun p : Plane => h (putnam_2021_b3_rot θ p))
      (volume.restrict (ball a r)) := by
  have hcont : Continuous (fun p : Plane => h (putnam_2021_b3_rot θ p)) :=
    hh.continuous.comp (putnam_2021_b3_rot θ).continuous
  have hloc : LocallyIntegrable (fun p : Plane => h (putnam_2021_b3_rot θ p))
      (volume : Measure Plane) := hcont.locallyIntegrable
  exact (hloc.integrableOn_isCompact (isCompact_closedBall a r)).mono_set ball_subset_closedBall

private lemma putnam_2021_b3_aestronglyMeasurable_h_rot (h : Plane → ℝ)
    (hh : ContDiff ℝ 2 h) (θ : ℝ) (μ : Measure Plane) :
    AEStronglyMeasurable (fun p : Plane => h (putnam_2021_b3_rot θ p)) μ := by
  exact (hh.continuous.comp (putnam_2021_b3_rot θ).continuous).aestronglyMeasurable

private lemma putnam_2021_b3_aestronglyMeasurable_rotDeriv (h : Plane → ℝ)
    (hh : ContDiff ℝ 2 h) (θ : ℝ) (μ : Measure Plane) :
    AEStronglyMeasurable (fun p : Plane => putnam_2021_b3_rotDeriv h θ p) μ := by
  have harg : Continuous (fun p : Plane => (θ, p)) := by
    exact continuous_const.prodMk continuous_id
  exact ((putnam_2021_b3_continuous_rotDeriv h hh).comp harg).aestronglyMeasurable

private lemma putnam_2021_b3_hasDerivAt_integral_rotDeriv (h : Plane → ℝ)
    (hh : ContDiff ℝ 2 h) (a : Plane) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => putnam_2021_b3_F h a r t)
      (putnam_2021_b3_G h a r θ) θ := by
  let μ : Measure Plane := putnam_2021_b3_diskMeasure a r
  have hF_meas : ∀ᶠ x in 𝓝 θ,
      AEStronglyMeasurable (fun p : Plane => h (putnam_2021_b3_rot x p)) μ := by
    exact Eventually.of_forall fun x => putnam_2021_b3_aestronglyMeasurable_h_rot h hh x μ
  have hF_int : Integrable (fun p : Plane => h (putnam_2021_b3_rot θ p)) μ := by
    simpa [μ, putnam_2021_b3_diskMeasure] using
      putnam_2021_b3_integrable_h_rot_ball h hh a r θ
  have hF'_meas : AEStronglyMeasurable
      (fun p : Plane => putnam_2021_b3_rotDeriv h θ p) μ :=
    putnam_2021_b3_aestronglyMeasurable_rotDeriv h hh θ μ
  have hK : IsCompact (closedBall θ 1 ×ˢ closedBall a r : Set (ℝ × Plane)) :=
    (isCompact_closedBall θ 1).prod (isCompact_closedBall a r)
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (putnam_2021_b3_continuous_rotDeriv h hh).continuousOn
  have h_bound : ∀ᵐ p ∂μ, ∀ x ∈ ball θ 1,
      ‖putnam_2021_b3_rotDeriv h x p‖ ≤ (fun _ : Plane => C) p := by
    rw [show μ = volume.restrict (ball a r) by rfl]
    rw [ae_restrict_iff' measurableSet_ball]
    exact ae_of_all (volume : Measure Plane) fun p hp x hx => by
      exact hC (x, p) ⟨ball_subset_closedBall hx, ball_subset_closedBall hp⟩
  haveI : IsFiniteMeasure μ := by
    simpa [μ, putnam_2021_b3_diskMeasure] using putnam_2021_b3_finite_restrict_ball a r
  have bound_integrable : Integrable (fun _ : Plane => C) μ := integrable_const C
  have h_diff : ∀ᵐ p ∂μ, ∀ x ∈ ball θ 1,
      HasDerivAt (fun x => h (putnam_2021_b3_rot x p))
        (putnam_2021_b3_rotDeriv h x p) x := by
    exact ae_of_all μ fun p x _hx => by
      have hdiff : DifferentiableAt ℝ h (putnam_2021_b3_rot x p) :=
        (hh.differentiable (by norm_num)) (putnam_2021_b3_rot x p)
      simpa [putnam_2021_b3_rotDeriv, Function.comp_def] using
        hdiff.hasFDerivAt.comp_hasDerivAt x (putnam_2021_b3_rot_hasDerivAt p x)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t p => h (putnam_2021_b3_rot t p))
    (F' := fun t p => putnam_2021_b3_rotDeriv h t p)
    (x₀ := θ) (s := ball θ 1) (bound := fun _ : Plane => C)
    (ball_mem_nhds θ zero_lt_one) hF_meas hF_int hF'_meas h_bound bound_integrable h_diff
  simpa [putnam_2021_b3_F, putnam_2021_b3_G, putnam_2021_b3_diskMeasure, μ] using hmain.2

private lemma putnam_2021_b3_center_dist (θ d : ℝ) (hd : 0 < d) :
    dist (putnam_2021_b3_rot θ (!₂[d, 0] : Plane)) 0 = d := by
  rw [← (putnam_2021_b3_rot θ).map_zero]
  rw [(putnam_2021_b3_rot θ).isometry.dist_eq]
  simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, abs_of_pos hd,
    Real.sqrt_sq_eq_abs]

abbrev putnam_2021_b3_solution : Prop := True
-- True
/--
Let $h(x,y)$ be a real-valued function that is twice continuously differentiable throughout $\mathbb{R}^2$, and define $\rho(x,y)=yh_x-xh_y$. Prove or disprove: For any positive constants $d$ and $r$ with $d>r$, there is a circle $\mathcal{S}$ of radius $r$ whose center is a distance $d$ away from the origin such that the integral of $\rho$ over the interior of $\mathcal{S}$ is zero.
-/
theorem putnam_2021_b3
  (rho : ((EuclideanSpace ℝ (Fin 2)) → ℝ) → (EuclideanSpace ℝ (Fin 2)) → ℝ)
  (rho_def : ∀ (h : (EuclideanSpace ℝ (Fin 2)) → ℝ) (p : EuclideanSpace ℝ (Fin 2)),
    rho h p = (p 1) *
      deriv (fun x' : ℝ => h !₂[x', p 1]) (p 0)
      - (p 0) * deriv (fun y' : ℝ => h !₂[p 0, y']) (p 1)) :
  (∀ h : (EuclideanSpace ℝ (Fin 2)) → ℝ, ContDiff ℝ 2 h →
    (∀ d > 0, ∀ r > 0, d > r → (∃ c : EuclideanSpace ℝ (Fin 2), dist c 0 = d ∧ (∫ p in (ball c r), rho h p) = 0)))
  ↔ putnam_2021_b3_solution := by
  constructor
  · intro _
    trivial
  · intro _ h hh d hd r _hr _hdr
    let a : Plane := !₂[d, 0]
    let T : ℝ := 2 * Real.pi
    let F : ℝ → ℝ := putnam_2021_b3_F h a r
    let G : ℝ → ℝ := putnam_2021_b3_G h a r
    have hTpos : 0 < T := by
      simpa [T] using Real.two_pi_pos
    have hFcont : ContinuousOn F (Set.Icc 0 T) := by
      intro θ _hθ
      exact ((by
        simpa [F] using putnam_2021_b3_hasDerivAt_integral_rotDeriv h hh a r θ) :
          HasDerivAt F (G θ) θ).continuousAt.continuousWithinAt
    have hFend : F 0 = F T := by
      simp [F, T, putnam_2021_b3_F, putnam_2021_b3_rot_two_pi]
    have hFderiv : ∀ θ ∈ Set.Ioo 0 T, HasDerivAt F (G θ) θ := by
      intro θ _hθ
      simpa [F, G] using putnam_2021_b3_hasDerivAt_integral_rotDeriv h hh a r θ
    obtain ⟨θ, _hθ, hGzero⟩ :=
      exists_hasDerivAt_eq_zero hTpos hFcont hFend hFderiv
    have hfixed : (∫ p in ball a r, rho h (putnam_2021_b3_rot θ p)) = 0 := by
      have hG_eq : G θ = -(∫ p in ball a r, rho h (putnam_2021_b3_rot θ p)) := by
        calc
          G θ = ∫ p in ball a r, putnam_2021_b3_rotDeriv h θ p := by
            rfl
          _ = ∫ p in ball a r, -rho h (putnam_2021_b3_rot θ p) := by
            refine setIntegral_congr_fun measurableSet_ball ?_
            intro p _hp
            exact putnam_2021_b3_rotDeriv_eq_neg_rho rho rho_def h hh p θ
          _ = -(∫ p in ball a r, rho h (putnam_2021_b3_rot θ p)) := by
            rw [integral_neg]
      have : -(∫ p in ball a r, rho h (putnam_2021_b3_rot θ p)) = 0 := by
        simpa [hG_eq] using hGzero
      exact neg_eq_zero.mp this
    let c : Plane := putnam_2021_b3_rot θ a
    refine ⟨c, ?_, ?_⟩
    · simpa [c, a] using putnam_2021_b3_center_dist θ d hd
    · have himage : putnam_2021_b3_rot θ '' ball a r = ball c r := by
        exact (putnam_2021_b3_rot θ).image_ball a r
      calc
        (∫ p in ball c r, rho h p) =
            ∫ p in putnam_2021_b3_rot θ '' ball a r, rho h p := by
          rw [himage]
        _ = ∫ p in ball a r, rho h (putnam_2021_b3_rot θ p) := by
          exact (putnam_2021_b3_rot θ).measurePreserving.setIntegral_image_emb
            (putnam_2021_b3_rot θ).toHomeomorph.measurableEmbedding (rho h) (ball a r)
        _ = 0 := hfixed
