-- Adapted from: here:o019
import Submission.Lib.FramedRampEstimate.CylinderDirac

/-! A maximum estimate for the physical spinor along a smooth solution of the
four-dimensional equations in temporal gauge. -/

noncomputable section

namespace Submission.Lib.FramedRampEstimate

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorMaximum Submission.Lib.ReebFlow
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

/-- First-order cylinder equations. The configuration stores the physical
spinor. The velocity and its spatial one-jet are the ordinary time derivatives. -/
structure ContinuationTrajectory (g : Background a c) (dh : TwoForm I (M := M)) (ρ : ℝ → ℝ) where
  field : ℝ → Configuration I M
  velocity : ℝ → M → Spinor
  continuous : Continuous (fun p : ℝ × M => (field p.1).spinor p.2)
  smooth : ∀ t, ContMDiff I 𝓘(ℝ, Spinor) ∞ (field t).spinor
  curvature : ∀ t, IsExteriorDerivative I (field t).potential (field t).curvature
  time_derivative : ∀ t x, HasDerivAt (fun z => (field z).spinor x) (velocity t x) t
  mixed_derivative : ∀ t x j, HasDerivAt (fun z => g.frame.deriv j (field z).spinor x)
    (g.frame.deriv j (velocity t) x) t
  spinor_eq : ∀ t x, velocity t x = -(g.frame.dirac (g.frame.components (field t).potential) (field t).spinor x)
  connection_eq : ∀ t x j, HasDerivAt (fun z => g.frame.components (field z).potential x j)
    (-magneticResidual g dh (ρ t) (field t) (field t).spinor x j) t

private theorem spinPair_time {s v : ℝ → Spinor} {t : ℝ} {w : Spinor}
    (hs : ∀ y, HasDerivAt s (v y) y) (hv : HasDerivAt v w t) :
    deriv (deriv (fun y => spinPair (s y) (s y))) t =
      2 * spinPair (v t) (v t) + 2 * spinPair w (s t) := by
  have hfirst : deriv (fun y => spinPair (s y) (s y)) = fun y => 2 * spinPair (v y) (s y) := by
    funext y
    have hd := ((spinPair.hasFDerivAt.comp_hasDerivAt y (hs y)).clm_apply (hs y)).deriv
    change deriv (fun y => spinPair (s y) (s y)) y = spinPair (v y) (s y) + spinPair (s y) (v y) at hd
    rw [hd, spinPair_comm (s y) (v y), two_mul]
  have hd := (((spinPair.hasFDerivAt.comp_hasDerivAt t hv).clm_apply (hs t)).const_mul 2).deriv
  simp only [Function.comp_apply] at hd
  rw [hfirst, hd]
  ring

private abbrev CylinderJet := SpinorJet × Spinor

private def cylinderError (f : Frame I M) (h : OneForm I (M := M)) (x : M) (J : CylinderJet) : Spinor :=
  diracRemainder f h x J.1 - diracCorrection f x J.2

omit [MeasurableSpace M] in
private theorem cylinderError_bound [CompleteSpace E] [CompactSpace M]
    (f : Frame I M) (h : OneForm I (M := M)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x J, ‖cylinderError f h x J‖ ≤ K * ‖J‖ := by
  let D := cylinderError f h
  have hR := (diracRemainder_continuous f h).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd) : Continuous (fun p : M × CylinderJet => (p.1, p.2.1)))
  have hZ := ((spinEval.continuous.comp ((smooth_diracCorrection f).continuous.comp continuous_fst)).clm_apply
    (continuous_snd.comp continuous_snd) : Continuous (fun p : M × CylinderJet => diracCorrection f p.1 p.2.2))
  have hc : Continuous (Function.uncurry D) := hR.sub hZ
  obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : CylinderJet) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hom (x : M) (t : ℝ) (J : CylinderJet) : D x (t • J) = t • D x J := by
    change diracRemainder f h x (t • J.1) - diracCorrection f x (t • J.2) = _
    rw [diracRemainder_homogeneous, map_real_smul _ (diracCorrection f x).continuous]
    simp [D, cylinderError, smul_sub]
  refine ⟨max 0 B, le_max_left .., fun x J => ?_⟩
  by_cases hJ : J = 0
  · subst J
    simpa using congrArg norm (hom x 0 0) |>.le
  let unit := ‖J‖⁻¹ • J
  have hnorm : ‖unit‖ = 1 := by simp [unit, norm_smul, hJ]
  have he : ‖J‖ • unit = J := by simp [unit, smul_smul, hJ]
  have h := hB (x, unit) ⟨mem_univ x, by simpa [dist_zero_right, mem_closedBall] using hnorm.le⟩
  change ‖D x unit‖ ≤ B at h
  calc
    _ = ‖‖J‖ • D x unit‖ := congrArg norm ((congrArg (D x) he.symm).trans (hom x _ unit))
    _ = ‖D x unit‖ * ‖J‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_max_right ..)) (norm_nonneg _)

private theorem contact_spin_pair (n : Fin 3 → ℝ) (s : Spinor) (hn : ∑ j, n j ^ 2 = 1) :
    |spinPair (spinCliffImag n s) s| ≤ spinPair s s := by
  have h (j : Fin 3) : spinPair (imagCoeff (n j) • cliffL j s) s = -(n j * moment j s) := by
    simp [spinPair_value, imagCoeff_apply, moment, realPair, Complex.add_re, Complex.mul_re,
      Complex.mul_im, smul_eq_mul]
    ring
  simp only [spinCliffImag, sum_apply, smul_apply, map_sum, h, Finset.sum_neg_distrib, abs_neg]
  rw [spinPair_value]
  exact moment_contraction_le n hn s

private theorem jet_norm_bound (s : Spinor) (v : Fin 3 → Spinor) (q : Spinor) :
    ‖((s, v), q)‖ ≤ Real.sqrt (spinPair s s) +
      Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q) := by
  let G := Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q)
  have hv (j) : spinPair (v j) (v j) ≤ ∑ i, spinPair (v i) (v i) :=
    Finset.single_le_sum (fun i _ => spinPair_nonneg (v i)) (Finset.mem_univ j)
  have hvs : 0 ≤ ∑ i, spinPair (v i) (v i) := Finset.sum_nonneg fun _ _ => spinPair_nonneg _
  have hq : ‖q‖ ≤ G := (spin_norm_le q).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left hvs))
  have hvg : ‖v‖ ≤ G := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
    (spin_norm_le _).trans (Real.sqrt_le_sqrt ((hv j).trans (le_add_of_nonneg_right (spinPair_nonneg _))))
  change max (max ‖s‖ ‖v‖) ‖q‖ ≤ _
  rw [max_le_iff, max_le_iff]
  exact ⟨⟨(spin_norm_le _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),
    hvg.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩,
    hq.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]

/-- Uniform scalar differential inequality on the continuation cylinder. The
constant depends only on the prescribed geometry and the fixed perturbation. -/
theorem trajectory_length_inequality (g : Background a c) (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)} (_ : IsExteriorDerivative I h dh)
      {ρ : ℝ → ℝ} (V : ContinuationTrajectory g dh ρ) (t : ℝ) (x : M),
      let z (t : ℝ) (x : M) := spinPair ((V.field t).spinor x) ((V.field t).spinor x)
      z t x * (z t x - (2 * |ρ t| + C)) ≤
        deriv (deriv (fun y => z y x)) t + frameScalarLap g.frame (z t) x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, hK, herror⟩ := cylinderError_bound g.frame h
  refine ⟨4 * K + 4 * K ^ 2, by positivity, ?_⟩
  intro dh hh ρ V t x
  let f := g.frame
  let s (y : ℝ) := (V.field y).spinor
  let q := V.velocity t x
  let b := f.components (V.field t).potential
  let v (j : Fin 3) := spinCov f b j (s t) x
  let z := spinPair (s t x) (s t x)
  let J : CylinderJet := ((s t x, v), q)
  let G := Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q)
  let e := cylinderError f h x J
  let m := spinPair (spinCliffImag (f.components a x) (s t x)) (s t x)
  have hhs := V.smooth t
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j) :=
    contMDiff_oneForm_apply (V.field t).potential (f.vec j)
  have hd : ContMDiff I 𝓘(ℝ, Spinor) ∞ (f.dirac b (s t)) := by
    simp_rw [funext (dirac_decomposition f b (s t))]
    exact (ContMDiff.sum fun j _ => ((cliffL j).restrictScalars ℝ).contDiff.contMDiff.comp
      (spinCov_smooth f hb hhs j)).add (spinEval_smooth (smooth_diracCorrection f) hhs)
  have hη : ContMDiff I 𝓘(ℝ, Spinor) ∞ (V.velocity t) := by
    rw [funext (V.spinor_eq t)]
    exact hd.neg
  let w := deriv (fun y => V.velocity y x) t
  have hacc := spinor_acceleration g dh ρ V.field s V.velocity V.time_derivative V.spinor_eq t x
    (V.mixed_derivative t x) (V.connection_eq t x) hη
  have htime := spinPair_time (s := fun y => s y x) (v := fun y => V.velocity y x)
    (fun y => V.time_derivative y x) hacc.differentiableAt.hasDerivAt
  change deriv (deriv (fun y => spinPair (s y x) (s y x))) t =
    2 * spinPair q q + 2 * spinPair w (s t x) at htime
  have hspace := spinPair_laplacian f b hb hhs x
  have hsq := cylinder_spinor_equation g hh (ρ t) (V.field t) (V.curvature t) hhs x w hacc.deriv
  have hdir : f.dirac b (s t) x = -q := by dsimp [q]; rw [V.spinor_eq, neg_neg]
  have he : spinRoughLap f b (s t) x + w =
      (z / 2) • (s t x) + ρ t • spinCliffImag (f.components a x) (s t x) + e := by
    change spinRoughLap f b (s t) x + w = _ +
      (diracRemainder f h x (s t x, v) - diracCorrection f x q)
    rw [hsq]
    change _ + diracCorrection f x (f.dirac b (s t) x) = _
    rw [hdir, map_neg]
    dsimp only [v, z, f, s, b]
    abel
  have hp := congrArg (fun U : Spinor => spinPair U (s t x)) he
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hp
  change spinPair (spinRoughLap f b (s t) x) (s t x) + spinPair w (s t x) =
    z / 2 * z + ρ t * m + spinPair e (s t x) at hp
  have hz : 0 ≤ z := spinPair_nonneg _
  have hG : G ^ 2 = (∑ j, spinPair (v j) (v j)) + spinPair q q :=
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => spinPair_nonneg _) (spinPair_nonneg _))
  have hm : -(ρ t * m) ≤ |ρ t| * z := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (contact_spin_pair _ _ (g.unit x)) (abs_nonneg _)
  have hJ : ‖e‖ ≤ K * (Real.sqrt z + G) := (herror x J).trans
    (mul_le_mul_of_nonneg_left (jet_norm_bound (s t x) v q) hK)
  have herr : -spinPair e (s t x) ≤ 2 * (K * (Real.sqrt z + G)) * Real.sqrt z :=
    (neg_le_abs _).trans ((spinPair_bound _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) (spin_norm_le _) (norm_nonneg _)
        (by positivity)))
  change z * (z - (2 * |ρ t| + _)) ≤ deriv (deriv (fun y => spinPair (s y x) (s y x))) t + _
  rw [htime, hspace]
  change _ ≤ 2 * spinPair q q + 2 * spinPair w (s t x) +
    (2 * (∑ j, spinPair (v j) (v j)) + 2 * spinPair (spinRoughLap f b (s t) x) (s t x))
  have h1 : K * (Real.sqrt z)^2 = K * z := by rw [Real.sq_sqrt hz]
  have h2 : K^2 * (Real.sqrt z)^2 = K^2 * z := by rw [Real.sq_sqrt hz]
  nlinarith only [hG, hp, hm, herr, h1, h2, sq_nonneg (G - 2 * K * Real.sqrt z), sq_nonneg G]

private theorem time_second_deriv_nonpos {z : ℝ → ℝ} {t : ℝ} (h : IsLocalMax z t)
    (hc : ContinuousAt z t) : deriv (deriv z) t ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : z =ᶠ[𝓝 t] fun _ => z t := (h.and hl).mono fun _ hx => le_antisymm hx.1 hx.2
  exact hp.ne' (by simpa only [deriv_const'] using he.deriv.deriv_eq)

/-- On a compact time interval the physical spinor square is bounded by its
endpoint bound and `2 sup |ρ| + C`, uniformly over all solutions. -/
theorem trajectory_spinor_bound [T2Space M] (g : Background a c) (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)} (_ : IsExteriorDerivative I h dh)
      {ρ : ℝ → ℝ} (V : ContinuationTrajectory g dh ρ) (t₀ t₁ L B : ℝ),
      (∀ t ∈ Icc t₀ t₁, |ρ t| ≤ L) →
      (∀ x, realPair ((V.field t₀).spinor x) ((V.field t₀).spinor x) ≤ B) →
      (∀ x, realPair ((V.field t₁).spinor x) ((V.field t₁).spinor x) ≤ B) →
      ∀ t ∈ Icc t₀ t₁, ∀ x, realPair ((V.field t).spinor x) ((V.field t).spinor x) ≤ max B (2 * L + C) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hineq⟩ := trajectory_length_inequality g h
  refine ⟨C, hC, ?_⟩
  intro dh hh ρ V t₀ t₁ L B hL hleft hright t ht x
  let z (t : ℝ) (x : M) := spinPair ((V.field t).spinor x) ((V.field t).spinor x)
  have hz : Continuous (Function.uncurry z) := (spinPair.continuous.comp V.continuous).clm_apply V.continuous
  have htx : (t, x) ∈ Icc t₀ t₁ ×ˢ (univ : Set M) := ⟨ht, mem_univ x⟩
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_, htx⟩ hz.continuousOn
  rw [← spinPair_value]
  apply (hmax htx).trans
  change z s y ≤ _
  have hs : s ∈ Icc t₀ t₁ := hsy.1
  rcases hs.1.eq_or_lt with h₀ | h₀
  · subst s; exact ((spinPair_value _ _).le.trans (hleft y)).trans (le_max_left ..)
  rcases hs.2.eq_or_lt with h₁ | h₁
  · subst s; exact ((spinPair_value _ _).le.trans (hright y)).trans (le_max_left ..)
  change ∀ ⦃p : ℝ × M⦄, p ∈ Icc t₀ t₁ ×ˢ (univ : Set M) → z p.1 p.2 ≤ z s y at hmax
  have hat (u : ℝ) (hu : u ∈ Icc t₀ t₁) (p : M) : z u p ≤ z s y :=
    @hmax (u, p) ⟨hu, mem_univ p⟩
  have hxs : IsLocalMax (z s) y := Eventually.of_forall (hat s hs)
  have hts : IsLocalMax (fun s' => z s' y) s := by
    filter_upwards [Icc_mem_nhds h₀ h₁] with s' hs'
    exact hat s' hs' y
  have hxΔ := frameScalarLap_nonpos g.frame (spinPair_smooth (V.smooth s) (V.smooth s)) hxs
  have htΔ := time_second_deriv_nonpos hts (hz.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousAt
  have h := (hineq hh V s y).trans (add_nonpos htΔ hxΔ)
  change z s y * (z s y - (2 * |ρ s| + C)) ≤ 0 at h
  have hb : z s y ≤ 2 * |ρ s| + C := by
    by_contra! hgt
    exact (not_lt_of_ge h) (mul_pos (lt_of_le_of_lt (by positivity) hgt) (sub_pos.mpr hgt))
  exact hb.trans ((by linarith [hL s hs] : 2 * |ρ s| + C ≤ 2 * L + C).trans (le_max_right ..))

private theorem quadratic_touch {f : ℝ → ℝ} (hf : Differentiable ℝ f) {s t ε : ℝ} (hε : 0 ≤ ε)
    (hm : IsLocalMax (fun y => f y - ε * (y-t)^2) s) : deriv (deriv f) s ≤ 2*ε := by
  by_contra! h
  have hdiff := differentiableAt_of_deriv_ne_zero (lt_of_le_of_lt (by positivity) h).ne'
  have hquad (u : ℝ) : HasDerivAt (fun y => ε*(y-t)^2) (2*ε*(u-t)) u := by
    convert ((((hasDerivAt_id u).sub_const t).pow 2).const_mul ε) using 1
    · rfl
    · simp
      ring
  have hD : deriv (fun y => f y - ε*(y-t)^2) = fun y => deriv f y - 2*ε*(y-t) :=
    funext fun y => ((hf y).hasDerivAt.sub (hquad y)).deriv
  have hDD := (hdiff.hasDerivAt.sub (((hasDerivAt_id s).sub_const t).const_mul (2*ε))).deriv
  have hz := time_second_deriv_nonpos hm ((hf s).continuousAt.sub (hquad s).continuousAt)
  rw [hD] at hz
  change deriv (fun y => deriv f y - 2*ε*(y-t)) s = deriv (deriv f) s - 2*ε*1 at hDD
  rw [hDD] at hz
  linarith

/-- Every individually bounded entire trajectory obeys the same pointwise bound
at bounded scales. The proof slides a quadratic temporal barrier, so the bound
is independent of the endpoints and of the original bound for the trajectory. -/
theorem entire_trajectory_spinor_bound [T2Space M] (g : Background a c) (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)} (_ : IsExteriorDerivative I h dh)
      {ρ : ℝ → ℝ} (V : ContinuationTrajectory g dh ρ) (L : ℝ), (∀ t, |ρ t| ≤ L) →
      (∃ B : ℝ, ∀ t x, realPair ((V.field t).spinor x) ((V.field t).spinor x) ≤ B) →
      ∀ t x, realPair ((V.field t).spinor x) ((V.field t).spinor x) ≤ 2 * L + C := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hineq⟩ := trajectory_length_inequality g h
  refine ⟨C, hC, ?_⟩
  intro dh hh ρ V L hL hB t x
  obtain ⟨B, hB⟩ := hB
  let z (t : ℝ) (y : M) := spinPair ((V.field t).spinor y) ((V.field t).spinor y)
  have hz : Continuous (Function.uncurry z) := (spinPair.continuous.comp V.continuous).clm_apply V.continuous
  rw [← spinPair_value]
  change z t x ≤ 2 * L + C
  by_contra! hgt
  let Λ := 2 * L + C
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; linarith [(abs_nonneg _).trans (hL t)]
  have hpos : 0 < z t x := lt_of_le_of_lt hΛ hgt
  let ε := z t x * (z t x - Λ) / 4
  have hε : 0 < ε := div_pos (mul_pos hpos (sub_pos.mpr hgt)) (by norm_num)
  let R := Real.sqrt ((|B|+1)/ε)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRQ : ε * R^2 = |B|+1 := by dsimp [R]; rw [Real.sq_sqrt (by positivity)]; field_simp
  let w (u : ℝ) (y : M) := z u y - ε * (u-t)^2
  have hw : Continuous (Function.uncurry w) := hz.sub (continuous_const.mul ((continuous_fst.sub continuous_const).pow 2))
  have htx : (t,x) ∈ Icc (t-R) (t+R) ×ˢ (univ : Set M) := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  obtain ⟨⟨u, y⟩, hmem, hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_, htx⟩ hw.continuousOn
  change ∀ ⦃p : ℝ × M⦄, p ∈ Icc (t-R) (t+R) ×ˢ (univ : Set M) → w p.1 p.2 ≤ w u y at hm
  have hcompare : z t x ≤ w u y := by simpa [w] using hm htx
  have hBnd : z u y ≤ B := (spinPair_value _ _).le.trans (hB u y)
  have hinside : u ∈ Ioo (t-R) (t+R) := by
    have hb := le_abs_self B
    have hu : u ∈ Icc (t-R) (t+R) := hmem.1
    rcases hu.1.eq_or_lt with he | hl
    · rw [← he] at hcompare hBnd
      simp only [w, sub_sub_cancel_left, neg_sq, hRQ] at hcompare
      linarith
    rcases hu.2.eq_or_lt with he | hr
    · rw [he] at hcompare hBnd
      simp only [w, add_sub_cancel_left, hRQ] at hcompare
      linarith
    exact ⟨hl, hr⟩
  have hspace : IsLocalMax (z u) y := Eventually.of_forall fun y' => by
    have h := @hm (u,y') ⟨hmem.1, mem_univ _⟩
    exact (sub_le_sub_iff_right _).mp h
  have htime : IsLocalMax (fun y' => z y' y - ε * (y'-t)^2) u := by
    filter_upwards [Icc_mem_nhds hinside.1 hinside.2] with u' hu'
    exact @hm (u',y) ⟨hu', mem_univ _⟩
  have hdiff (u' : ℝ) : DifferentiableAt ℝ (fun s => z s y) u' :=
    ((spinPair.hasFDerivAt.comp_hasDerivAt u' (V.time_derivative u' y)).clm_apply (V.time_derivative u' y)).differentiableAt
  have hΔt := quadratic_touch hdiff hε.le htime
  have hΔx := frameScalarLap_nonpos g.frame (spinPair_smooth (V.smooth u) (V.smooth u)) hspace
  have hsu := (hineq hh V u y).trans (add_le_add hΔt hΔx)
  change z u y * (z u y - (2 * |ρ u| + C)) ≤ 2*ε + 0 at hsu
  have hzu : z t x ≤ z u y := hcompare.trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg _)))
  have hprod : z t x * (z t x - Λ) ≤ z u y * (z u y - (2 * |ρ u| + C)) :=
    mul_le_mul hzu (by dsimp [Λ]; linarith [hL u]) (sub_nonneg.mpr hgt.le) (hpos.le.trans hzu)
  have he : z t x * (z t x - Λ) = 4*ε := by dsimp [ε]; ring
  linarith only [he, hsu, hprod, hε]

end Submission.Lib.FramedRampEstimate
