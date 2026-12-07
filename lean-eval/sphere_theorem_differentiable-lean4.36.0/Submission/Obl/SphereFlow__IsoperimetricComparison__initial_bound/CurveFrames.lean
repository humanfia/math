import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameGeometry

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma hasDerivAt_scalar_comp_curve {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) t := by
  have hd := DFunLike.congr_fun (mvfderiv_comp t hf hγ) (1 : ℝ)
  rw [mvfderiv_eq_fderiv] at hd
  change fderiv ℝ (f ∘ γ) t 1 = mvfderiv I f (γ t) (mfderiv 𝓘(ℝ) I γ t 1) at hd
  rw [← hd]
  exact (hf.comp t hγ).differentiableAt.hasFDerivAt.hasDerivAt

noncomputable def frameLoop {U : Set M} (s : SurfaceFrame (I := I) U)
    (Z : (x : M) → TangentSpace I x) (γ : ℝ → M) (t : ℝ) : ℂ :=
  (inner ℝ (Z (γ t)) (s.first (γ t)) : ℝ) +
    (inner ℝ (Z (γ t)) (s.second (γ t)) : ℝ) * Complex.I

theorem contDiff_frameLoop {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ t, γ t ∈ U) :
    ContDiff ℝ ∞ (frameLoop s Z γ) := by
  have hA := ((contMDiffOn_inner_fields hU hZ s.smooth_first).comp_contMDiff hγ hγU).contDiff
  have hB := ((contMDiffOn_inner_fields hU hZ s.smooth_second).comp_contMDiff hγ hγU).contDiff
  exact (Complex.ofRealCLM.contDiff.comp hA).add
    ((Complex.ofRealCLM.contDiff.comp hB).mul contDiff_const)

theorem frameLoop_normSq (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) (Z : (x : M) → TangentSpace I x)
    (γ : ℝ → M) {t : ℝ} (ht : γ t ∈ U) :
    Complex.normSq (frameLoop s Z γ t) = inner ℝ (Z (γ t)) (Z (γ t)) := by
  rw [s.inner_eq hdim ht]
  simp [frameLoop, Complex.normSq_apply]

theorem frameLoop_ne_zero (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) (Z : (x : M) → TangentSpace I x)
    (γ : ℝ → M) {t : ℝ} (ht : γ t ∈ U) (hne : Z (γ t) ≠ 0) :
    frameLoop s Z γ t ≠ 0 := by
  intro h
  have hn := frameLoop_normSq hdim s Z γ ht
  rw [h, map_zero] at hn
  exact (real_inner_self_pos.mpr hne).ne' hn.symm

theorem frameLoop_logDerivative_im (hdim : Module.finrank ℝ E = 2)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ t, γ t ∈ U)
    (hvel : ∀ t, mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t)) (t : ℝ) :
    (deriv (frameLoop s Z γ) t / frameLoop s Z γ t).im =
      frameAngularDerivative s Z (γ t) (Z (γ t)) := by
  have hd (W : (x : M) → TangentSpace I x)
      (hW : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (W x)) U) :=
    hasDerivAt_scalar_comp_curve
      (((contMDiffOn_inner_fields hU hZ hW).contMDiffAt
        (hU.mem_nhds (hγU t))).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp))
  have hA := hd s.first s.smooth_first
  have hB := hd s.second s.smooth_second
  rw [hvel t] at hA hB
  have hD : HasDerivAt (frameLoop s Z γ)
      ((mvfderiv I (fun y => inner ℝ (Z y) (s.first y)) (γ t) (Z (γ t)) : ℝ) +
      (mvfderiv I (fun y => inner ℝ (Z y) (s.second y)) (γ t) (Z (γ t)) : ℝ) * Complex.I) t :=
    hA.ofReal_comp.add (hB.ofReal_comp.mul_const Complex.I)
  rw [hD.deriv, Complex.div_im, frameLoop_normSq hdim s Z γ (hγU t)]
  simp only [frameLoop, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one]
  unfold frameAngularDerivative
  ring

theorem frame_orientation_along_curve (hdim : Module.finrank ℝ E = 2)
    {U : Set M} (hU : IsOpen U) (s t : SurfaceFrame (I := I) U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ r, γ r ∈ U) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ r, frameDet s (γ r) (t.first (γ r)) (t.second (γ r)) = δ := by
  have hD : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => frameDet s x (t.first x) (t.second x)) U :=
    ((contMDiffOn_inner_fields hU t.smooth_first s.smooth_first).mul
      (contMDiffOn_inner_fields hU t.smooth_second s.smooth_second)).sub
      ((contMDiffOn_inner_fields hU t.smooth_first s.smooth_second).mul
        (contMDiffOn_inner_fields hU t.smooth_second s.smooth_first))
  have hc := (hD.comp_contMDiff hγ hγU).continuous
  have hs : EqOn ((fun r => frameDet s (γ r) (t.first (γ r)) (t.second (γ r))) ^ 2) 1 univ :=
    fun r _ => frameDet_frames_sq hdim s t (hγU r) (hγU r)
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hc.continuousOn hs with h | h
  · exact ⟨1, Or.inl rfl, fun r => h (mem_univ r)⟩
  · exact ⟨-1, Or.inr rfl, fun r => h (mem_univ r)⟩

noncomputable def frameLogPeriod {U : Set M} (s : SurfaceFrame (I := I) U)
    (Z : (x : M) → TangentSpace I x) (γ : ℝ → M) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), deriv (frameLoop s Z γ) t / frameLoop s Z γ t

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

noncomputable def correctedFramePeriod {U : Set M} (s : SurfaceFrame (I := I) U)
    (v : M → ℝ) (Z : (x : M) → TangentSpace I x) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), inner ℝ (poissonDual cov s v (γ t)) (Z (γ t))

theorem correctedFramePeriod_change (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s t : SurfaceFrame (I := I) U) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ r, γ r ∈ U)
    (hvel : ∀ r, mfderiv 𝓘(ℝ) I γ r 1 = Z (γ r))
    (hne : ∀ r, Z (γ r) ≠ 0) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      correctedFramePeriod cov s v Z γ - δ * correctedFramePeriod cov t v Z γ =
        (frameLogPeriod s Z γ).im - δ * (frameLogPeriod t Z γ).im := by
  obtain ⟨δ, hδ, he⟩ := frame_orientation_along_curve hdim hU s t hγ hγU
  have hα (r : SurfaceFrame (I := I) U) : Continuous
      (fun q => inner ℝ (poissonDual cov r v (γ q)) (Z (γ q))) :=
    ((contMDiffOn_inner_fields hU (contMDiffOn_poissonDual cov hU r hv) hZ).comp_contMDiff hγ hγU).continuous
  have hlog (r : SurfaceFrame (I := I) U) : Continuous
      (fun q => deriv (frameLoop r Z γ) q / frameLoop r Z γ q) := by
    have hs := (contDiff_frameLoop hU r hZ hγ hγU).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact hs.continuous_deriv_one.div hs.continuous
      (fun q => frameLoop_ne_zero hdim r Z γ (hγU q) (hne q))
  have him (r : SurfaceFrame (I := I) U) :
      (∫ q in (0 : ℝ)..(2 * Real.pi), deriv (frameLoop r Z γ) q / frameLoop r Z γ q).im =
      ∫ q in (0 : ℝ)..(2 * Real.pi), (deriv (frameLoop r Z γ) q / frameLoop r Z γ q).im :=
    (Complex.imCLM.intervalIntegral_comp_comm ((hlog r).intervalIntegrable _ _)).symm
  have hlogIm (r : SurfaceFrame (I := I) U) : Continuous
      (fun q => (deriv (frameLoop r Z γ) q / frameLoop r Z γ q).im) :=
    Complex.continuous_im.comp (hlog r)
  refine ⟨δ, hδ, ?_⟩
  unfold correctedFramePeriod frameLogPeriod
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub ((hα s).intervalIntegrable _ _)
    (((hα t).const_mul δ).intervalIntegrable _ _)]
  rw [him s, him t,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hlogIm s).intervalIntegrable _ _)
      (((hlogIm t).const_mul δ).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro q _
  have h := poissonDual_frame_change cov hdim hmet hU s t hZ (hγU q) (hne q) v (Z (γ q))
  rw [he q, ← frameLoop_logDerivative_im hdim hU s hZ hγ hγU hvel q,
    ← frameLoop_logDerivative_im hdim hU t hZ hγ hγU hvel q] at h
  exact h

/-- An odd tangent turn in each frame forces an even connection period. -/
theorem correctedFramePeriod_mod_four_pi (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s t : SurfaceFrame (I := I) U) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγU : ∀ r, γ r ∈ U)
    (hvel : ∀ r, mfderiv 𝓘(ℝ) I γ r 1 = Z (γ r))
    (hne : ∀ r, Z (γ r) ≠ 0)
    (hs : ∃ m : ℤ, frameLogPeriod s Z γ = ((2 * m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
    (ht : ∃ n : ℤ, frameLogPeriod t Z γ = ((2 * n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) :
    ∃ (δ : ℝ) (n : ℤ), (δ = 1 ∨ δ = -1) ∧
      correctedFramePeriod cov s v Z γ =
        δ * correctedFramePeriod cov t v Z γ + 4 * Real.pi * (n : ℝ) := by
  obtain ⟨δ, hδ, he⟩ := correctedFramePeriod_change cov hdim hmet hU s t hZ hv hγ hγU hvel hne
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  rw [hm, hn] at he
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add] at he
  push_cast at he
  norm_num at he
  rcases hδ with rfl | rfl
  · refine ⟨1, m - n, Or.inl rfl, ?_⟩
    push_cast
    linarith
  · refine ⟨-1, m + n + 1, Or.inr rfl, ?_⟩
    push_cast
    linarith

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
