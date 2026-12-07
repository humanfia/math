import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic

/-!
# Auxiliary Euclidean lemmas for `Sys/Euclid.lean`

`d`-dimensional version of `An/EuclidAux.lean` (o071). Generic facts used to prove the statements
of `Sys/Euclid.lean`: a weighted Cauchy–Schwarz inequality, convolution with a kernel (`kc`), the
`d`-dimensional Sobolev inequality `sobolevNd_aux` (by induction on the dimension on `Fin n → ℝ`,
iterating the one-dimensional fundamental theorem of calculus and Fubini), the rescaled
normalized bump `mollA`, the `L²` modulus of continuity of a `C¹` compactly supported function,
and bounds on iterated derivatives of convolutions.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Convolution

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.EuclidAux

variable {d : ℕ}

/-- Weighted Cauchy–Schwarz inequality. -/
theorem wcs {α : Type*} [MeasurableSpace α] {μ : Measure α} (k f : α → ℝ) (hk : ∀ x, 0 ≤ k x)
    (h1 : Integrable k μ) (h2 : Integrable (fun x => k x * f x) μ)
    (h3 : Integrable (fun x => k x * f x ^ 2) μ) :
    (∫ x, k x * f x ∂μ) ^ 2 ≤ (∫ x, k x ∂μ) * ∫ x, k x * f x ^ 2 ∂μ := by
  set a := ∫ x, k x ∂μ
  set b := ∫ x, k x * f x ∂μ
  set c := ∫ x, k x * f x ^ 2 ∂μ
  have key : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * b) * t + c := by
    intro t
    have hnn : 0 ≤ ∫ x, k x * (f x - t) ^ 2 ∂μ :=
      integral_nonneg (fun x => mul_nonneg (hk x) (sq_nonneg _))
    have hexp : ∫ x, k x * (f x - t) ^ 2 ∂μ = c - 2 * t * b + t ^ 2 * a := by
      have : (fun x => k x * (f x - t) ^ 2) =
          fun x => (k x * f x ^ 2 - (2 * t) * (k x * f x)) + t ^ 2 * k x := by
        ext x; ring
      have i1 : Integrable (fun x => k x * f x ^ 2 - (2 * t) * (k x * f x)) μ :=
        h3.sub (h2.const_mul _)
      have i2 : Integrable (fun x => t ^ 2 * k x) μ := h1.const_mul _
      rw [this, integral_add i1 i2, integral_sub h3 (h2.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [hexp] at hnn
    nlinarith [hnn]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

/-- Convolution with a kernel. -/
noncomputable def kc (k f : Rn d → ℝ) (z : Rn d) : ℝ := ∫ y, k (z - y) * f y

theorem kc_eq (k f : Rn d → ℝ) : kc k f = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) := by
  ext z
  rw [convolution_lsmul_swap]
  simp [kc, smul_eq_mul]

theorem hcs_comp_sub {k : Rn d → ℝ} (hk : HasCompactSupport k) (z : Rn d) :
    HasCompactSupport (fun y => k (z - y)) :=
  hk.comp_homeomorph (Homeomorph.subLeft z)

theorem integrable_kmul {k f : Rn d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : Continuous f) (z : Rn d) : Integrable (fun y => k (z - y) * f y) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact (hcs_comp_sub hkc z).mul_right

theorem kc_sq_le {k f : Rn d → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hf : Continuous f) (z : Rn d) :
    (kc k f z) ^ 2 ≤ (∫ y, k y) * kc k (fun y => f y ^ 2) z := by
  have h := wcs (μ := volume) (fun y => k (z - y)) f (fun y => hk0 _)
    ((hk.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hcs_comp_sub hkc z))
    (integrable_kmul hk hkc hf z) (integrable_kmul hk hkc (hf.pow 2) z)
  have e : ∫ y, k (z - y) = ∫ y, k y := integral_sub_left_eq_self k volume z
  rw [e] at h
  exact h

theorem kc_continuous {k f : Rn d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : Continuous f) : Continuous (kc k f) := by
  rw [kc_eq]
  exact hkc.continuous_convolution_left _ hk hf.locallyIntegrable

theorem kc_hasCompactSupport {k f : Rn d → ℝ} (hkc : HasCompactSupport k)
    (hfc : HasCompactSupport f) : HasCompactSupport (kc k f) := by
  rw [kc_eq]
  exact hkc.convolution _ hfc

theorem integral_kc {k f : Rn d → ℝ} (hk : Integrable k) (hf : Integrable f) :
    ∫ z, kc k f z = (∫ z, k z) * ∫ z, f z := by
  rw [kc_eq, integral_convolution _ hk hf]
  simp

theorem hcs_sq {f : Rn d → ℝ} (hfc : HasCompactSupport f) : HasCompactSupport (fun y => f y ^ 2) :=
  hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

theorem integral_kc_sq_le {k f : Rn d → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ z, (kc k f z) ^ 2 ≤ (∫ z, k z) ^ 2 * ∫ z, f z ^ 2 := by
  have hI : Integrable (fun z => (∫ y, k y) * kc k (fun y => f y ^ 2) z) := by
    apply Integrable.const_mul
    exact (kc_continuous hk hkc (hf.pow 2)).integrable_of_hasCompactSupport
      (kc_hasCompactSupport hkc (hcs_sq hfc))
  calc ∫ z, (kc k f z) ^ 2 ≤ ∫ z, (∫ y, k y) * kc k (fun y => f y ^ 2) z :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hI
          (Eventually.of_forall fun z => kc_sq_le hk0 hk hkc hf z)
    _ = (∫ y, k y) * ((∫ y, k y) * ∫ y, f y ^ 2) := by
        have hf2 : Integrable (fun y => f y ^ 2) :=
          (hf.pow 2).integrable_of_hasCompactSupport (hcs_sq hfc)
        rw [integral_const_mul, integral_kc (hk.integrable_of_hasCompactSupport hkc) hf2]
    _ = (∫ z, k z) ^ 2 * ∫ z, f z ^ 2 := by ring

/-- One-dimensional estimate. -/
theorem abs_le_integral_abs_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hi : Integrable f') {a x : ℝ} (hax : a ≤ x) (ha : f a = 0) : |f x| ≤ ∫ t, |f' t| := by
  have h1 : ∫ t in a..x, f' t = f x - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) hi.intervalIntegrable
  rw [ha, sub_zero] at h1
  rw [← h1]
  calc |∫ t in a..x, f' t| ≤ ∫ t in a..x, |f' t| :=
        intervalIntegral.abs_integral_le_integral_abs hax
    _ = ∫ t in Ioc a x, |f' t| := intervalIntegral.integral_of_le hax
    _ ≤ ∫ t, |f' t| := setIntegral_le_integral hi.abs (Eventually.of_forall fun t => abs_nonneg _)

/-! ### The `d`-dimensional Sobolev inequality -/

/-- `x ↦ Fin.cons 0 x` as a continuous linear map. -/
noncomputable def consL (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.cons (0 : (Fin n → ℝ) →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j))

theorem consL_apply (n : ℕ) (x : Fin n → ℝ) : consL n x = Fin.cons 0 x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consL]

theorem consL_single (n : ℕ) (j : Fin n) :
    consL n (Pi.single j 1) = Pi.single j.succ 1 := by
  rw [consL_apply]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases hk : k = j
    · subst hk; simp
    · simp [hk, Fin.succ_inj]

theorem norm_le_norm_cons {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    ‖x‖ ≤ ‖(Fin.cons s x : Fin (n + 1) → ℝ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have := norm_le_pi_norm (Fin.cons s x : Fin (n + 1) → ℝ) j.succ
  simpa using this

theorem abs_le_norm_cons {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    |s| ≤ ‖(Fin.cons s x : Fin (n + 1) → ℝ)‖ := by
  have := norm_le_pi_norm (Fin.cons s x : Fin (n + 1) → ℝ) 0
  simpa using this

theorem hasDerivAt_cons {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.cons s x : Fin (n + 1) → ℝ)) (Pi.single 0 1) s := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hasDerivAt_id' s
  · simpa using hasDerivAt_const s (x j)

/-- The Sobolev inequality on `Fin n → ℝ`, at the origin: a compactly supported `Cⁿ` function is
bounded by the integral of its mixed derivative `∂₀ ⋯ ∂ₙ₋₁`. Induction on `n`: the slice
`x ↦ f (Fin.cons 0 x)` handles `∂₁ ⋯ ∂ₙ`, the fundamental theorem of calculus in the first
coordinate handles `∂₀`, and Fubini puts the integrals together. -/
theorem sob_pi : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ContDiff ℝ n f → HasCompactSupport f →
    |f 0| ≤ ∫ x, |iteratedFDeriv ℝ n f x (fun j => Pi.single j 1)| := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), integral_dirac]
    simp
  | succ n ih =>
    intro f hf hfc
    set φ : (Fin (n + 1) → ℝ) → ℝ := fun x =>
      iteratedFDeriv ℝ n f x (fun j => Pi.single j.succ 1) with hφ
    set ψ : (Fin (n + 1) → ℝ) → ℝ := fun x =>
      iteratedFDeriv ℝ (n + 1) f x (fun j => Pi.single j 1) with hψ
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    have hφc : ContDiff ℝ 1 φ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin (n + 1) → ℝ) ℝ
        (fun j => Pi.single j.succ 1)).contDiff.comp hD
    have hφd : Differentiable ℝ φ := hφc.differentiable (by simp)
    have hψeq : ∀ x, fderiv ℝ φ x (Pi.single 0 1) = ψ x := by
      intro x
      have hdx : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := hD.differentiable (by simp) x
      show fderiv ℝ φ x (Pi.single 0 1) = iteratedFDeriv ℝ (n + 1) f x (fun j => Pi.single j 1)
      rw [hdx.iteratedFDeriv_succ_apply_left']
      rfl
    have hψc : Continuous ψ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) ℝ
        (fun j => Pi.single j 1)).continuous.comp (hf.continuous_iteratedFDeriv le_rfl)
    -- vanishing outside a ball
    obtain ⟨R0, hR0⟩ := hfc.isCompact.isBounded.subset_closedBall 0
    set R := max R0 0 with hRdef
    have hRnn : 0 ≤ R := le_max_right _ _
    have hvan : ∀ y, R < ‖y‖ → y ∉ tsupport f := by
      intro y hy hy'
      have := hR0 hy'
      rw [mem_closedBall, dist_zero_right] at this
      have := le_max_left R0 0
      linarith
    have hfv : ∀ y, R < ‖y‖ → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hvan y hy)
    have hφv : ∀ y, R < ‖y‖ → φ y = 0 := by
      intro y hy
      have : iteratedFDeriv ℝ n f y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h' => hvan y hy (tsupport_iteratedFDeriv_subset n h'))
      simp [hφ, this]
    have hψv : ∀ y, R < ‖y‖ → ψ y = 0 := by
      intro y hy
      have : iteratedFDeriv ℝ (n + 1) f y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h' => hvan y hy (tsupport_iteratedFDeriv_subset (n + 1) h'))
      simp [hψ, this]
    have hψcs : HasCompactSupport ψ := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin (n + 1) → ℝ) R)
      intro y hy
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact hψv y hy
    have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψcs
    -- the slice through the origin orthogonal to the first coordinate
    set g : (Fin n → ℝ) → ℝ := f ∘ consL n with hgdef
    have hg : ContDiff ℝ n g := hfn.comp (consL n).contDiff
    have hgc : HasCompactSupport g := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin n → ℝ) R)
      intro y hy
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      simp only [hgdef, Function.comp_apply, consL_apply]
      exact hfv _ (lt_of_lt_of_le hy (norm_le_norm_cons 0 y))
    have hg0 : g 0 = f 0 := by simp [hgdef]
    have hgD : ∀ x, iteratedFDeriv ℝ n g x (fun j => Pi.single j 1) = φ (Fin.cons 0 x) := by
      intro x
      rw [hgdef, (consL n).iteratedFDeriv_comp_right hfn x le_rfl,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, consL_apply]
      simp only [hφ, consL_single]
    have hIH := ih g hg hgc
    rw [hg0] at hIH
    simp only [hgD] at hIH
    -- the one-dimensional step in the first coordinate
    have h1D : ∀ x : Fin n → ℝ, |φ (Fin.cons 0 x)| ≤ ∫ s, |ψ (Fin.cons s x)| := by
      intro x
      have hderiv : ∀ s, HasDerivAt (fun s => φ (Fin.cons s x)) (ψ (Fin.cons s x)) s := by
        intro s
        have := (hφd _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_cons x s)
        rwa [hψeq] at this
      have hcs1 : HasCompactSupport (fun s => ψ (Fin.cons s x : Fin (n + 1) → ℝ)) := by
        apply HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc
        intro s hs
        apply hψv
        have : R < |s| := by
          simp only [mem_Icc, not_and_or, not_le] at hs
          rcases hs with h | h
          · exact lt_abs.2 (Or.inr (by linarith))
          · exact lt_abs.2 (Or.inl h)
        exact lt_of_lt_of_le this (abs_le_norm_cons s x)
      have hint : Integrable (fun s => ψ (Fin.cons s x : Fin (n + 1) → ℝ)) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ hcs1
        exact hψc.comp (by fun_prop)
      refine abs_le_integral_abs_deriv hderiv hint (a := -(R + 1)) (x := 0) (by linarith) ?_
      apply hφv
      have := abs_le_norm_cons (-(R + 1)) x
      rw [abs_neg, abs_of_pos (by linarith)] at this
      linarith
    -- Fubini
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hedef
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hesymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
      intro p
      simp [hedef, MeasurableEquiv.piFinSuccAbove_symm_apply]
      try rfl
    have hψi2 : Integrable (fun p : ℝ × (Fin n → ℝ) => |ψ (Fin.cons p.1 p.2)|)
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      have := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hψi.abs
      simp only [Function.comp_def, hesymm] at this
      exact this
    have hFub : ∫ x, |ψ x| = ∫ x : Fin n → ℝ, ∫ s, |ψ (Fin.cons s x)| := by
      rw [← he.symm.integral_comp' (fun x => |ψ x|)]
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) =
        (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) from rfl]
      rw [integral_prod_symm _ (by simpa [hesymm] using hψi2)]
      simp only [hesymm]
    have hInt : Integrable (fun x : Fin n → ℝ => ∫ s, |ψ (Fin.cons s x)|) :=
      hψi2.integral_prod_right
    calc |f 0| ≤ ∫ x, |φ (Fin.cons 0 x)| := hIH
      _ ≤ ∫ x : Fin n → ℝ, ∫ s, |ψ (Fin.cons s x)| :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hInt
            (Eventually.of_forall h1D)
      _ = ∫ x, |ψ x| := hFub.symm

/-- The `d`-dimensional Sobolev inequality: a compactly supported `C^d` function on `Rn d` is
bounded by the integral of its mixed derivative `∂₀ ⋯ ∂_{d-1}`. -/
theorem sobolevNd_aux (h : Rn d → ℝ) (hh : ContDiff ℝ d h) (hc : HasCompactSupport h)
    (z : Rn d) : |h z| ≤ ∫ y, |iteratedFDeriv ℝ d h y (fun m => eb m)| := by
  set E : (Fin d → ℝ) →L[ℝ] Rn d :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm : (Fin d → ℝ) →L[ℝ] Rn d) with hE
  set hz : Rn d → ℝ := fun y => h (y + z) with hhz
  have hhzc : ContDiff ℝ d hz := hh.comp (contDiff_id.add contDiff_const)
  set f : (Fin d → ℝ) → ℝ := hz ∘ E with hfdef
  have hf : ContDiff ℝ d f := hhzc.comp E.contDiff
  have hfc : HasCompactSupport f :=
    (hc.comp_homeomorph (Homeomorph.addRight z)).comp_homeomorph
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph
  have h1 := sob_pi d f hf hfc
  have hf0 : f 0 = h z := by simp [hfdef, hhz]
  have hfD : ∀ x, iteratedFDeriv ℝ d f x (fun j => Pi.single j 1) =
      iteratedFDeriv ℝ d h (E x + z) (fun m => eb m) := by
    intro x
    rw [hfdef, E.iteratedFDeriv_comp_right hhzc x le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hhz, iteratedFDeriv_comp_add_right]
    rfl
  rw [← hf0]
  refine h1.trans (le_of_eq ?_)
  simp_rw [hfD]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have key : ∫ x : Fin d → ℝ, |iteratedFDeriv ℝ d h (E x + z) (fun m => eb m)| =
      ∫ y : Rn d, |iteratedFDeriv ℝ d h (y + z) (fun m => eb m)| :=
    hmp.integral_comp' (fun y => |iteratedFDeriv ℝ d h (y + z) (fun m => eb m)|)
  rw [key]
  exact integral_add_right_eq_self (fun y => |iteratedFDeriv ℝ d h y (fun m => eb m)|) z

/-- The base bump function (radii `1/2` and `1`). -/
noncomputable def bump0 : ContDiffBump (0 : Rn d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalized base bump. -/
noncomputable def phi0 : Rn d → ℝ := bump0.normed volume

theorem phi0_nonneg (z : Rn d) : 0 ≤ phi0 z := bump0.nonneg_normed z
theorem phi0_neg (z : Rn d) : phi0 (-z) = phi0 z := bump0.normed_neg z
theorem phi0_smooth : ContDiff ℝ ∞ (phi0 (d := d)) := bump0.contDiff_normed
theorem phi0_tsupport : tsupport (phi0 (d := d)) = closedBall 0 1 := bump0.tsupport_normed_eq
theorem phi0_integral : ∫ z, phi0 (d := d) z = 1 := bump0.integral_normed
theorem phi0_hcs : HasCompactSupport (phi0 (d := d)) := bump0.hasCompactSupport_normed

/-- The rescaled bump `|ε|⁻ᵈ φ(ε⁻¹ z)` (the absolute value makes it nonnegative for every `ε`;
only `ε > 0` matters). -/
noncomputable def mollA (ε : ℝ) (z : Rn d) : ℝ := |ε⁻¹| ^ d * phi0 (ε⁻¹ • z)

theorem mollA_nonneg (ε : ℝ) (z : Rn d) : 0 ≤ mollA ε z :=
  mul_nonneg (pow_nonneg (abs_nonneg _) _) (phi0_nonneg _)

theorem mollA_even (ε : ℝ) (z : Rn d) : mollA ε (-z) = mollA ε z := by
  simp [mollA, smul_neg, phi0_neg]

theorem mollA_smooth (ε : ℝ) : ContDiff ℝ ∞ (mollA (d := d) ε) :=
  contDiff_const.mul (phi0_smooth.comp (contDiff_id.const_smul ε⁻¹))

theorem mollA_tsupport {ε : ℝ} (hε : 0 < ε) : tsupport (mollA (d := d) ε) ⊆ closedBall 0 ε := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [Function.mem_support] at hz
  have h1 : phi0 (ε⁻¹ • z) ≠ 0 := fun h => hz (by simp [mollA, h])
  have h2 : ε⁻¹ • z ∈ closedBall (0 : Rn d) 1 := phi0_tsupport ▸ subset_tsupport _ h1
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hε] at h2
  rw [mem_closedBall, dist_zero_right]
  have := (inv_mul_le_iff₀ hε).1 h2
  linarith

theorem mollA_hcs {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollA (d := d) ε) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 ε) (isClosed_tsupport _) (mollA_tsupport hε)

theorem mollA_integral {ε : ℝ} (hε : 0 < ε) : ∫ z, mollA (d := d) ε z = 1 := by
  simp only [mollA]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume phi0 hε.le,
    phi0_integral, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hε), smul_eq_mul, mul_one,
    ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]

theorem mollA_hasFDerivAt (ε : ℝ) (u : Rn d) :
    HasFDerivAt (mollA ε) ((|ε⁻¹| ^ d * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u)) u := by
  have h1 : HasFDerivAt (fun z : Rn d => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ (Rn d)) u :=
    (hasFDerivAt_id u).const_smul ε⁻¹
  have h2 := (phi0_smooth.differentiable (by simp) (ε⁻¹ • u)).hasFDerivAt.comp u h1
  have h3 := h2.const_mul (|ε⁻¹| ^ d)
  have e : (|ε⁻¹| ^ d * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u) =
      |ε⁻¹| ^ d • (fderiv ℝ phi0 (ε⁻¹ • u)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Rn d)) := by
    ext v
    simp
    ring
  rw [e]
  exact h3

theorem fderiv_mollA (ε : ℝ) (u : Rn d) :
    fderiv ℝ (mollA ε) u = (|ε⁻¹| ^ d * ε⁻¹) • fderiv ℝ phi0 (ε⁻¹ • u) :=
  (mollA_hasFDerivAt ε u).fderiv

/-- The constant of the Friedrichs lemma. -/
noncomputable def Acst (d : ℕ) : ℝ := ∫ w : Rn d, ‖fderiv ℝ phi0 w‖ * ‖w‖

theorem integral_norm_fderiv_mollA {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Rn d, ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ = Acst d := by
  have h : ∀ u : Rn d, ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ =
      ε⁻¹ ^ d * (‖fderiv ℝ phi0 (ε⁻¹ • u)‖ * ‖ε⁻¹ • u‖) := by
    intro u
    rw [fderiv_mollA, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hε), abs_of_pos (by positivity)]
    ring
  simp_rw [h]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun w => ‖fderiv ℝ phi0 w‖ * ‖w‖) hε.le,
    finrank_euclideanSpace_fin, Acst, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hε.ne', one_pow, one_mul]

/-- The kernel of the Friedrichs lemma. -/
noncomputable def fK (ε : ℝ) (u : Rn d) : ℝ := ‖fderiv ℝ (mollA ε) u‖ * ‖u‖ + mollA ε u

theorem fK_nonneg (ε : ℝ) (u : Rn d) : 0 ≤ fK ε u :=
  add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mollA_nonneg _ _)

theorem fK_continuous (ε : ℝ) : Continuous (fK (d := d) ε) := by
  have h1 : Continuous (fderiv ℝ (mollA (d := d) ε)) :=
    (mollA_smooth (d := d) ε).continuous_fderiv (by simp)
  exact (h1.norm.mul continuous_norm).add (mollA_smooth (d := d) ε).continuous

theorem fK_hcs {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (fK (d := d) ε) := by
  have h1 : HasCompactSupport (fun u => ‖fderiv ℝ (mollA (d := d) ε) u‖ * ‖u‖) :=
    ((mollA_hcs (d := d) hε).fderiv ℝ).norm.mul_right
  exact h1.add (mollA_hcs (d := d) hε)

theorem integral_fK {ε : ℝ} (hε : 0 < ε) : ∫ u : Rn d, fK ε u = Acst d + 1 := by
  have h1 : Continuous (fderiv ℝ (mollA (d := d) ε)) :=
    (mollA_smooth (d := d) ε).continuous_fderiv (by simp)
  have i1 : Integrable (fun u => ‖fderiv ℝ (mollA (d := d) ε) u‖ * ‖u‖) :=
    (h1.norm.mul continuous_norm).integrable_of_hasCompactSupport
      ((mollA_hcs (d := d) hε).fderiv ℝ).norm.mul_right
  have i2 : Integrable (mollA ε) :=
    (mollA_smooth (d := d) ε).continuous.integrable_of_hasCompactSupport (mollA_hcs (d := d) hε)
  simp only [fK]
  rw [integral_add i1 i2, integral_norm_fderiv_mollA hε, mollA_integral hε]

theorem exists_ball_vanish {E : Type*} [NormedAddCommGroup E] {F : Rn d → E}
    (hF : HasCompactSupport F) : ∃ R, 0 ≤ R ∧ ∀ y, R < ‖y‖ → F y = 0 := by
  obtain ⟨R0, hR0⟩ := hF.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R0 0, le_max_right _ _, fun y hy => image_eq_zero_of_notMem_tsupport ?_⟩
  intro hy'
  have := hR0 hy'
  rw [mem_closedBall, dist_zero_right] at this
  have := le_max_left R0 0
  linarith

theorem sq_apply_le (A : Rn d →L[ℝ] ℝ) (v : Rn d) : (A v) ^ 2 ≤ ‖v‖ ^ 2 * ‖A‖ ^ 2 := by
  have h := A.le_opNorm v
  have h0 : 0 ≤ ‖A‖ * ‖v‖ := by positivity
  have : |A v| ≤ ‖A‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact h
  calc (A v) ^ 2 = |A v| ^ 2 := (sq_abs _).symm
    _ ≤ (‖A‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = ‖v‖ ^ 2 * ‖A‖ ^ 2 := by ring

/-- `L²` modulus of continuity of a `C¹` compactly supported function. -/
theorem l2_translate (g : Rn d → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (u : Rn d) :
    ∫ z, (g (z - u) - g z) ^ 2 ≤ ‖u‖ ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  set G := fderiv ℝ g with hGdef
  have hGc : Continuous G := hg.continuous_fderiv (by simp)
  have hGcs : HasCompactSupport G := hc.fderiv ℝ
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  obtain ⟨R, hR0, hvan⟩ := exists_ball_vanish hGcs
  set F : ℝ → Rn d → ℝ := fun s z => ‖G (z - s • u)‖ ^ 2 with hFdef
  have hFc : Continuous (Function.uncurry F) :=
    ((hGc.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).norm).pow 2
  have hFint : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 1)).prod volume) := by
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_univ (μ := (volume : Measure (Rn d))),
      Measure.prod_restrict]
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Rn d) (R + ‖u‖)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have h1 : IntegrableOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Rn d) (R + ‖u‖))
        (volume.prod volume) :=
      hFc.continuousOn.integrableOn_compact hK
    refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    rintro ⟨s, z⟩ ⟨⟨hs, -⟩, hnot⟩
    have hz : R + ‖u‖ < ‖z‖ := by
      by_contra hcon
      exact hnot ⟨Ioc_subset_Icc_self hs, by simpa using not_lt.1 hcon⟩
    have hsu : ‖s • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have : R < ‖z - s • u‖ := by
      have := norm_sub_norm_le z (s • u)
      linarith
    simp only [Function.uncurry_apply_pair, hFdef, hvan _ this, norm_zero]
    norm_num
  have hpt : ∀ z, (g (z - u) - g z) ^ 2 ≤ ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z := by
    intro z
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (z - s • u)) (G (z - s • u) (-u)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => z - s • u) (-u) s := by
        have := ((hasDerivAt_id' s).smul_const u).const_sub z
        rw [one_smul] at this
        exact this
      exact (hgd (z - s • u)).hasFDerivAt.comp_hasDerivAt s h1
    have hcontd : Continuous (fun s : ℝ => G (z - s • u) (-u)) :=
      (hGc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontd.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [isFiniteMeasure_restrict]; simp
    have hi1 : IntegrableOn (fun s : ℝ => G (z - s • u) (-u)) (Ioc 0 1) :=
      (hcontd.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s : ℝ => (G (z - s • u) (-u)) ^ 2) (Ioc 0 1) :=
      ((hcontd.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hj := wcs (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => (1 : ℝ))
      (fun s => G (z - s • u) (-u)) (fun _ => zero_le_one) (integrable_const _)
      (by simp only [one_mul]; exact hi1) (by simp only [one_mul]; exact hi2)
    simp only [one_mul] at hj
    have hvol : ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    rw [hvol, one_mul] at hj
    refine hj.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _)
    · exact (((hFc.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).const_mul _
    · exact Eventually.of_forall fun s => sq_apply_le _ _ |>.trans (by simp [hFdef])
  have hInt : Integrable (fun z => ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z) := by
    have := hFint.integral_prod_right
    rw [Set.uIoc_of_le zero_le_one] at this
    refine (this.const_mul (‖u‖ ^ 2)).congr ?_
    exact Eventually.of_forall fun z => by
      simp only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le zero_le_one]
  calc ∫ z, (g (z - u) - g z) ^ 2 ≤ ∫ z, ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, F s z :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hInt
          (Eventually.of_forall hpt)
    _ = ‖u‖ ^ 2 * ∫ z, ∫ s in (0 : ℝ)..1, F s z := integral_const_mul _ _
    _ = ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, ∫ z, F s z := by
        rw [intervalIntegral_integral_swap hFint]
    _ = ‖u‖ ^ 2 * ∫ s in (0 : ℝ)..1, ∫ z, ‖G z‖ ^ 2 := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact integral_sub_right_eq_self (fun z => ‖G z‖ ^ 2) (s • u)
    _ = ‖u‖ ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by simp [hGdef]

theorem norm_iteratedFDeriv_conv_le (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℝ F] [CompleteSpace F]
      (L : E →L[ℝ] ℝ →L[ℝ] F) (ψ : Rn d → E), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ (M : ℝ), (∀ w, ‖iteratedFDeriv ℝ m ψ w‖ ≤ M) →
      ∀ (g : Rn d → ℝ), Continuous g → HasCompactSupport g → ∀ z,
      ‖iteratedFDeriv ℝ m (ψ ⋆[L] g) z‖ ≤ ‖L‖ * M * ∫ y, |g y| := by
  induction m with
  | zero =>
    intro E _ _ F _ _ _ L ψ hψ hψc M hM g hg hgc z
    rw [norm_iteratedFDeriv_zero]
    have hM' : ∀ w, ‖ψ w‖ ≤ M := fun w => by simpa [norm_iteratedFDeriv_zero] using hM w
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
    rw [convolution_def]
    have hb : Integrable (fun t => ‖L‖ * M * |g (z - t)|) := by
      apply Integrable.const_mul
      exact (hg.comp (continuous_const.sub continuous_id)).abs.integrable_of_hasCompactSupport
        ((hcs_comp_sub hgc z).comp_left (g := abs) abs_zero)
    calc ‖∫ t, L (ψ t) (g (z - t))‖ ≤ ∫ t, ‖L‖ * M * |g (z - t)| := by
          refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun t => ?_)
          calc ‖L (ψ t) (g (z - t))‖ ≤ ‖L‖ * ‖ψ t‖ * ‖g (z - t)‖ := L.le_opNorm₂ _ _
            _ ≤ ‖L‖ * M * |g (z - t)| := by
              rw [Real.norm_eq_abs]
              gcongr
              exact hM' t
      _ = ‖L‖ * M * ∫ y, |g y| := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y => |g y|)]
  | succ m ih =>
    intro E _ _ F _ _ _ L ψ hψ hψc M hM g hg hgc z
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (ψ ⋆[L] g) = (fderiv ℝ ψ ⋆[L.precompL (Rn d)] g) := by
      funext x
      exact (hψc.hasFDerivAt_convolution_left L (hψ.of_le (by simp)) hg.locallyIntegrable x).fderiv
    rw [hfd]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hI0 : 0 ≤ ∫ y, |g y| := integral_nonneg fun y => abs_nonneg _
    have := ih (L.precompL (Rn d)) (fderiv ℝ ψ) (hψ.fderiv_right (by simp)) (hψc.fderiv ℝ) M
      (fun w => by rw [norm_iteratedFDeriv_fderiv]; exact hM w) g hg hgc z
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.norm_precompL_le _ L) hM0) hI0

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.EuclidAux
