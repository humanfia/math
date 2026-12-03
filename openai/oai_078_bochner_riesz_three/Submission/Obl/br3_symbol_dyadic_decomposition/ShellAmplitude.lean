import Mathlib

/-!
# Dyadic shells and λ-uniform shell amplitudes

Our own code (session x0005), written for o002 (offered to o013) from §12.2 of the paper and the pinned
Mathlib API.

* `phiCut`: a smooth bump, `1` on the closed unit ball and `0` outside the ball of radius `2`;
  `psiCut z = phiCut z - phiCut (2 • z)`, supported in the annulus `{1/2 ≤ ‖z‖ ≤ 2}`;
  the telescoping identity `phiCut (2^{-J} x) = phiCut x + ∑_{n<J} psiCut (2^{-(n+1)} x)`.
* `shellAmp δ λ b z = λ^{2+δ} b(λ‖z‖) ψ(z)`: if `b` is smooth with symbol bounds
  `‖b^{(j)}(R)‖ ≤ C_j R^{-2-δ-j}` for `R ≥ 1`, these amplitudes are smooth, supported in the
  annulus, and all their derivatives are bounded uniformly in `λ ≥ 2` (`shellAmp_uniform`).
  The proof is Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`) for `r ↦ λ^{2+δ} b(λ r)`
  composed with the norm on `{z ≠ 0}`, then Leibniz with `ψ`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Nat

namespace Submission.Obl.br3_symbol_dyadic_decomposition

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem natCast_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- The fixed bump: `1` on the closed unit ball, supported in the open ball of radius `2`. -/
noncomputable def shellBump : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `φ`, the bump as a real function. -/
noncomputable def phiCut (x : E3) : ℝ := shellBump x

/-- The dyadic shell cutoff `ψ(z) = φ(z) - φ(2z)`. -/
noncomputable def psiCut (z : E3) : ℝ := phiCut z - phiCut ((2 : ℝ) • z)

theorem phiCut_contDiff : ContDiff ℝ ∞ phiCut := shellBump.contDiff

theorem phiCut_eq_one {x : E3} (hx : ‖x‖ ≤ 1) : phiCut x = 1 :=
  shellBump.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx)

theorem phiCut_eq_zero {x : E3} (hx : 2 ≤ ‖x‖) : phiCut x = 0 :=
  shellBump.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

theorem phiCut_nonneg (x : E3) : 0 ≤ phiCut x := shellBump.nonneg

theorem phiCut_le_one (x : E3) : phiCut x ≤ 1 := shellBump.le_one

theorem phiCut_hasCompactSupport : HasCompactSupport phiCut := shellBump.hasCompactSupport

theorem tsupport_phiCut : tsupport phiCut = closedBall (0 : E3) 2 := shellBump.tsupport_eq

theorem psiCut_contDiff : ContDiff ℝ ∞ psiCut :=
  phiCut_contDiff.sub (phiCut_contDiff.comp (contDiff_const_smul (2 : ℝ)))

theorem psiCut_eq_zero_of_le {z : E3} (hz : ‖z‖ ≤ 1 / 2) : psiCut z = 0 := by
  have h1 : phiCut z = 1 := phiCut_eq_one (by linarith)
  have h2 : phiCut ((2 : ℝ) • z) = 1 := phiCut_eq_one (by
    rw [norm_smul, Real.norm_two]; linarith)
  simp [psiCut, h1, h2]

theorem psiCut_eq_zero_of_ge {z : E3} (hz : 2 ≤ ‖z‖) : psiCut z = 0 := by
  have h1 : phiCut z = 0 := phiCut_eq_zero hz
  have h2 : phiCut ((2 : ℝ) • z) = 0 := phiCut_eq_zero (by
    rw [norm_smul, Real.norm_two]; linarith)
  simp [psiCut, h1, h2]

/-- The closed annulus `{1/2 ≤ ‖z‖ ≤ 2}` of the unit-shell hypothesis. -/
def annulus : Set E3 := {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

theorem isClosed_annulus : IsClosed annulus :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isCompact_annulus : IsCompact annulus := by
  apply (isCompact_closedBall (0 : E3) 2).of_isClosed_subset isClosed_annulus
  intro z hz
  simpa [mem_closedBall, dist_zero_right] using hz.2

theorem annulus_subset_ne_zero : annulus ⊆ ({0}ᶜ : Set E3) := by
  intro z hz h0
  rw [mem_singleton_iff] at h0
  have := hz.1
  rw [h0, norm_zero] at this
  norm_num at this

theorem support_psiCut_subset :
    Function.support psiCut ⊆ {z : E3 | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  intro z hz
  by_contra h
  simp only [mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h
  · exact hz (psiCut_eq_zero_of_le h)
  · exact hz (psiCut_eq_zero_of_ge h)

theorem tsupport_psiCut_subset : tsupport psiCut ⊆ annulus :=
  closure_minimal (support_psiCut_subset.trans fun _ hz => ⟨hz.1.le, hz.2.le⟩)
    isClosed_annulus

theorem psiCut_hasCompactSupport : HasCompactSupport psiCut :=
  isCompact_annulus.of_isClosed_subset (isClosed_tsupport _) tsupport_psiCut_subset

/-- All derivatives of `ψ` are bounded. -/
theorem psiCut_deriv_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : E3, ‖iteratedFDeriv ℝ k psiCut z‖ ≤ B := by
  have hc : Continuous (iteratedFDeriv ℝ k psiCut) :=
    psiCut_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support
    (psiCut_hasCompactSupport.iteratedFDeriv k)
  exact ⟨max B 0, le_max_right _ _, fun z => (hB z).trans (le_max_left _ _)⟩

/-- The telescoping identity of the dyadic partition. -/
theorem phiCut_telescope (x : E3) (J : ℕ) :
    phiCut (((2 : ℝ) ^ J)⁻¹ • x) =
      phiCut x + ∑ n ∈ Finset.range J, psiCut (((2 : ℝ) ^ (n + 1))⁻¹ • x) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [psiCut, smul_smul]
    have h : (2 : ℝ) * ((2 : ℝ) ^ (J + 1))⁻¹ = ((2 : ℝ) ^ J)⁻¹ := by
      rw [pow_succ]
      field_simp
    rw [h]
    ring

/-- The partial sums of the partition tend to `1` (they are eventually `1`). -/
theorem phiCut_dilate_eventually_one (x : E3) :
    ∀ᶠ J : ℕ in atTop, phiCut (((2 : ℝ) ^ J)⁻¹ • x) = 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop n] with J hJ
  apply phiCut_eq_one
  have h2 : (0 : ℝ) < 2 ^ J := by positivity
  have hle : (2 : ℝ) ^ n ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2, mul_one]
  linarith

/-! ### The amplitudes -/

/-- The rescaled shell amplitude `z ↦ λ^{2+δ} b(λ‖z‖) ψ(z)`. -/
noncomputable def shellAmp (δ lam : ℝ) (b : ℝ → ℂ) (z : E3) : ℂ :=
  ((lam ^ (2 + δ) : ℝ) : ℂ) * b (lam * ‖z‖) * (psiCut z : ℂ)

/-- The outer function of the composition: `r ↦ λ^{2+δ} b(λ r)`. -/
noncomputable def shellOuter (δ lam : ℝ) (b : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((lam ^ (2 + δ) : ℝ) : ℂ) * b (lam * r)

theorem shellOuter_contDiff (δ lam : ℝ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (shellOuter δ lam b) :=
  contDiff_const.mul (hb.comp (contDiff_const.mul contDiff_id))

theorem iteratedDeriv_shellOuter (δ lam : ℝ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (i : ℕ)
    (r : ℝ) :
    iteratedDeriv i (shellOuter δ lam b) r =
      ((lam ^ (2 + δ) : ℝ) : ℂ) * (lam ^ i • iteratedDeriv i b (lam * r)) := by
  have h1 : iteratedDeriv i (shellOuter δ lam b) r =
      ((lam ^ (2 + δ) : ℝ) : ℂ) * iteratedDeriv i (fun s => b (lam * s)) r :=
    iteratedDeriv_const_mul_field _ (fun s => b (lam * s))
  rw [h1, iteratedDeriv_comp_const_smul (hb.of_le (by exact_mod_cast le_top)) lam]

/-- The symbol bound transported to the outer function, uniformly in `λ ≥ 2`, on `r ≥ 1/2`. -/
theorem norm_iteratedDeriv_shellOuter_le {δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ b) {i : ℕ} {C : ℝ}
    (hC : ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv i b R‖ ≤ C * R ^ (-2 - δ - (i : ℝ)))
    {lam : ℝ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 1 / 2 ≤ r) :
    ‖iteratedDeriv i (shellOuter δ lam b) r‖ ≤ |C| * 2 ^ (2 + δ + (i : ℝ)) := by
  have hlam0 : 0 < lam := by linarith
  have hr0 : 0 < r := by linarith
  have hR : 1 ≤ lam * r := by nlinarith
  rw [iteratedDeriv_shellOuter δ lam hb i r, norm_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _), norm_pow,
    Real.norm_of_nonneg hlam0.le]
  set s : ℝ := 2 + δ + (i : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hpow : lam ^ (2 + δ) * lam ^ i = lam ^ s := by
    rw [hs, Real.rpow_add hlam0 (2 + δ) (i : ℝ), Real.rpow_natCast]
  have hneg : (-2 - δ - (i : ℝ)) = -s := by rw [hs]; ring
  have hb' := hC (lam * r) hR
  rw [hneg, Real.mul_rpow hlam0.le hr0.le] at hb'
  have hCabs : C * (lam ^ (-s) * r ^ (-s)) ≤ |C| * (lam ^ (-s) * r ^ (-s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hrs : r ^ (-s) ≤ 2 ^ s := by
    rw [Real.rpow_neg hr0.le, ← Real.inv_rpow hr0.le]
    apply Real.rpow_le_rpow (by positivity) _ hs0
    rw [inv_le_comm₀ hr0 (by norm_num)]
    linarith
  calc lam ^ (2 + δ) * (lam ^ i * ‖iteratedDeriv i b (lam * r)‖)
      = lam ^ s * ‖iteratedDeriv i b (lam * r)‖ := by rw [← hpow]; ring
    _ ≤ lam ^ s * (|C| * (lam ^ (-s) * r ^ (-s))) := by
        apply mul_le_mul_of_nonneg_left (hb'.trans hCabs) (by positivity)
    _ = |C| * r ^ (-s) := by
        rw [Real.rpow_neg hlam0.le]
        have : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam0 s).ne'
        field_simp
    _ ≤ |C| * 2 ^ s := mul_le_mul_of_nonneg_left hrs (abs_nonneg C)

/-- The norm is smooth on `{z ≠ 0}`. -/
theorem contDiffOn_norm_ne_zero : ContDiffOn ℝ ∞ (fun z : E3 => ‖z‖) ({0}ᶜ : Set E3) :=
  fun _ hz => (contDiffAt_norm ℝ hz).contDiffWithinAt

theorem isOpen_ne_zero : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton

/-- Derivatives of the norm are bounded on the annulus. -/
theorem norm_deriv_bound_annulus (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ annulus,
      ‖iteratedFDerivWithin ℝ i (fun z : E3 => ‖z‖) ({0}ᶜ : Set E3) z‖ ≤ B := by
  have hc : ContinuousOn (iteratedFDerivWithin ℝ i (fun z : E3 => ‖z‖) ({0}ᶜ : Set E3))
      ({0}ᶜ : Set E3) :=
    contDiffOn_norm_ne_zero.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      isOpen_ne_zero.uniqueDiffOn
  obtain ⟨B, hB⟩ := isCompact_annulus.exists_bound_of_continuousOn
    (hc.mono annulus_subset_ne_zero)
  exact ⟨max B 0, le_max_right _ _, fun z hz => (hB z hz).trans (le_max_left _ _)⟩

theorem shellAmp_eq_mul (δ lam : ℝ) (b : ℝ → ℂ) :
    shellAmp δ lam b = fun z => (shellOuter δ lam b ∘ fun z : E3 => ‖z‖) z * (psiCut z : ℂ) :=
  rfl

theorem shellAmp_eventually_zero (δ lam : ℝ) (b : ℝ → ℂ) :
    shellAmp δ lam b =ᶠ[𝓝 0] fun _ => 0 := by
  have hball : ball (0 : E3) (1 / 2) ∈ 𝓝 (0 : E3) := ball_mem_nhds _ (by norm_num)
  filter_upwards [hball] with z hz
  rw [mem_ball, dist_zero_right] at hz
  simp [shellAmp, psiCut_eq_zero_of_le hz.le]

theorem shellAmp_contDiff (δ lam : ℝ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (shellAmp δ lam b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq (shellAmp_eventually_zero δ lam b)
  · rw [shellAmp_eq_mul]
    have h1 : ContDiffAt ℝ ∞ (shellOuter δ lam b ∘ fun z : E3 => ‖z‖) z :=
      (shellOuter_contDiff δ lam hb).contDiffAt.comp z (contDiffAt_norm ℝ hz)
    have h2 : ContDiffAt ℝ ∞ (fun z : E3 => (psiCut z : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp psiCut_contDiff).contDiffAt
    exact h1.mul h2

theorem tsupport_shellAmp_subset (δ lam : ℝ) (b : ℝ → ℂ) :
    tsupport (shellAmp δ lam b) ⊆ annulus := by
  refine (closure_mono ?_).trans tsupport_psiCut_subset
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro h0
  apply hz
  simp [shellAmp, h0]

/-- The amplitudes `shellAmp δ λ b` have derivatives bounded uniformly in `λ ≥ 2`. -/
theorem shellAmp_deriv_bound {δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hsym : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j b R‖ ≤ C * R ^ (-2 - δ - (j : ℝ))) (k : ℕ) :
    ∃ Mk : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ z : E3,
      ‖iteratedFDeriv ℝ k (shellAmp δ lam b) z‖ ≤ Mk := by
  choose Csym hCsym using hsym
  choose Bn hBn0 hBn using norm_deriv_bound_annulus
  choose Bp hBp0 hBp using psiCut_deriv_bound
  -- the bound for the outer function, uniformly in `i ≤ k`
  set Cg : ℝ := ∑ i ∈ Finset.range (k + 1), |Csym i| * 2 ^ (2 + δ + (i : ℝ)) with hCg
  -- the bound `D` for the norm derivatives, `D ≥ 1`
  set D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Bn i with hD
  have hBn_sum : ∀ i ≤ k, Bn i ≤ ∑ i ∈ Finset.range (k + 1), Bn i := fun i hi =>
    Finset.single_le_sum (fun j _ => hBn0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), Bn i := Finset.sum_nonneg fun j _ => hBn0 j
    linarith
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i ! * Cg * D ^ i) * Bp (k - i),
    fun lam hlam z => ?_⟩
  have hM0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i ! * Cg * D ^ i) * Bp (k - i) :=
    Finset.sum_nonneg fun i _ => by
      have := hBp0 (k - i)
      positivity
  by_cases hz : z ∈ annulus
  swap
  · -- outside the annulus the amplitude vanishes near `z`
    have hz' : z ∉ tsupport (iteratedFDeriv ℝ k (shellAmp δ lam b)) := fun h =>
      hz (tsupport_shellAmp_subset δ lam b (tsupport_iteratedFDeriv_subset k h))
    rw [image_eq_zero_of_notMem_tsupport hz', norm_zero]
    exact hM0
  have hzU : z ∈ ({0}ᶜ : Set E3) := annulus_subset_ne_zero hz
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ne_zero hzU, shellAmp_eq_mul]
  have hF : ContDiffOn ℝ ∞ (shellOuter δ lam b ∘ fun z : E3 => ‖z‖) ({0}ᶜ : Set E3) :=
    (shellOuter_contDiff δ lam hb).comp_contDiffOn contDiffOn_norm_ne_zero
  have hP : ContDiffOn ℝ ∞ (fun z : E3 => (psiCut z : ℂ)) ({0}ᶜ : Set E3) :=
    (Complex.ofRealCLM.contDiff.comp psiCut_contDiff).contDiffOn
  refine (norm_iteratedFDerivWithin_mul_le hF hP isOpen_ne_zero.uniqueDiffOn hzU
    (by exact_mod_cast le_top)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  -- Faà di Bruno for the first factor
  have hFi : ‖iteratedFDerivWithin ℝ i (shellOuter δ lam b ∘ fun z : E3 => ‖z‖)
      ({0}ᶜ : Set E3) z‖ ≤ i ! * Cg * D ^ i := by
    apply norm_iteratedFDerivWithin_comp_le (shellOuter_contDiff δ lam hb).contDiffOn
      contDiffOn_norm_ne_zero (by exact_mod_cast le_top) uniqueDiffOn_univ
      isOpen_ne_zero.uniqueDiffOn (mapsTo_univ _ _) hzU
    · intro j hj
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedDeriv_shellOuter_le hδ hb (hCsym j) hlam hz.1).trans ?_
      exact Finset.single_le_sum (f := fun i => |Csym i| * 2 ^ (2 + δ + (i : ℝ)))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    · intro j hj1 hjk
      refine (hBn j z hz).trans ?_
      calc Bn j ≤ ∑ i ∈ Finset.range (k + 1), Bn i := hBn_sum j (by omega)
        _ ≤ D := by rw [hD]; linarith
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ j := pow_le_pow_right₀ hD1 hj1
  -- the second factor
  have hPi : ‖iteratedFDerivWithin ℝ (k - i) (fun z : E3 => (psiCut z : ℂ))
      ({0}ᶜ : Set E3) z‖ ≤ Bp (k - i) := by
    rw [iteratedFDerivWithin_of_isOpen (k - i) isOpen_ne_zero hzU]
    have : (fun z : E3 => (psiCut z : ℂ)) = Complex.ofRealLI ∘ psiCut := rfl
    rw [this, LinearIsometry.norm_iteratedFDeriv_comp_left _
      (psiCut_contDiff.contDiffAt) (natCast_le_infty (k - i))]
    exact hBp (k - i) z
  have hch : (0 : ℝ) ≤ k.choose i := by positivity
  calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i
        (shellOuter δ lam b ∘ fun z : E3 => ‖z‖) ({0}ᶜ : Set E3) z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun z : E3 => (psiCut z : ℂ)) ({0}ᶜ : Set E3) z‖
      ≤ (k.choose i : ℝ) * (i ! * Cg * D ^ i) * Bp (k - i) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hFi hch) hPi (norm_nonneg _)
        exact mul_nonneg hch (by positivity)

/-- **The shell amplitudes are admissible for the unit-shell hypothesis**, with derivative
bounds `M` independent of `λ ≥ 2`. -/
theorem shellAmp_uniform {δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hsym : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j b R‖ ≤ C * R ^ (-2 - δ - (j : ℝ))) :
    ∃ M : ℕ → ℝ, ∀ lam : ℝ, 2 ≤ lam →
      ContDiff ℝ ∞ (shellAmp δ lam b) ∧
      tsupport (shellAmp δ lam b) ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∧
      ∀ (k : ℕ) (z : E3), ‖iteratedFDeriv ℝ k (shellAmp δ lam b) z‖ ≤ M k := by
  choose M hM using shellAmp_deriv_bound hδ hb hsym
  exact ⟨M, fun lam hlam => ⟨shellAmp_contDiff δ lam hb, tsupport_shellAmp_subset δ lam b,
    fun k z => hM k lam hlam z⟩⟩

end Submission.Obl.br3_symbol_dyadic_decomposition
