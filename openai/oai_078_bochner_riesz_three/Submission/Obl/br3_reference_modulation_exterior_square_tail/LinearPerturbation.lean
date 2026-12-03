import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

/-!
Nonstationary phase for a large linear phase plus a uniformly bounded
smooth perturbation. This permits extending the bounded-region
two-time phase by a fixed cutoff before invoking the accepted global
integration-by-parts theorem.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multiplication by a supported cutoff converts bounds on a region
into global derivative bounds. No control of the second factor outside
that region is required. -/
theorem norm_iteratedFDeriv_cutoff_mul_le {β H : E → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hH : ContDiff ℝ ∞ H) {S : Set E} (hsupp : tsupport β ⊆ S)
    {A K : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) (hK : ∀ k, 0 ≤ K k)
    (hβjet : ∀ k z, ‖iteratedFDeriv ℝ k β z‖ ≤ A k)
    (hHjet : ∀ k z, z ∈ S → ‖iteratedFDeriv ℝ k H z‖ ≤ K k)
    (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (fun y => β y * H y) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * K (n - i) := by
  by_cases hz : z ∈ S
  · exact (norm_iteratedFDeriv_mul_le hβ hH z (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum (fun i _ => by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hβjet i z) (by positivity))
          (hHjet (n - i) z hz) (norm_nonneg _) (mul_nonneg (by positivity) (hA i))))
  · have hzs : z ∉ tsupport (fun y => β y * H y) :=
      fun h => hz (hsupp (tsupport_mul_subset_left h))
    have hzd : z ∉ tsupport (iteratedFDeriv ℝ n (fun y => β y * H y)) :=
      fun h => hzs (tsupport_iteratedFDeriv_subset n h)
    rw [image_eq_zero_of_notMem_tsupport hzd, norm_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hK _))

private theorem norm_iteratedFDeriv_linear_add {H : E → ℝ} (hH : ContDiff ℝ ∞ H)
    (L : E →L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k) (z : E) :
    ‖iteratedFDeriv ℝ k (fun y => L y + H y) z‖ = ‖iteratedFDeriv ℝ k H z‖ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hf : fderiv ℝ (fun y => L y + H y) = fun y => L + fderiv ℝ H y := by
    funext y
    exact (L.hasFDerivAt.add ((hH.differentiable (by simp)) y).hasFDerivAt).fderiv
  rw [← norm_iteratedFDeriv_fderiv, hf]
  rw [fun_iteratedFDeriv_add_apply contDiffAt_const
    ((hH.fderiv_right (m := ∞) (by simp)).contDiffAt.of_le (by exact_mod_cast le_top))]
  have hconst : iteratedFDeriv ℝ j (fun _ : E => L) z = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega)]
    rfl
  rw [hconst, zero_add, norm_iteratedFDeriv_fderiv]

/-- A centered phase has a zeroth-order bound on a ball from its first
derivative bound there; higher derivatives do not change. -/
theorem centered_phase_jets_on_ball {H : E → ℝ} (hH : ContDiff ℝ ∞ H)
    {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k)
    (hjet : ∀ k z, 1 ≤ k → ‖z‖ ≤ 3 → ‖iteratedFDeriv ℝ k H z‖ ≤ K k)
    (k : ℕ) (z : E) (hz : ‖z‖ ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => H y - H 0) z‖ ≤
      if k = 0 then 3 * K 1 else K k := by
  by_cases hk : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero, ite_eq_left rfl]
    have hb : ∀ y ∈ Metric.closedBall (0 : E) 3, ‖fderiv ℝ H y‖ ≤ K 1 := by
      intro y hy
      simpa only [norm_iteratedFDeriv_one] using hjet 1 y le_rfl
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ =>
      (hH.differentiable (by simp)) y) hb (convex_closedBall (0 : E) (3 : ℝ))
      (by simp : (0 : E) ∈ Metric.closedBall 0 3)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
    exact h.trans (by simpa only [sub_zero, mul_comm] using mul_le_mul_of_nonneg_left hz (hK 1))
  · rw [ite_eq_right hk, fun_iteratedFDeriv_sub_apply
      (hH.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const,
      iteratedFDeriv_const_of_ne hk]
    simpa only [Pi.zero_apply, sub_zero] using hjet k z (by omega) hz

variable [FiniteDimensional ℝ E]

/-- One fixed cutoff extends every phase perturbation on the root window
to a global perturbation with fixed derivative bounds. -/
theorem exists_phase_cutoff_extension :
    ∃ (β : E → ℝ) (A : ℕ → ℝ), ContDiff ℝ ∞ β ∧
      (∀ z, ‖z‖ ≤ 2 → β z = 1) ∧
      tsupport β ⊆ Metric.closedBall (0 : E) 3 ∧ (∀ k, 0 ≤ A k) ∧
      ∀ (K : ℕ → ℝ), (∀ k, 0 ≤ K k) → ∀ (H : E → ℝ), ContDiff ℝ ∞ H →
        (∀ k z, 1 ≤ k → ‖z‖ ≤ 3 → ‖iteratedFDeriv ℝ k H z‖ ≤ K k) →
        (∀ z, ‖z‖ ≤ 2 → β z * (H z - H 0) = H z - H 0) ∧
        ∀ n z, ‖iteratedFDeriv ℝ n (fun y => β y * (H y - H 0)) z‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i *
            (if n - i = 0 then 3 * K 1 else K (n - i)) := by
  let β : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  have hj := fun k => β.hasCompactSupport.exists_bound_iteratedFDeriv β.contDiff k
  choose A hA hjet using hj
  have hsupp : tsupport (β : E → ℝ) ⊆ Metric.closedBall (0 : E) 3 := by
    rw [β.tsupport_eq]
  refine ⟨β, A, β.contDiff, ?_, hsupp, hA, ?_⟩
  · intro z hz
    exact β.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  · intro K hK H hH hHjet
    constructor
    · intro z hz
      rw [β.one_of_mem_closedBall
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz), one_mul]
    · intro n z
      apply norm_iteratedFDeriv_cutoff_mul_le
        (H := fun y => H y - H 0) (K := fun k => if k = 0 then 3 * K 1 else K k)
        β.contDiff (hH.sub contDiff_const) hsupp hA
      · intro k
        split_ifs
        · exact mul_nonneg (by norm_num) (hK 1)
        · exact hK k
      · intro k z
        exact hjet k k le_rfl z
      · intro k z hz
        apply centered_phase_jets_on_ball hH hK hHjet k z
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A dominant linear term gives uniform decay in its size and the
oscillation frequency, independently of the perturbation. -/
theorem exists_linear_perturbation_decay (K B : ℕ → ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : E → ℝ) (W : E) (a : E → ℂ),
      ContDiff ℝ ∞ H →
      (∀ k z, 1 ≤ k → ‖iteratedFDeriv ℝ k H z‖ ≤ K k) →
      2 * max 1 |K 1| ≤ ‖W‖ →
      ContDiff ℝ ∞ a → HasCompactSupport a →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ B k) →
      ∀ t : ℝ, t ≠ 0 →
        ‖∫ z, Complex.exp (Complex.I * ((t * (inner ℝ W z + H z) : ℝ) : ℂ)) * a z ∂μ‖ ≤
          C * μ.real (tsupport a) * (|t|⁻¹ * ‖W‖⁻¹) ^ M := by
  obtain ⟨C, hC0, hC⟩ :=
    br3_restricted_root_packet_bounds.GramDecay.NonStationary.norm_integral_phaseExp_mul_le
      (E := E) μ (fun k => |K k|) B M
  refine ⟨C * 2 ^ M, by positivity, ?_⟩
  intro H W a hH hK hW ha has hB t ht
  have hw2 : 2 ≤ ‖W‖ := (by nlinarith [le_max_left (1 : ℝ) |K 1|] :
    2 ≤ 2 * max 1 |K 1|).trans hW
  have hw0 : 0 < ‖W‖ := by linarith
  have hwK : 2 * |K 1| ≤ ‖W‖ := (mul_le_mul_of_nonneg_left
    (le_max_right (1 : ℝ) |K 1|) (by norm_num)).trans hW
  let e : E := ‖W‖⁻¹ • W
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw0.ne']
  have hinner : inner ℝ W e = ‖W‖ := by
    simp only [e, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  let θ : E → ℝ := fun z => (2 / ‖W‖) * (inner ℝ W z + H z)
  have hsum : ContDiff ℝ ∞ (fun z => inner ℝ W z + H z) :=
    (innerSL ℝ W).contDiff.add hH
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul hsum
  have hfθ (z : E) : fderiv ℝ θ z = (2 / ‖W‖) • (innerSL ℝ W + fderiv ℝ H z) := by
    exact (((innerSL ℝ W).hasFDerivAt.add
      ((hH.differentiable (by simp)) z).hasFDerivAt).const_mul (2 / ‖W‖)).fderiv
  have hslope : ∀ z, 1 ≤ fderiv ℝ θ z e := by
    intro z
    have hder : ‖fderiv ℝ H z‖ ≤ |K 1| := by
      have h := hK 1 z le_rfl
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_abs_self _)
    have hlow : -|K 1| ≤ fderiv ℝ H z e := by
      have h : ‖fderiv ℝ H z e‖ ≤ |K 1| := by
        exact ((fderiv ℝ H z).le_opNorm e).trans (by simpa only [he, mul_one] using hder)
      exact (abs_le.mp h).1
    rw [hfθ]
    simp only [smul_apply, add_apply, smul_eq_mul,
      innerSL_apply_apply, hinner]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hw0).mpr
    nlinarith
  have hfactor : 2 / ‖W‖ ≤ 1 := (div_le_one hw0).mpr hw2
  have hjets : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ |K k| := by
    intro k z hk
    change ‖iteratedFDeriv ℝ k (fun z => (2 / ‖W‖) • (inner ℝ W z + H z)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hsum.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlin := norm_iteratedFDeriv_linear_add hH (innerSL ℝ W) hk z
    simp only [innerSL_apply_apply] at hlin
    rw [hlin]
    exact (mul_le_mul_of_nonneg_left ((hK k z (by omega)).trans (le_abs_self _))
      (by positivity)).trans (mul_le_of_le_one_left (abs_nonneg _) hfactor)
  have hfreq : t * ‖W‖ / 2 ≠ 0 := by positivity
  have h := hC θ e a hθ he.le hslope hjets ha has hB (t * ‖W‖ / 2) hfreq
  have hphase (z : E) : (t * ‖W‖ / 2) * θ z = t * (inner ℝ W z + H z) := by
    dsimp [θ]
    field_simp
  simp only [br3_restricted_root_packet_bounds.GramDecay.NonStationary.phaseExp, hphase] at h
  have hi : |t * ‖W‖ / 2|⁻¹ = 2 * (|t|⁻¹ * ‖W‖⁻¹) := by
    rw [abs_div, abs_mul, abs_norm, show |(2 : ℝ)| = 2 by norm_num]
    field_simp
  rw [hi] at h
  convert h using 1; ring

/-- Local phase jets on a fixed ball suffice for uniform exterior
linear-frequency decay. The phase itself is unchanged on the support of
the amplitude, up to a scalar of modulus one. -/
theorem exists_local_linear_perturbation_decay (K B : ℕ → ℝ)
    (hK : ∀ k, 0 ≤ K k) (M : ℕ) :
    ∃ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (H : E → ℝ) (W : E) (a : E → ℂ),
      ContDiff ℝ ∞ H →
      (∀ k z, 1 ≤ k → ‖z‖ ≤ 3 → ‖iteratedFDeriv ℝ k H z‖ ≤ K k) →
      D ≤ ‖W‖ → ContDiff ℝ ∞ a → (∀ z, a z ≠ 0 → ‖z‖ ≤ 2) →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ B k) →
      ∀ t : ℝ, t ≠ 0 →
        ‖∫ z, Complex.exp (Complex.I * ((t * (inner ℝ W z + H z) : ℝ) : ℂ)) * a z ∂μ‖ ≤
          C * (|t|⁻¹ * ‖W‖⁻¹) ^ M := by
  obtain ⟨β, A, hβ, hβone, hβsupp, hA, hext⟩ := exists_phase_cutoff_extension (E := E)
  let L : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i *
    (if n - i = 0 then 3 * K 1 else K (n - i))
  obtain ⟨C, hC0, hdecay⟩ := exists_linear_perturbation_decay (E := E) μ L B M
  refine ⟨2 * max 1 |L 1|, C * μ.real (Metric.closedBall (0 : E) 2),
    by nlinarith [le_max_left (1 : ℝ) |L 1|], by positivity, ?_⟩
  intro H W a hH hjets hW ha hs hB t ht
  let H₁ : E → ℝ := fun z => β z * (H z - H 0)
  have hH₁ : ContDiff ℝ ∞ H₁ := hβ.mul (hH.sub contDiff_const)
  have hL : ∀ k z, 1 ≤ k → ‖iteratedFDeriv ℝ k H₁ z‖ ≤ L k := by
    intro k z _
    exact (hext K hK H hH hjets).2 k z
  have hsupp : tsupport a ⊆ Metric.closedBall (0 : E) 2 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs z hz
  have hcompact : HasCompactSupport a :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_tsupport _) hsupp
  have h := hdecay H₁ W a hH₁ hL hW ha hcompact hB t ht
  have hi : (∫ z, Complex.exp (Complex.I * ((t * (inner ℝ W z + H z) : ℝ) : ℂ)) * a z ∂μ) =
      Complex.exp (Complex.I * ((t * H 0 : ℝ) : ℂ)) *
        ∫ z, Complex.exp (Complex.I * ((t * (inner ℝ W z + H₁ z) : ℝ) : ℂ)) * a z ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : a z = 0
    · simp only [hz, mul_zero]
    · have hHzeq : H₁ z = H z - H 0 := (hext K hK H hH hjets).1 z (hs z hz)
      rw [← mul_assoc, ← Complex.exp_add, hHzeq]
      congr 2
      push_cast
      ring
  rw [hi, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC0
  exact ENNReal.toReal_mono (isCompact_closedBall (0 : E) 2).measure_lt_top.ne (measure_mono hsupp)

end Submission.Obl.br3_reference_modulation_exterior_square_tail
