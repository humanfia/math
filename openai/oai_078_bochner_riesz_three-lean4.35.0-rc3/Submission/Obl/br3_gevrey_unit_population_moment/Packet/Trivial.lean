-- Adapted from this LOT tree, obligation o060, session x0229, commit 1ddc4ea,
-- file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Trivial.lean.
-- Namespace/module paths changed; Final omits the unused weighted moment theorem.

import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Endpoint
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
# The bounded-frequency range

For `2 ≤ lam ≤ lam₀`, every endpoint pairing is at most `M₀² ρ⁻¹ π R² Σ |c_T|`, the
number of atoms is bounded by packing in each color, and the number of endpoint sites by
packing in time and position.  Cauchy-Schwarz then bounds the cubic endpoint sum by a
constant times `(Σ |c_T|^2)^(3/2)`.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators
open MeasureTheory
open Submission.Obl.br3_restricted_root_packet_bounds

/-- A pointwise bound for the synthesis. -/
theorem norm_synth_le {n : ℕ} {lam ρ M0 : ℝ} (hρ : 0 < ρ) (Φ : ℝ → E2 → E2 → ℝ)
    (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (hη : ∀ i w, ‖η i w‖ ≤ M0) (v : E2) :
    ‖synth lam ρ Φ V X η co v‖ ≤ ρ⁻¹ * M0 * ∑ i, ‖co i‖ := by
  unfold synth
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ)]
  have h1 := hη i (ρ⁻¹ • (v - V i))
  have h2 : 0 ≤ ‖co i‖ := norm_nonneg _
  have h3 : 0 ≤ ρ⁻¹ := (inv_pos.mpr hρ).le
  calc ‖co i‖ * ρ⁻¹ * ‖η i (ρ⁻¹ • (v - V i))‖ ≤ ‖co i‖ * ρ⁻¹ * M0 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h3)
    _ = ρ⁻¹ * M0 * ‖co i‖ := by ring

/-- A bound for one endpoint pairing. -/
theorem norm_endpointPairing_le {lam R M0 S : ℝ} (hR : 0 ≤ R) (Φ : ℝ → E2 → E2 → ℝ)
    (c : ℝ) (Y : E2) (ψ : E2 → ℂ) (f : E2 → ℂ) (hψ : ∀ v, ‖ψ v‖ ≤ M0)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) (hf : ∀ v, ‖f v‖ ≤ S) (hM0 : 0 ≤ M0) :
    ‖endpointPairing lam Φ c Y ψ f‖ ≤ M0 * S * (R ^ 2 * Real.pi) := by
  unfold endpointPairing
  set F : E2 → ℂ := fun v => Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * f v
  have hzero : ∀ v ∉ Metric.closedBall (0 : E2) R, F v = 0 := by
    intro v hv
    have : ψ v = 0 := by
      by_contra h
      exact hv (by simpa using hsupp v h)
    simp [F, this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hfin : volume (Metric.closedBall (0 : E2) R) < ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hS : 0 ≤ S := (norm_nonneg _).trans (hf 0)
  have hbound : ∀ v ∈ Metric.closedBall (0 : E2) R, ‖F v‖ ≤ M0 * S := by
    intro v _
    simp only [F, norm_mul, Complex.norm_exp]
    have hre : (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
    exact mul_le_mul (hψ v) (hf v) (norm_nonneg _) hM0
  refine (norm_setIntegral_le_of_norm_le_const hfin hbound).trans (le_of_eq ?_)
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Separated families of atoms are counted by packing in each color. -/
theorem card_atoms_le {n J : ℕ} {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (V X : Fin n → E2)
    (col : Fin n → Fin J)
    (hsep : ∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hb : ∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R) :
    (n : ℝ) ≤ J * ((8 * (ρ⁻¹ * R) + 2) ^ 2 * (8 * (ρ⁻¹ * R) + 2) ^ 2) := by
  classical
  have hn : n = ∑ k : Fin J, (Finset.univ.filter fun i => col i = k).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (col i))]
    simp
  have hk : ∀ k : Fin J, ((Finset.univ.filter fun i => col i = k).card : ℝ) ≤
      (8 * (ρ⁻¹ * R) + 2) ^ 2 * (8 * (ρ⁻¹ * R) + 2) ^ 2 := by
    intro k
    have hsc (p q : E2) : ‖ρ⁻¹ • p - ρ⁻¹ • q‖ = ρ⁻¹ * ‖p - q‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    apply phase_space_count_le (Finset.univ.filter fun i => col i = k)
      (fun i => ρ⁻¹ • V i) (fun i => ρ⁻¹ • X i) _ 0 0
      (mul_nonneg (inv_pos.mpr hρ).le hR) (mul_nonneg (inv_pos.mpr hρ).le hR)
    · intro i _
      simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      exact mul_le_mul_of_nonneg_left (hb i).1 (inv_pos.mpr hρ).le
    · intro i _
      simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      exact mul_le_mul_of_nonneg_left (hb i).2 (inv_pos.mpr hρ).le
    · intro i hi j hj hij
      have hci := (Finset.mem_filter.mp hi).2
      have hcj := (Finset.mem_filter.mp hj).2
      rw [hsc, hsc]
      rcases hsep i j hij (hci.trans hcj.symm) with h | h
      · left
        rw [← div_eq_inv_mul, one_le_div hρ]
        exact h
      · right
        rw [← div_eq_inv_mul, one_le_div hρ]
        exact h
  rw [hn]
  push_cast
  calc (∑ k : Fin J, ((Finset.univ.filter fun i => col i = k).card : ℝ)) ≤
      ∑ _k : Fin J, (8 * (ρ⁻¹ * R) + 2) ^ 2 * (8 * (ρ⁻¹ * R) + 2) ^ 2 :=
        Finset.sum_le_sum fun k _ => hk k
    _ = J * ((8 * (ρ⁻¹ * R) + 2) ^ 2 * (8 * (ρ⁻¹ * R) + 2) ^ 2) := by simp

/-- The embedding of times into the plane, along the first axis. -/
noncomputable def timeEmbed (x : ℝ) : E2 := x • EuclideanSpace.single 0 1

theorem norm_timeEmbed_sub (x y : ℝ) : ‖timeEmbed x - timeEmbed y‖ = |x - y| := by
  unfold timeEmbed
  rw [← sub_smul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- Separated endpoint families are counted by packing in time and position. -/
theorem card_sites_le {m : ℕ} {lam R : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam) (c : Fin m → ℝ)
    (Y : Fin m → E2) (hsep : ∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖)
    (hb : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖Y i‖ ≤ R) :
    (m : ℝ) ≤ (8 * lam + 2) ^ 2 * (8 * (lam * R) + 2) ^ 2 := by
  classical
  have hsc (p q : E2) : ‖lam • p - lam • q‖ = lam * ‖p - q‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have h := phase_space_count_le (Finset.univ : Finset (Fin m))
    (fun i => lam • timeEmbed (c i)) (fun i => lam • Y i) ?_ 0 0 hlam.le
    (mul_nonneg hlam.le hR) ?_ ?_
  · simpa using h
  · intro i _ j _ hij
    rw [hsc, hsc, norm_timeEmbed_sub]
    rcases hsep i j hij with h | h
    · left
      calc (1 : ℝ) = lam * lam⁻¹ := (mul_inv_cancel₀ hlam.ne').symm
        _ ≤ lam * |c i - c j| := mul_le_mul_of_nonneg_left h hlam.le
    · right
      calc (1 : ℝ) = lam * lam⁻¹ := (mul_inv_cancel₀ hlam.ne').symm
        _ ≤ lam * ‖Y i - Y j‖ := mul_le_mul_of_nonneg_left h hlam.le
  · intro i _
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    have : ‖timeEmbed (c i)‖ ≤ 1 := by
      have := norm_timeEmbed_sub (c i) 0
      rw [show timeEmbed 0 = 0 by simp [timeEmbed], sub_zero, sub_zero,
        abs_of_nonneg (hb i).1.1] at this
      rw [this]
      exact (hb i).1.2
    calc lam * ‖timeEmbed (c i)‖ ≤ lam * 1 := mul_le_mul_of_nonneg_left this hlam.le
      _ = lam := mul_one lam
  · intro i _
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hb i).2 hlam.le

/-- Cauchy-Schwarz for the coefficient sum. -/
theorem sum_norm_sq_le {n : ℕ} (co : Fin n → ℂ) :
    (∑ i, ‖co i‖) ^ 2 ≤ n * ∑ i, ‖co i‖ ^ 2 := by
  have h' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => ‖co i‖)
  simpa using h'

/-- **The bounded-frequency bound.** -/
theorem endpointTrivial : EndpointTrivial := by
  intro R hR J M lam₀
  set M0 : ℝ := |M 0| with hM0
  set L : ℝ := max lam₀ 2 with hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) (le_max_right _ _)
  set N1 : ℝ := J * ((8 * (L * R) + 2) ^ 2 * (8 * (L * R) + 2) ^ 2) with hN1
  set N2 : ℝ := (8 * L + 2) ^ 2 * (8 * (L * R) + 2) ^ 2 with hN2
  set K0 : ℝ := M0 * M0 * L * (R ^ 2 * Real.pi) with hK0
  refine ⟨N2 * K0 ^ 3 * (N1 + 1) ^ 2 + 1, by positivity, ?_⟩
  intro lam hlam hlamL Φ ρ hρ n V X η co col hatoms m c Y ψ hsites
  have h0 : 0 < lam := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos h0 _
  have hρinv : ρ⁻¹ ≤ L := by
    have h1 : ρ⁻¹ = lam ^ ((1 : ℝ) / 2) := by
      rw [hρ, ← Real.rpow_neg h0.le]; norm_num
    rw [h1]
    calc lam ^ ((1 : ℝ) / 2) ≤ lam ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = lam := Real.rpow_one lam
      _ ≤ L := hlamL.trans (le_max_left _ _)
  have hlamL' : lam ≤ L := hlamL.trans (le_max_left _ _)
  obtain ⟨hcolsep, hatom⟩ := hatoms
  obtain ⟨hsep, hsite⟩ := hsites
  have hM0nn : 0 ≤ M0 := abs_nonneg _
  have hη : ∀ i w, ‖η i w‖ ≤ M0 := by
    intro i w
    have := (hatom i).2.2.2.2 0 w
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_abs_self _)
  have hψ : ∀ i w, ‖ψ i w‖ ≤ M0 := by
    intro i w
    have := (hsite i).2.2.2.2 0 w
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_abs_self _)
  set S1 : ℝ := ∑ i, ‖co i‖ with hS1
  set E : ℝ := ∑ i, ‖co i‖ ^ 2 with hE
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hEnn : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- one pairing
  have hpair : ∀ i, ‖endpointPairing lam Φ (c i) (Y i) (ψ i) (synth lam ρ Φ V X η co)‖ ≤
      K0 * S1 := by
    intro i
    have h := norm_endpointPairing_le (lam := lam) (by linarith) Φ (c i) (Y i) (ψ i)
      (synth lam ρ Φ V X η co) (hψ i) (hsite i).2.2.2.1
      (norm_synth_le hρ0 Φ V X η co hη) hM0nn
    refine h.trans ?_
    have hR2 : 0 ≤ R ^ 2 * Real.pi := by positivity
    calc M0 * (ρ⁻¹ * M0 * S1) * (R ^ 2 * Real.pi) ≤ M0 * (L * M0 * S1) * (R ^ 2 * Real.pi) := by
          gcongr
      _ = K0 * S1 := by rw [hK0]; ring
  -- counts
  have hn : (n : ℝ) ≤ N1 := by
    have h := card_atoms_le (by linarith : (0 : ℝ) ≤ R) hρ0 V X col hcolsep
      (fun i => ⟨(hatom i).1, (hatom i).2.1⟩)
    refine h.trans ?_
    rw [hN1]
    gcongr
  have hm : (m : ℝ) ≤ N2 := by
    have h := card_sites_le (by linarith : (0 : ℝ) ≤ R) h0 c Y hsep
      (fun i => ⟨(hsite i).1, (hsite i).2.1⟩)
    refine h.trans ?_
    rw [hN2]
    gcongr
  -- Cauchy-Schwarz
  have hCS : S1 ^ 2 ≤ N1 * E := (sum_norm_sq_le co).trans
    (mul_le_mul_of_nonneg_right hn hEnn)
  have hN1nn : 0 ≤ N1 := by positivity
  have hS1E : S1 ^ 3 ≤ (N1 + 1) ^ 2 * E ^ ((3 : ℝ) / 2) := by
    -- `S1^2 ≤ N1 E` gives `S1^3 ≤ (N1 E)^(3/2) ≤ (N1+1)^2 E^(3/2)`
    have hsq : S1 ≤ Real.sqrt (N1 * E) := Real.le_sqrt_of_sq_le hCS
    have h3 : S1 ^ 3 ≤ (Real.sqrt (N1 * E)) ^ 3 := pow_le_pow_left₀ hS1nn hsq 3
    refine h3.trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hN1nn hEnn]
    norm_num
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hEnn _)
    calc N1 ^ ((3 : ℝ) / 2) ≤ (N1 + 1) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hN1nn (by linarith) (by norm_num)
      _ ≤ (N1 + 1) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (N1 + 1) ^ 2 := by norm_cast
  -- assemble
  have hK0nn : 0 ≤ K0 := by positivity
  calc (∑ i, ‖endpointPairing lam Φ (c i) (Y i) (ψ i) (synth lam ρ Φ V X η co)‖ ^ 3)
      ≤ ∑ _i : Fin m, (K0 * S1) ^ 3 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hpair i) 3
    _ = m * (K0 ^ 3 * S1 ^ 3) := by simp [mul_pow]
    _ ≤ N2 * (K0 ^ 3 * ((N1 + 1) ^ 2 * E ^ ((3 : ℝ) / 2))) := by
        apply mul_le_mul hm _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hS1E (by positivity)
    _ ≤ (N2 * K0 ^ 3 * (N1 + 1) ^ 2 + 1) * E ^ ((3 : ℝ) / 2) := by
        have : 0 ≤ E ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hEnn _
        nlinarith

end Submission.Obl.br3_gevrey_unit_population_moment
