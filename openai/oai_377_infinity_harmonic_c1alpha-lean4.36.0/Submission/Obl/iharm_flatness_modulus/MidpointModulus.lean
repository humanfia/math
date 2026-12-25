import Submission.Obl.iharm_flatness_modulus.OuterMidpoint

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology

abbrev FlatnessFamily {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsInfinityHarmonic (Metric.ball 0 1) U ∧ U 0 = 0 ∧
    (∀ Z s, U (Z + s • e) = U Z + s) ∧
    (∀ Z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
      ∀ W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
        |U Z - U W| ≤ L * ‖Z - W‖)

/-- A common vanishing midpoint modulus for the normalized harmonic family. -/
lemma uniform_midpoint_modulus {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {L η : ℝ}
    (hblow : BlowupProperty n) (hthree : ThreePointProperty n L) (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ U : EuclideanSpace ℝ (Fin n) → ℝ,
      FlatnessFamily e L U →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∀ r : ℝ, 0 < r → r ≤ s₀ * (3 / 4 - ‖z‖) →
          ∀ x ∈ Metric.closedBall z (2 * r), ∀ y ∈ Metric.closedBall z (2 * r),
            |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ η * ‖x - y‖ := by
  classical
  by_contra hfail
  push Not at hfail
  let s : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hspos (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hUF z hz r hrpos hrbound x hx y hy hbad using fun i => hfail (s i) (hspos i)
  have hznorm (i : ℕ) : ‖z i‖ < 3 / 4 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz i
  have hrupper (i : ℕ) : r i ≤ s i * (3 / 4) := by
    have h := hrbound i
    nlinarith [norm_nonneg (z i), hspos i]
  have hrlim : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (hrpos i).le) hrupper
    simpa using hslim.mul_const (3 / 4 : ℝ)
  obtain ⟨z₀, hz₀, φ, hφ, hzlim⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)).tendsto_subseq
      (fun i => by simpa only [Metric.mem_closedBall, dist_zero_right] using (hznorm i).le)
  have hz₀norm : ‖z₀‖ ≤ 3 / 4 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz₀
  let K : NNReal := Real.toNNReal L
  have hULip (i : ℕ) : LipschitzOnWith K (U i)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8)) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, dist_eq_norm]
    exact ((hUF i).2.2.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  obtain ⟨v, ψ, hψ, hvcont, hv0, hlim⟩ := lipschitz_compactness K (fun i => U (φ i))
    (fun i => (hUF (φ i)).2.1) (fun i => hULip (φ i))
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hzlim' : Tendsto (fun i => z (θ i)) atTop (𝓝 z₀) := hzlim.comp hψ.tendsto_atTop
  have hrlim' : Tendsto (fun i => r (θ i)) atTop (𝓝 0) := hrlim.comp hθ.tendsto_atTop
  have hlim' : TendstoUniformlyOn (fun i => U (θ i)) v atTop
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8)) := hlim
  have hvIH : IsInfinityHarmonic (Metric.ball 0 (7 / 8)) v := by
    apply infinityHarmonic_limit Metric.isOpen_ball
      (fun i => infinityHarmonic_mono (hUF (θ i)).1
        (Metric.ball_subset_ball (by norm_num))) hvcont.continuousOn
    exact hlim'.tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall
  obtain ⟨ρ, hρ, hmid⟩ := outer_midpoint hblow hthree (fun i => (hUF (θ i)).1)
    (fun i => (hUF (θ i)).2.2.2) hvIH hlim' z₀ hz₀norm hη
  have hsize : Tendsto (fun i => ‖z (θ i) - z₀‖ + 2 * r (θ i)) atTop (𝓝 0) := by
    have h := (hzlim'.sub (tendsto_const_nhds (x := z₀))).norm.add (hrlim'.const_mul 2)
    simpa using h
  obtain ⟨i, hi, hisize⟩ := (hmid.and (hsize.eventually_lt_const
    (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 8)))).exists
  have hsub (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall (z (θ i)) (2 * r (θ i))) :
      x ∈ Metric.ball z₀ ρ ∧ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8) := by
    have hxnorm : ‖x - z (θ i)‖ ≤ 2 * r (θ i) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hx₀ : ‖x - z₀‖ < min ρ (1 / 8) := by
      calc
        ‖x - z₀‖ ≤ ‖x - z (θ i)‖ + ‖z (θ i) - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * r (θ i) + ‖z (θ i) - z₀‖ := add_le_add hxnorm le_rfl
        _ < min ρ (1 / 8) := by linarith
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hx₀.trans_le (min_le_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right]
      have htriangle : ‖x‖ ≤ ‖x - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add _ _
      have hsmall := hx₀.trans_le (min_le_right _ _)
      linarith
  exact (not_lt_of_ge (hi (x (θ i)) (hsub _ (hx (θ i))).1
    (y (θ i)) (hsub _ (hy (θ i))).1)) (hbad (θ i))

end Submission.Obl.iharm_flatness_modulus
