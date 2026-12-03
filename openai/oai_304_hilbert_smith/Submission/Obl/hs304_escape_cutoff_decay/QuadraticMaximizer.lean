import Mathlib

/-!
# Maximizers of compact quadratic functionals on closed convex sets

For a real Hilbert space `E`, a compact operator `T`, a closed convex set `D` and
`λ > 0`, the functional `J u = ⟪u, T u⟫ - λ ‖u‖²` attains its supremum on `D`,
provided `⟪u, T u⟫ ≤ 1` on `D` and `J` is somewhere positive on `D`.

This is the existence step of the variational construction of no-loss kernels
(x0228, `Variational.md`).  The proof uses no weak topology: a maximizing
sequence is bounded, compactness of `T` makes `T u_n` converge along a
subsequence, and the parallelogram law applied to midpoints (which stay in `D`)
shows that this subsequence is Cauchy.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic functional `J u = ⟪u, T u⟫ - λ ‖u‖²`. -/
noncomputable def quadJ (T : E →L[ℝ] E) (lam : ℝ) (u : E) : ℝ :=
  ⟪u, T u⟫ - lam * ‖u‖ ^ 2

lemma quadJ_continuous (T : E →L[ℝ] E) (lam : ℝ) : Continuous (quadJ T lam) := by
  unfold quadJ
  fun_prop

/-- The midpoint identity behind the Cauchy estimate. -/
lemma quadJ_midpoint (T : E →L[ℝ] E) (lam : ℝ) (a b : E) :
    quadJ T lam ((1 / 2 : ℝ) • (a + b)) =
      (quadJ T lam a + quadJ T lam b) / 2 - ⟪a - b, T (a - b)⟫ / 4 +
        lam / 4 * ‖a - b‖ ^ 2 := by
  have hm : ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 = (1 / 4) * ‖a + b‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    norm_num
  unfold quadJ
  rw [hm, norm_add_sq_real, norm_sub_sq_real]
  simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  ring

/-- Points where `J` is positive have norm at most `max 1 (1 / λ)`, provided
`⟪u, T u⟫ ≤ 1`. -/
lemma norm_le_of_quadJ_pos {T : E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam) {u : E}
    (hbd : ⟪u, T u⟫ ≤ 1) (hpos : 0 < quadJ T lam u) : ‖u‖ ≤ max 1 (1 / lam) := by
  unfold quadJ at hpos
  have hsq : ‖u‖ ^ 2 < 1 / lam := by
    rw [lt_div_iff₀ hlam]
    nlinarith
  by_cases h1 : ‖u‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have : ‖u‖ ≤ ‖u‖ ^ 2 := by nlinarith
    exact (this.trans hsq.le).trans (le_max_right _ _)

variable [CompleteSpace E]

/-- **Existence of a maximizer.**  A compact quadratic functional penalized by
`λ ‖u‖²` attains its supremum on a closed convex set on which the quadratic form
is at most `1` and the functional is somewhere positive. -/
theorem exists_isMaxOn_quadJ (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    (D : Set E) (hDc : Convex ℝ D) (hDcl : IsClosed D) (lam : ℝ) (hlam : 0 < lam)
    (hbd : ∀ u ∈ D, ⟪u, T u⟫ ≤ 1) (hne : ∃ u ∈ D, 0 < quadJ T lam u) :
    ∃ u ∈ D, ∀ w ∈ D, quadJ T lam w ≤ quadJ T lam u := by
  obtain ⟨u₀, hu₀D, hu₀⟩ := hne
  set J := quadJ T lam with hJdef
  -- The supremum `M` of `J` on `D`.
  have hJle : ∀ u ∈ D, J u ≤ 1 := by
    intro u hu
    have := hbd u hu
    have : 0 ≤ lam * ‖u‖ ^ 2 := by positivity
    simp only [hJdef, quadJ]
    linarith
  have hbdd : BddAbove (J '' D) := ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact hJle u hu⟩
  have hnonempty : (J '' D).Nonempty := ⟨J u₀, u₀, hu₀D, rfl⟩
  set M := sSup (J '' D) with hMdef
  have hle_M : ∀ u ∈ D, J u ≤ M := fun u hu => le_csSup hbdd ⟨u, hu, rfl⟩
  have hMpos : 0 < M := hu₀.trans_le (hle_M u₀ hu₀D)
  -- A maximizing sequence with positive values.
  have hseq : ∀ n : ℕ, ∃ u ∈ D, max 0 (M - 1 / ((n : ℝ) + 1)) < J u := by
    intro n
    have hlt : max 0 (M - 1 / ((n : ℝ) + 1)) < M := by
      apply max_lt hMpos
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hnonempty hlt
    exact ⟨u, hu, hlt'⟩
  choose u huD hu using hseq
  have hupos : ∀ n : ℕ, 0 < J (u n) := fun n => (le_max_left _ _).trans_lt (hu n)
  have hulow : ∀ n : ℕ, M - 1 / ((n : ℝ) + 1) < J (u n) :=
    fun n => (le_max_right _ _).trans_lt (hu n)
  set R := max 1 (1 / lam) with hRdef
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  have hunorm : ∀ n : ℕ, ‖u n‖ ≤ R := fun n =>
    norm_le_of_quadJ_pos hlam (hbd _ (huD n)) (hupos n)
  -- Compactness of `T`: a subsequence with `T (u n)` convergent.
  obtain ⟨Kc, hKc, hKsub⟩ := hT.image_closedBall_subset_compact R
  have hTu_mem : ∀ n : ℕ, T (u n) ∈ Kc := fun n =>
    hKsub ⟨u n, by simpa [Metric.mem_closedBall, dist_zero_right] using hunorm n, rfl⟩
  obtain ⟨F, -, φ, hφ, hTF⟩ := hKc.tendsto_subseq hTu_mem
  set v : ℕ → E := fun n => u (φ n) with hvdef
  -- The error sequence `e n → 0`.
  set e : ℕ → ℝ := fun n => 1 / ((φ n : ℝ) + 1) + R * ‖T (v n) - F‖ with hedef
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun n => ‖T (v n) - F‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero).mp hTF
      simpa [hvdef] using this
    simpa [hedef] using h1.add (h2.const_mul R)
  -- The midpoint estimate.
  have hkey : ∀ n k, lam / 4 * ‖v n - v k‖ ^ 2 ≤ e n + e k := by
    intro n k
    have hmid : (1 / 2 : ℝ) • (v n + v k) ∈ D := by
      have := hDc (huD (φ n)) (huD (φ k)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    have hJm := hle_M _ hmid
    rw [hJdef, quadJ_midpoint] at hJm
    have hn := hulow (φ n)
    have hk := hulow (φ k)
    -- bound the cross term
    have hcross : |⟪v n - v k, T (v n - v k)⟫| ≤ 2 * R * (‖T (v n) - F‖ + ‖T (v k) - F‖) := by
      calc |⟪v n - v k, T (v n - v k)⟫| ≤ ‖v n - v k‖ * ‖T (v n - v k)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (2 * R) * (‖T (v n) - F‖ + ‖T (v k) - F‖) := by
            apply mul_le_mul
            · calc ‖v n - v k‖ ≤ ‖v n‖ + ‖v k‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hunorm _) (hunorm _)
                _ = 2 * R := by ring
            · rw [map_sub]
              calc ‖T (v n) - T (v k)‖ = ‖(T (v n) - F) - (T (v k) - F)‖ := by
                    congr 1; abel
                _ ≤ ‖T (v n) - F‖ + ‖T (v k) - F‖ := norm_sub_le _ _
            · exact norm_nonneg _
            · positivity
    have hcross' := (abs_le.mp hcross).2
    simp only [hedef]
    simp only [hJdef] at hn hk
    have h1n : (0 : ℝ) ≤ 1 / ((φ n : ℝ) + 1) := by positivity
    have h1k : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1) := by positivity
    nlinarith [norm_nonneg (T (v n) - F), norm_nonneg (T (v k) - F)]
  -- Hence `v` is Cauchy.
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < lam / 4 * ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := (he0.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hkey m n
    have hm' := hN m hm
    have hn' := hN n hn
    have hsq : ‖v m - v n‖ ^ 2 < ε ^ 2 := by
      have : lam / 4 * ‖v m - v n‖ ^ 2 < lam / 4 * ε ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwD : w ∈ D := hDcl.mem_of_tendsto hw (Eventually.of_forall fun n => huD (φ n))
  -- `J (v n) → M`, so `J w = M`.
  have hJv : Tendsto (fun n => J (v n)) atTop (𝓝 M) := by
    have hlow : Tendsto (fun n : ℕ => M - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 M) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub M
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hulow (φ n)).le) (fun n => hle_M _ (huD (φ n)))
  have hJw : J w = M :=
    tendsto_nhds_unique (((quadJ_continuous T lam).tendsto w).comp hw) hJv
  exact ⟨w, hwD, fun x hx => hJw ▸ hle_M x hx⟩

end Submission.Obl.hs304_escape_cutoff_decay
