/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Asymptotics.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib

/-!
# Small window meshes satisfy the robust window conditions

For fixed exponents, every sufficiently small window mesh `σ` satisfies the three
scalar conditions used with `MI.bad_mass_le`: the cardinality-times-threshold
product is large, the ball-count constant is absorbed, and the dyadic bad mass
`Jl * σ^μ + 36 σ^(-2) 2^(-Jl)` with `Jl = ⌈3 log₂(1/σ)⌉₊ + 1` is small.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Filter Topology

/-- The number of dyadic levels used at window mesh `σ`. -/
noncomputable def levels (σ : ℝ) : ℕ := ⌈3 * Real.logb 2 (1 / σ)⌉₊ + 1

/-- Pointwise form of the first condition: once `σ ^ (-μ)` exceeds `256 / C`, the
cardinality-times-threshold product exceeds `4`. -/
lemma window_card_gt_of {b α α' μ C σ : ℝ} (hb2 : b ≤ 2) (hα : 0 ≤ α)
    (hαα' : α + 2 * μ ≤ α') (hC : 0 < C) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hbig : 256 / C < σ ^ (-μ)) :
    4 < σ ^ μ * (C * (8 * σ) ^ (-b + α)) * σ ^ (b - α') := by
  have h8 : (8 * σ) ^ (-b + α) = (8 : ℝ) ^ (-b + α) * σ ^ (-b + α) :=
    Real.mul_rpow (by norm_num) hσ.le
  have hcomb : σ ^ μ * (C * (8 * σ) ^ (-b + α)) * σ ^ (b - α') =
      C * (8 : ℝ) ^ (-b + α) * σ ^ (μ + (-b + α) + (b - α')) := by
    rw [h8, Real.rpow_add hσ (μ + (-b + α)) (b - α'), Real.rpow_add hσ μ (-b + α)]
    ring
  have hexp : σ ^ (-μ) ≤ σ ^ (μ + (-b + α) + (b - α')) :=
    Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have h8le : (8 : ℝ) ^ (-2 : ℝ) ≤ (8 : ℝ) ^ (-b + α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h82 : (8 : ℝ) ^ (-2 : ℝ) = 1 / 64 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  rw [hcomb]
  calc (4 : ℝ) = C * (1 / 64) * (256 / C) := by field_simp; norm_num
    _ < C * (1 / 64) * σ ^ (-μ) := by gcongr
    _ ≤ C * (8 : ℝ) ^ (-b + α) * σ ^ (μ + (-b + α) + (b - α')) := by
      rw [← h82]
      gcongr

/-- Pointwise form of the second condition. -/
lemma window_ball_le_of {μ ν η' σ : ℝ} (hσ : 0 < σ) (hbig : 4 ≤ σ ^ (-(η' - μ - ν))) :
    4 / σ ^ μ * σ ^ (-ν) ≤ σ ^ (-η') := by
  have hsplit : σ ^ (-η') = σ ^ (-(η' - μ - ν)) * (σ ^ (-μ) * σ ^ (-ν)) := by
    rw [← Real.rpow_add hσ, ← Real.rpow_add hσ]
    congr 1
    ring
  rw [hsplit, div_eq_mul_inv, ← Real.rpow_neg hσ.le, mul_assoc]
  exact mul_le_mul_of_nonneg_right hbig (by positivity)

/-- Pointwise form of the third condition: the dyadic bad mass is at most
`(3 log₂(1/σ) + 2) σ^μ + 36 σ`. -/
lemma window_bad_le_of {μ σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    (levels σ : ℝ) * σ ^ μ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ ≤
      (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ + 36 * σ := by
  have hL0 : 0 ≤ 3 * Real.logb 2 (1 / σ) := by
    have : 0 < Real.logb 2 (1 / σ) := Real.logb_pos (by norm_num) (one_lt_one_div hσ hσ1)
    positivity
  have hlev : (levels σ : ℝ) = (⌈3 * Real.logb 2 (1 / σ)⌉₊ : ℝ) + 1 := by
    simp only [levels, Nat.cast_add, Nat.cast_one]
  have hceil1 : (⌈3 * Real.logb 2 (1 / σ)⌉₊ : ℝ) < 3 * Real.logb 2 (1 / σ) + 1 :=
    Nat.ceil_lt_add_one hL0
  have hceil2 : 3 * Real.logb 2 (1 / σ) ≤ (⌈3 * Real.logb 2 (1 / σ)⌉₊ : ℝ) := Nat.le_ceil _
  have hup : (levels σ : ℝ) ≤ 3 * Real.logb 2 (1 / σ) + 2 := by linarith
  have hlo : 3 * Real.logb 2 (1 / σ) ≤ (levels σ : ℝ) := by linarith
  have h2L : (2 : ℝ) ^ (3 * Real.logb 2 (1 / σ)) = (1 / σ) ^ 3 := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    norm_num
  have hpow : (1 / σ) ^ 3 ≤ (2 : ℝ) ^ levels σ := by
    rw [← h2L, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
  have hhalf : (1 / 2 : ℝ) ^ levels σ ≤ σ ^ 3 := by
    rw [one_div_pow]
    have hs : σ ^ 3 = 1 / (1 / σ) ^ 3 := by field_simp
    rw [hs]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hterm2 : 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ ≤ 36 * σ := by
    calc 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ ≤ 36 / σ ^ 2 * σ ^ 3 := by gcongr
      _ = 36 * σ := by field_simp
  have hterm1 : (levels σ : ℝ) * σ ^ μ ≤ (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ :=
    mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg hσ.le _)
  linarith

/-- The bound of `window_bad_le_of` tends to `0` as `σ → 0⁺`. -/
lemma tendsto_window_bad_bound {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun σ : ℝ => (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ + 36 * σ) (𝓝[>] 0) (𝓝 0) := by
  have hfun : (fun σ : ℝ => (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ + 36 * σ) =
      fun σ => -(3 / Real.log 2) * (Real.log σ * σ ^ μ) + 2 * σ ^ μ + 36 * σ := by
    funext σ
    rw [Real.logb, one_div, Real.log_inv]
    ring
  have hlog : Tendsto (fun σ : ℝ => Real.log σ * σ ^ μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero hμ
  have hpow : Tendsto (fun σ : ℝ => σ ^ μ) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto
    rw [Real.zero_rpow hμ.ne'] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [hfun]
  simpa using
    ((hlog.const_mul (-(3 / Real.log 2))).add (hpow.const_mul 2)).add (hid.const_mul 36)

theorem window_params_small {b α α' μ η' C ν β : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hα : 0 ≤ α) (hμ : 0 < μ) (hαα' : α + 2 * μ ≤ α') (hC : 0 < C) (hν : 0 ≤ ν)
    (hνη : ν + μ < η') (hβ : 0 < β) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 8 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      4 < σ ^ μ * (C * (8 * σ) ^ (-b + α)) * σ ^ (b - α') ∧
      4 / σ ^ μ * σ ^ (-ν) ≤ σ ^ (-η') ∧
      (levels σ : ℝ) * σ ^ μ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ ≤ β := by
  -- The hypotheses `0 ≤ b` and `0 ≤ ν` are not needed for these conditions.
  have _ : 0 ≤ b ∧ 0 ≤ ν := ⟨hb0, hν⟩
  have h0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have h1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 256 / C < σ ^ (-μ) :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hμ)).eventually_gt_atTop _
  have h2 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 4 ≤ σ ^ (-(η' - μ - ν)) :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).eventually_ge_atTop _
  have h3 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ + 36 * σ < β :=
    (tendsto_window_bad_bound hμ).eventually (eventually_lt_nhds hβ)
  obtain ⟨u, hu, hsub⟩ :=
    (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 (h0.and (h1.and (h2.and h3)))
  refine ⟨min u (1 / 8), lt_min hu (by norm_num), min_le_right _ _, fun σ hσ hσ₀ => ?_⟩
  obtain ⟨⟨-, hσ1⟩, hb1, hb2', hb3⟩ := hsub ⟨hσ, hσ₀.trans (min_le_left _ _)⟩
  exact ⟨window_card_gt_of hb2 hα hαα' hC hσ hσ1.le hb1, window_ball_le_of hσ hb2',
    (window_bad_le_of hσ hσ1).trans hb3.le⟩

/-- The same smallness, uniformly in the output exponent `b ≤ 2`. -/
theorem window_params_small_uniform {α α' μ η' C ν β : ℝ}
    (hα : 0 ≤ α) (hμ : 0 < μ) (hαα' : α + 2 * μ ≤ α') (hC : 0 < C)
    (hνη : ν + μ < η') (hβ : 0 < β) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 8 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      (∀ b : ℝ, b ≤ 2 → 4 < σ ^ μ * (C * (8 * σ) ^ (-b + α)) * σ ^ (b - α')) ∧
      4 / σ ^ μ * σ ^ (-ν) ≤ σ ^ (-η') ∧
      (levels σ : ℝ) * σ ^ μ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ ≤ β := by
  have h0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have h1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 256 / C < σ ^ (-μ) :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hμ)).eventually_gt_atTop _
  have h2 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 4 ≤ σ ^ (-(η' - μ - ν)) :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).eventually_ge_atTop _
  have h3 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (3 * Real.logb 2 (1 / σ) + 2) * σ ^ μ + 36 * σ < β :=
    (tendsto_window_bad_bound hμ).eventually (eventually_lt_nhds hβ)
  obtain ⟨u, hu, hsub⟩ :=
    (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 (h0.and (h1.and (h2.and h3)))
  refine ⟨min u (1 / 8), lt_min hu (by norm_num), min_le_right _ _, fun σ hσ hσ₀ => ?_⟩
  obtain ⟨⟨-, hσ1⟩, hb1, hb2', hb3⟩ := hsub ⟨hσ, hσ₀.trans (min_le_left _ _)⟩
  exact ⟨fun b hb2 => window_card_gt_of hb2 hα hαα' hC hσ hσ1.le hb1,
    window_ball_le_of hσ hb2', (window_bad_le_of hσ hσ1).trans hb3.le⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
