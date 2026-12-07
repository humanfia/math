-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/LpFunctionToolkit.lean, DifferentialGeometry/External/DeGiorgi/BallExtensionEstimates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Submission.DG.External.DeGiorgi.BallExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/LpFunctionToolkit.lean ======
section


/-!
# Lp Bare-Function Toolkit

Lp completeness and convergence results that work entirely with **bare functions**
`α → E` and `eLpNorm`, without ever constructing elements of the `Lp E p μ` Banach
space type.

## Motivation

Lean 4's type class synthesis for `EuclideanSpace ℝ (Fin d)` — which unfolds through
`PiLp → WithLp → Pi` — is disproportionately expensive when converting between
bare functions and `Lp` elements via `MemLp.toLp` / `MemLp.coeFn_toLp`.

This toolkit avoids the `Lp` type entirely. Instead of
```
bare function → toLp → Lp → CauchySeq → complete → Lp limit → coeFn → bare function
```
we use
```
bare function → Cauchy in eLpNorm → convergence in measure
  → a.e. convergent subsequence → a.e. limit (AEStronglyMeasurable)
  → MemLp (from eLpNorm bound) → bare function
```

Every step operates on bare functions. No `toLp`, no `coeFn_toLp`.

## Main results

* `BareFunction.exists_memLp_limit_of_cauchy_eLpNorm`: Cauchy in eLpNorm → limit exists
* `BareFunction.memLp_pi_component`: Pi-valued MemLp → component MemLp
* `BareFunction.eLpNorm_pi_component_le`: Component eLpNorm ≤ vector eLpNorm
* `BareFunction.tendsto_eLpNorm_pi_component`: Vector convergence → component convergence
* `BareFunction.exists_pi_limit_of_cauchy_eLpNorm`: Combined Cauchy → limit + components
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace BareFunction

/-! ### MemLp from convergence -/

section General

variable {E : Type*} [NormedAddCommGroup E]

/-- If `f n → g` in eLpNorm and each `f n ∈ Lp`, then `g ∈ Lp`,
provided `g` is AEStronglyMeasurable. Avoids the `Lp` type entirely.

The key observation: `eLpNorm (f n - g) → 0` means `eLpNorm (f N - g) < 1` for
some `N`. Then `eLpNorm g ≤ eLpNorm (f N - g) + eLpNorm (f N) < ∞`. -/
theorem memLp_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g : α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0)) :
    MemLp g p μ := by
  change eLpNorm g p μ < ∞
  -- Find N with eLpNorm (f N - g) < 1
  obtain ⟨N, hN⟩ := (hfg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  -- g = f N - (f N - g), so eLpNorm g ≤ eLpNorm (f N) + eLpNorm (f N - g)
  calc eLpNorm g p μ
      = eLpNorm (f N - (f N - g)) p μ := by congr 1; ext x; simp
    _ ≤ eLpNorm (f N) p μ + eLpNorm (f N - g) p μ :=
        eLpNorm_sub_le hp
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨(hf_memLp N).eLpNorm_lt_top, lt_of_lt_of_le hN (by norm_num)⟩

/-- Lp limit uniqueness: if f_n → g₁ and f_n → g₂ in eLpNorm, then g₁ =ᵐ g₂. -/
theorem ae_eq_of_tendsto_eLpNorm_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g₁ g₂ : α → E}
    (h1 : Tendsto (fun n => eLpNorm (f n - g₁) p μ) atTop (nhds 0))
    (h2 : Tendsto (fun n => eLpNorm (f n - g₂) p μ) atTop (nhds 0)) :
    g₁ =ᵐ[μ] g₂ := by
  -- eLpNorm(g₁ - g₂) is constant, bounded by eLpNorm(g₁ - f n) + eLpNorm(f n - g₂) → 0
  have hzero : eLpNorm (g₁ - g₂) p μ = 0 := le_antisymm (by
    have hbound : ∀ n, eLpNorm (g₁ - g₂) p μ ≤
        eLpNorm (f n - g₁) p μ + eLpNorm (f n - g₂) p μ := by
      intro n
      calc eLpNorm (g₁ - g₂) p μ
          = eLpNorm ((g₁ - f n) + (f n - g₂)) p μ := by
            congr 1; ext x; simp [sub_add_sub_cancel]
        _ ≤ eLpNorm (g₁ - f n) p μ + eLpNorm (f n - g₂) p μ :=
            eLpNorm_add_le hp
        _ = eLpNorm (f n - g₁) p μ + eLpNorm (f n - g₂) p μ := by
            congr 1
            rw [show g₁ - f n = -(f n - g₁) from by
                  ext x
                  simp [sub_eq_add_neg],
                eLpNorm_neg]
    -- Constant ≤ sum → 0, so constant = 0
    have hsum_tendsto : Tendsto (fun n => eLpNorm (f n - g₁) p μ + eLpNorm (f n - g₂) p μ)
        atTop (nhds 0) := by simpa [add_zero] using h1.add h2
    exact ge_of_tendsto hsum_tendsto (Filter.Eventually.of_forall hbound)) bot_le
  have hae_zero := (eLpNorm_eq_zero_iff
    (ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) hp))).mp hzero
  -- g₁ - g₂ =ᵐ 0 → g₁ =ᵐ g₂
  exact hae_zero.mono fun x hx => by simpa [sub_eq_zero] using hx

/-- **Scalar Cauchy → limit.** Generic over codomain E and domain α. -/
theorem scalar_cauchy_to_limit
    [SecondCountableTopology E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hf_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (f nm.1 - f nm.2) p μ) atTop (nhds 0)) :
    ∃ g : α → E,
      MemLp g p μ ∧
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0) := by
  let _ := (inferInstance : (SecondCountableTopology E))
  let _ := hp_top
  -- Same approach as exists_pi_limit_of_cauchy_eLpNorm:
  -- extract controlled Cauchy subsequence → cauchy_complete_eLpNorm → upgrade convergence
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) hp1)
  -- Step A: pair-Cauchy → controlled bound for each ε = (2⁻¹)^(k+1)
  have hpair : ∀ k : ℕ, ∃ M : ℕ, ∀ n m, M ≤ n → M ≤ m →
      eLpNorm (f n - f m) p μ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    intro k
    have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by norm_num) _
    obtain ⟨⟨N₁, N₂⟩, hNM⟩ := (ENNReal.tendsto_atTop_zero.mp hf_cauchy _ hε)
    exact ⟨max N₁ N₂, fun n m hn hm => hNM ⟨n, m⟩
      ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hm⟩⟩
  -- Step B: Make bounds nondecreasing
  choose M_raw hM_raw using hpair
  let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup M_raw
  have hM_ge : ∀ k, M_raw k ≤ M k :=
    fun k => Finset.le_sup (f := M_raw) (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl))
  have hM_mono : Monotone M :=
    fun _ _ hab => Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
  -- Step C: Controlled Cauchy bound
  let f_sub : ℕ → α → E := fun k => f (M k)
  have hf_sub_memLp : ∀ k, MemLp (f_sub k) p μ := fun k => hf_memLp (M k)
  have hf_sub_cau : ∀ K n m, K ≤ n → K ≤ m →
      eLpNorm (f_sub n - f_sub m) p μ < (2⁻¹ : ℝ≥0∞) ^ K := by
    intro K n m hn hm
    calc eLpNorm (f_sub n - f_sub m) p μ
        ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) :=
          hM_raw K (M n) (M m) (le_trans (hM_ge K) (hM_mono hn))
            (le_trans (hM_ge K) (hM_mono hm))
      _ < (2⁻¹ : ℝ≥0∞) ^ K := by
          rw [pow_succ']
          calc (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K
              < 1 * (2⁻¹ : ℝ≥0∞) ^ K :=
                ENNReal.mul_lt_mul_left
                  (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) K).ne'
                  (by simp : (2⁻¹ : ℝ≥0∞) ^ K ≠ ⊤)
                  (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
            _ = (2⁻¹ : ℝ≥0∞) ^ K := one_mul _
  -- Step D: Apply cauchy_complete_eLpNorm
  have hB_sum : ∑' k, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
    simp
  have ⟨g_lim, hg_lim_memLp, hg_lim_tendsto_sub⟩ :=
    MeasureTheory.Lp.cauchy_complete_eLpNorm hp1 hf_sub_memLp hB_sum hf_sub_cau
  -- Step E: Full convergence (same as exists_pi_limit_of_cauchy_eLpNorm)
  refine ⟨g_lim, hg_lim_memLp, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := ENNReal.tendsto_atTop_zero.mp hg_lim_tendsto_sub (ε / 2)
    (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂⟩ := ENNReal.tendsto_atTop_zero.mp
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
    (ε / 2) (ENNReal.half_pos hε.ne')
  let K := max K₁ K₂
  refine ⟨M K, fun n hn => ?_⟩
  have hn_ge : M_raw K ≤ n := le_trans (hM_ge K) hn
  have hMK_ge : M_raw K ≤ M K := hM_ge K
  calc eLpNorm (f n - g_lim) p μ
      = eLpNorm ((f n - f (M K)) + (f_sub K - g_lim)) p μ := by
        congr 1; ext x; simp [f_sub, sub_add_sub_cancel]
    _ ≤ eLpNorm (f n - f (M K)) p μ + eLpNorm (f_sub K - g_lim) p μ :=
        eLpNorm_add_le hp1
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · calc eLpNorm (f n - f (M K)) p μ
              ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) := hM_raw K n (M K) hn_ge hMK_ge
            _ ≤ ε / 2 := hK₂ (K + 1) (Nat.le_add_right K₂ 1 |>.trans
                (Nat.add_le_add_right (le_max_right K₁ K₂) 1))
        · exact hK₁ K (le_max_left K₁ K₂)
    _ = ε := ENNReal.add_halves ε

end General

/-! ### Component-wise results for Pi-valued functions -/

section PiComponent

variable {d : ℕ}

/-- Pi sup norm ≤ sum of component norms (pointwise). -/
private theorem pi_norm_le_sum_norms (f : Fin d → ℝ) :
    ‖f‖ ≤ ∑ i : Fin d, ‖f i‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).mpr ?_
  exact fun j => Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)

/-- Vector eLpNorm ≤ sum of component eLpNorms for Pi-valued functions.
Uses `eLpNorm_mono_real` for the pointwise bound together with
`eLpNorm_sum_le` for ℝ-valued functions, avoiding Pi instance synthesis. -/
theorem eLpNorm_pi_le_sum_component
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : α → (Fin d → ℝ)}
    (hF_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm F p μ ≤ ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
  calc eLpNorm F p μ
      ≤ eLpNorm (fun x => ∑ i : Fin d, ‖F x i‖) p μ :=
        eLpNorm_mono_real
          ((aemeasurable_pi_iff.mpr fun i => (hF_comp_aesm i).aemeasurable).aestronglyMeasurable)
          fun x => pi_norm_le_sum_norms (F x)
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖F x i‖) p μ := by
        let g : Fin d → α → ℝ := fun i x => ‖F x i‖
        suffices h : ∀ (s : Finset (Fin d)),
            eLpNorm (∑ i ∈ s, g i) p μ ≤ ∑ i ∈ s, eLpNorm (g i) p μ by
          have hg_eq : (fun x => ∑ i : Fin d, ‖F x i‖) = ∑ i : Fin d, g i := by
            ext x; simp [g, Finset.sum_apply]
          rw [hg_eq]; simp only [g]; exact h Finset.univ
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [eLpNorm_zero]
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          calc eLpNorm (g a + ∑ i ∈ s, g i) p μ
              ≤ eLpNorm (g a) p μ + eLpNorm (∑ i ∈ s, g i) p μ :=
                eLpNorm_add_le hp1
            _ ≤ eLpNorm (g a) p μ + ∑ i ∈ s, eLpNorm (g i) p μ := by gcongr
    _ = ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
        congr 1; ext i; exact eLpNorm_norm _ (hF_comp_aesm i)

/-- Each component of a Pi-valued AEStronglyMeasurable function is AEStronglyMeasurable.
For `Fin d → ℝ` (NOT `EuclideanSpace`), `continuous_apply` works directly. -/
theorem aestronglyMeasurable_pi_component
    {F : α → (Fin d → ℝ)} (hF : AEStronglyMeasurable F μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => F x i) μ :=
  Continuous.comp_aestronglyMeasurable (continuous_apply i) hF

/-- AEStronglyMeasurable for a Pi-valued function from its components. -/
theorem aestronglyMeasurable_pi_of_components
    {F : α → (Fin d → ℝ)}
    (hF_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable F μ :=
  (aemeasurable_pi_iff.mpr fun i => (hF_comp i).aemeasurable).aestronglyMeasurable

/-- Component eLpNorm ≤ vector eLpNorm for Pi types.
For `Fin d → ℝ` with the sup norm, `‖f i‖ ≤ ‖f‖` is `norm_le_pi_norm`. -/
theorem eLpNorm_pi_component_le
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (i : Fin d) :
    eLpNorm (fun x => F x i) p μ ≤ eLpNorm F p μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · exact eLpNorm_mono (aestronglyMeasurable_pi_component hF i)
      fun x => norm_le_pi_norm (f := F x) i
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

/-- For `F : α → (Fin d → ℝ)` in Lp, each component is in Lp. -/
theorem memLp_pi_component
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (hF : MemLp F p μ) (i : Fin d) :
    MemLp (fun x => F x i) p μ :=
  lt_of_le_of_lt (eLpNorm_pi_component_le i) hF.eLpNorm_lt_top

/-- Vector eLpNorm convergence → component eLpNorm convergence.
Uses `eLpNorm_pi_component_le` via an explicit function equality to avoid
expensive defeq checks. -/
theorem tendsto_eLpNorm_pi_component
    {p : ℝ≥0∞}
    {G : ℕ → α → (Fin d → ℝ)} {Gext : α → (Fin d → ℝ)}
    (hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0))
    (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ) atTop (nhds 0) := by
  -- Key: (fun x => G n x i - Gext x i) = (fun x => (G n x - Gext x) i)
  -- This is definitionally true for Fin d → ℝ (Pi subtraction), but we make it
  -- explicit to avoid expensive defeq checks inside tendsto_of_tendsto.
  have hle : ∀ n, eLpNorm (fun x => G n x i - Gext x i) p μ ≤
      eLpNorm (fun x => G n x - Gext x) p μ := by
    intro n
    -- Rewrite LHS to match eLpNorm_pi_component_le's input
    change eLpNorm (fun x => (G n - Gext) x i) p μ ≤ _
    exact eLpNorm_pi_component_le i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_tendsto
    (fun _ => bot_le) hle

/-- **Combined Cauchy → limit + components for Pi-valued sequences.**
If G n is Cauchy in eLpNorm and each G n is in Lp, then there exists a bare
function Gext in Lp with vector and component convergence.
Reduces to scalar Lp ℝ completeness per component, then reassembles. -/
theorem exists_pi_limit_of_cauchy_eLpNorm
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {G : ℕ → α → (Fin d → ℝ)}
    (hG_memLp : ∀ n, MemLp (G n) p μ)
    (hG_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ) atTop (nhds 0)) :
    ∃ Gext : α → (Fin d → ℝ),
      MemLp Gext p μ ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) p μ) ∧
      Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ)
          atTop (nhds 0) := by
  let _ := hp_top
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) hp1)
  have hcomp_cauchy : ∀ i : Fin d,
      Tendsto (fun nm : ℕ × ℕ =>
        eLpNorm (fun x => G nm.1 x i - G nm.2 x i) p μ) atTop (nhds 0) := by
    intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_cauchy
      (fun _ => bot_le) (fun nm => by
        change eLpNorm ((G nm.1 - G nm.2) · i) p μ ≤
          eLpNorm (fun x => G nm.1 x - G nm.2 x) p μ
        exact eLpNorm_pi_component_le i)
  have hcomp_memLp : ∀ n i, MemLp (fun x => G n x i) p μ :=
    fun n i => memLp_pi_component (hG_memLp n) i
  -- (Avoids the Lp type entirely — pure bare-function approach)
  have hcomp_limit : ∀ i : Fin d, ∃ g_i : α → ℝ,
      MemLp g_i p μ ∧
      Tendsto (fun n => eLpNorm (fun x => G n x i - g_i x) p μ) atTop (nhds 0) := by
    intro i
    -- Component sequence converges in measure (from eLpNorm convergence)
    -- Extract a.e. convergent subsequence, define limit, show convergence
    -- Riesz-Fischer via Mathlib's Lp.cauchy_complete_eLpNorm (bare functions, no Lp type).
    -- Step A: From pair-Cauchy, get controlled bound for each ε = (2⁻¹)^(k+1)
    have hcauchy_i := hcomp_cauchy i
    have hpair : ∀ k : ℕ, ∃ M : ℕ, ∀ n m, M ≤ n → M ≤ m →
        eLpNorm (fun x => G n x i - G m x i) p μ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      intro k
      have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by norm_num) _
      obtain ⟨⟨N₁, N₂⟩, hNM⟩ := (ENNReal.tendsto_atTop_zero.mp hcauchy_i _ hε)
      exact ⟨max N₁ N₂, fun n m hn hm => hNM ⟨n, m⟩
        ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hm⟩⟩
    -- Step B: Make bounds nondecreasing
    choose M_raw hM_raw using hpair
    let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup M_raw
    have hM_ge : ∀ k, M_raw k ≤ M k :=
      fun k => Finset.le_sup (f := M_raw) (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl))
    have hM_mono : Monotone M :=
      fun _ _ hab => Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
    -- Step C: Reindexed sequence f_sub k = G (M k) · i satisfies controlled Cauchy
    let f_sub : ℕ → α → ℝ := fun k x => G (M k) x i
    have hf_sub_memLp : ∀ k, MemLp (f_sub k) p μ := fun k => hcomp_memLp (M k) i
    have hf_sub_cau : ∀ K n m, K ≤ n → K ≤ m →
        eLpNorm (f_sub n - f_sub m) p μ < (2⁻¹ : ℝ≥0∞) ^ K := by
      intro K n m hn hm
      -- eLpNorm ≤ (2⁻¹)^(K+1) < (2⁻¹)^K
      calc eLpNorm (f_sub n - f_sub m) p μ
          ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) :=
            hM_raw K (M n) (M m) (le_trans (hM_ge K) (hM_mono hn))
              (le_trans (hM_ge K) (hM_mono hm))
        _ < (2⁻¹ : ℝ≥0∞) ^ K := by
            rw [pow_succ']
            calc (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K
                < 1 * (2⁻¹ : ℝ≥0∞) ^ K :=
                  ENNReal.mul_lt_mul_left
                    (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) K).ne'
                    (by simp : (2⁻¹ : ℝ≥0∞) ^ K ≠ ⊤)
                    (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
              _ = (2⁻¹ : ℝ≥0∞) ^ K := one_mul _
    -- Step D: Apply Mathlib's cauchy_complete_eLpNorm (bare-function Riesz-Fischer)
    have hB_sum : ∑' k, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := by
      simp
    obtain ⟨g_lim, hg_lim_memLp, hg_lim_tendsto_sub⟩ :=
      MeasureTheory.Lp.cauchy_complete_eLpNorm (E := ℝ) hp1 hf_sub_memLp hB_sum hf_sub_cau
    -- Step E: Full sequence G n · i → g_lim (not just the subsequence)
    -- Key: for large K, ∀ n ≥ M K:
    --   eLpNorm(G n · i - g_lim) ≤ eLpNorm(G n · i - G (M K) · i) + eLpNorm(f_sub K - g_lim)
    --   where first term ≤ (2⁻¹)^(K+1) (from hM_raw) and second ≤ ε/2 (from hg_lim_tendsto_sub)
    refine ⟨g_lim, hg_lim_memLp, ?_⟩
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    -- Find K₁ with eLpNorm(f_sub k - g_lim) ≤ ε/2 for k ≥ K₁
    obtain ⟨K₁, hK₁⟩ := ENNReal.tendsto_atTop_zero.mp hg_lim_tendsto_sub (ε / 2)
      (ENNReal.half_pos hε.ne')
    -- Find K₂ with (2⁻¹)^(K₂+1) ≤ ε/2
    obtain ⟨K₂, hK₂⟩ := ENNReal.tendsto_atTop_zero.mp
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      (ε / 2) (ENNReal.half_pos hε.ne')
    -- Take K = max K₁ K₂, threshold = M K
    let K := max K₁ K₂
    refine ⟨M K, fun n hn => ?_⟩
    -- n ≥ M K ≥ M_raw K, and M K ≥ M_raw K, so both n and M K satisfy the Cauchy bound
    have hn_ge : M_raw K ≤ n := le_trans (hM_ge K) hn
    have hMK_ge : M_raw K ≤ M K := hM_ge K
    calc eLpNorm (fun x => G n x i - g_lim x) p μ
        = eLpNorm ((fun x => G n x i - G (M K) x i) + (fun x => G (M K) x i - g_lim x)) p μ := by
          congr 1; ext x; simp [sub_add_sub_cancel]
      _ ≤ eLpNorm (fun x => G n x i - G (M K) x i) p μ +
            eLpNorm (fun x => G (M K) x i - g_lim x) p μ :=
          eLpNorm_add_le hp1
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · -- First term: ≤ (2⁻¹)^(K+1) ≤ ε/2
            calc eLpNorm (fun x => G n x i - G (M K) x i) p μ
                ≤ (2⁻¹ : ℝ≥0∞) ^ (K + 1) := hM_raw K n (M K) hn_ge hMK_ge
              _ ≤ ε / 2 := hK₂ (K + 1) (Nat.le_add_right K₂ 1 |>.trans
                  (Nat.add_le_add_right (le_max_right K₁ K₂) 1))
          · -- Second term: eLpNorm(f_sub K - g_lim) ≤ ε/2
            exact hK₁ K (le_max_left K₁ K₂)
      _ = ε := ENNReal.add_halves ε
  choose g_i hg_i_memLp hg_i_tendsto using hcomp_limit
  let Gext : α → (Fin d → ℝ) := fun x i => g_i i x
  -- ‖G n x - Gext x‖_sup ≤ ∑ i |G n x i - g_i i x| (sup ≤ sum for nonneg)
  -- so eLpNorm (G n - Gext) ≤ ∑ i eLpNorm (G n · i - g_i i) → 0
  have hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ)
      atTop (nhds 0) := by
    have hle : ∀ n, eLpNorm (fun x => G n x - Gext x) p μ ≤
        ∑ i : Fin d, eLpNorm (fun x => G n x i - g_i i x) p μ := by
      intro n
      exact eLpNorm_pi_le_sum_component hp1
        (fun i => (hcomp_memLp n i).sub (hg_i_memLp i) |>.aestronglyMeasurable)
    have hsum : Tendsto (fun n => ∑ i : Fin d,
        eLpNorm (fun x => G n x i - g_i i x) p μ) atTop (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin d, (0 : ℝ≥0∞) := by simp
      rw [h0]; exact tendsto_finsetSum Finset.univ (fun i _ => hg_i_tendsto i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) hle
  have hGext_memLp : MemLp Gext p μ :=
    memLp_of_tendsto_eLpNorm hp1 hG_memLp hG_tendsto
  exact ⟨Gext, hGext_memLp,
    fun i => memLp_pi_component hGext_memLp i,
    hG_tendsto,
    fun i => tendsto_eLpNorm_pi_component hG_tendsto i⟩

end PiComponent

end BareFunction
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/LpFunctionToolkit.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/BallExtensionEstimates.lean ======
section


/-!
# Chapter 02: Ball Extension Estimates

This file contains the rough-input extension theorem and its supporting
Cauchy and convergence machinery. It builds on the extension results in
`BallExtension.lean` together with the bare-function `Lp` toolkit.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

-- Componentwise `L^p` Cauchy control produces a Euclidean-valued limit with
-- matching componentwise convergence.
omit [NeZero d] in
private theorem cauchy_Lp_component_limit
    {p : ℝ} (hp : 1 < p)
    {G : ℕ → E → E}
    (hG_comp_memLp : ∀ n i, MemLp (fun x => G n x i) (ENNReal.ofReal p) volume)
    -- COMPONENT-level Cauchy (from the mathematical Cauchy bound argument):
    (hG_comp_cauchy : ∀ i : Fin d, Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x i - G nm.2 x i) (ENNReal.ofReal p) volume)
      atTop (nhds 0)) :
    ∃ Gext : E → E,
      (∀ i : Fin d, MemLp (fun x => Gext x i) (ENNReal.ofReal p) volume) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i)
          (ENNReal.ofReal p) volume) atTop (nhds 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hcomp_limit : ∀ i : Fin d, ∃ g_i : E → ℝ,
      MemLp g_i (ENNReal.ofReal p) volume ∧
      Tendsto (fun n => eLpNorm (fun x => G n x i - g_i x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) := by
    intro i
    exact BareFunction.scalar_cauchy_to_limit hp1 (by simp)
      (fun n => hG_comp_memLp n i) (hG_comp_cauchy i)
  choose g_i hg_i_memLp hg_i_tendsto using hcomp_limit
  -- Assemble vector limit: Gext x = (g_0 x, g_1 x, ..., g_{d-1} x) as EuclideanSpace
  refine ⟨fun x => EuclideanSpace.equiv (ι := Fin d) ℝ |>.symm (fun i => g_i i x),
    fun i => ?_, fun i => ?_⟩
  · change MemLp (g_i i) (ENNReal.ofReal p) volume
    exact hg_i_memLp i
  · change Tendsto
      (fun n => eLpNorm (fun x => G n x i - g_i i x) (ENNReal.ofReal p) volume)
      atTop (nhds 0)
    exact hg_i_tendsto i

omit [NeZero d] in
private theorem aestronglyMeasurable_euclidean_of_components
    {μ : Measure E} {G : E → E}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) μ) :
    AEStronglyMeasurable G μ := by
  have h_ofLp : AEMeasurable (fun x => (WithLp.ofLp (G x) : Fin d → ℝ)) μ := by
    rw [aemeasurable_pi_iff]
    intro i
    simpa using (hG_comp i).aemeasurable
  have h_toLp_cont : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
    simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have h_toLp_meas : Measurable (fun x : Fin d → ℝ => WithLp.toLp 2 x) :=
    h_toLp_cont.measurable
  have h_id : (fun x => WithLp.toLp 2 (WithLp.ofLp (G x))) = G := by
    funext x
    simp
  exact (h_toLp_meas.comp_aemeasurable h_ofLp).aestronglyMeasurable.congr <|
    EventuallyEq.of_eq h_id

omit [NeZero d] in
private theorem euclidean_eLpNorm_le_component_sum
    {μ : Measure E} {p : ℝ} (hp : 1 ≤ p) {F : E → E}
    (hF_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      ∑ i : Fin d, eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ := by
  let δ : Fin d → E → ℝ := fun i x => F x i
  have hPointwise :
      ∀ᵐ x ∂μ, ‖F x‖ ≤ ∑ i : Fin d, ‖δ i x‖ := by
    filter_upwards with x
    have hsplit : F x = ∑ i : Fin d, EuclideanSpace.single i (δ i x) := by
      ext i
      simp [δ, Finset.sum_apply]
    calc
      ‖F x‖ = ‖∑ i : Fin d, EuclideanSpace.single i (δ i x)‖ := by
          rw [hsplit]
      _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (δ i x)‖ := by
          exact norm_sum_le _ _
      _ = ∑ i : Fin d, ‖δ i x‖ := by
          simp [δ]
  calc
    eLpNorm F (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun x => ∑ i : Fin d, ‖δ i x‖) (ENNReal.ofReal p) μ := by
          exact eLpNorm_mono_ae_real
            (aestronglyMeasurable_euclidean_of_components hF_comp_aesm) hPointwise
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖δ i x‖) (ENNReal.ofReal p) μ := by
        have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
        convert eLpNorm_sum_le (s := Finset.univ) (f := fun i => fun x => ‖δ i x‖)
          hp_enn using 1
        congr 1
        ext x
        simp [δ, Finset.sum_apply]
    _ = ∑ i : Fin d, eLpNorm (δ i) (ENNReal.ofReal p) μ := by
        congr 1
        ext i
        exact eLpNorm_norm (δ i) (hF_comp_aesm i)
    _ = ∑ i : Fin d, eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ := by
        simp [δ]

omit [NeZero d] in
private theorem memLp_euclidean_of_components
    {μ : Measure E} {p : ℝ} (hp : 1 ≤ p) {G : E → E}
    (hG_comp : ∀ i : Fin d, MemLp (fun x => G x i) (ENNReal.ofReal p) μ) :
    MemLp G (ENNReal.ofReal p) μ := by
  refine lt_of_le_of_lt
    (euclidean_eLpNorm_le_component_sum (d := d) (μ := μ) (p := p) hp
      (fun i => (hG_comp i).aestronglyMeasurable)) ?_
  have hsum :
      ∑ i : Fin d, eLpNorm (fun x => G x i) (ENNReal.ofReal p) μ < ∞ := by
    have hsum' :
        Finset.sum Finset.univ (fun i : Fin d => eLpNorm (fun x => G x i) (ENNReal.ofReal p) μ) <
          ∞ := by
      exact (ENNReal.sum_lt_top).2 (fun i _ => (hG_comp i).eLpNorm_lt_top)
    simpa using hsum'
  exact hsum

theorem exists_smooth_global_approx_of_unitBallExtension
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ Gext : E → E,
      MemLp (unitBallExtension (d := d) u) (ENNReal.ofReal p) volume ∧
      (∀ i : Fin d, MemLp (fun x => Gext x i) (ENNReal.ofReal p) volume) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖Gext x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) ∧
      ∃ Φ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n)) ∧
        (∀ n, HasCompactSupport (Φ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => Φ n x - unitBallExtension (d := d) u x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) ∧
        ∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - Gext x i)
                (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by
  rcases exists_smooth_W1p_approx_on_unitBall (d := d) (p := p) hp hw with
    ⟨ψ, hψ_smooth, hψ_cpt, hψ_fun, hψ_grad⟩
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  -- Apply Layer 3 to each ψ_n
  have h_step : ∀ n,
      ∃ Gψ : E → E,
        MemLp (unitBallExtension (d := d) (ψ n)) (ENNReal.ofReal p) volume ∧
        (∀ i : Fin d, MemLp (fun x => Gψ x i) (ENNReal.ofReal p) volume) ∧
        (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) (ψ n) x|) ^ p ∂volume)
          ≤ CUnitBallExtensionFun d *
            ∫⁻ x in B, (ENNReal.ofReal |ψ n x|) ^ p ∂volume ∧
        (∫⁻ x, (ENNReal.ofReal ‖Gψ x‖) ^ p ∂volume)
          ≤ (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) +
            CUnitBallExtensionGrad d p *
              (∫⁻ x in B, (ENNReal.ofReal |ψ n x|) ^ p ∂volume +
               ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) ∧
        ∃ Φ : ℕ → E → ℝ,
          (∀ m, ContDiff ℝ (⊤ : ℕ∞) (Φ m)) ∧
          (∀ m, HasCompactSupport (Φ m)) ∧
          Tendsto (fun m => eLpNorm (fun x => Φ m x - unitBallExtension (d := d) (ψ n) x)
            (ENNReal.ofReal p) volume) atTop (nhds 0) ∧
          ∀ i : Fin d,
            Tendsto (fun m => eLpNorm
              (fun x => (fderiv ℝ (Φ m) x) (EuclideanSpace.single i 1) - Gψ x i)
              (ENNReal.ofReal p) volume) atTop (nhds 0) :=
    fun n => smooth_input_unitBallExtension_smoothing (d := d) hp (hψ_smooth n) (hψ_cpt n)
  let G : ℕ → E → E := fun n => Classical.choose (h_step n)
  have hV_memLp : ∀ n, MemLp (unitBallExtension (d := d) (ψ n)) (ENNReal.ofReal p) volume :=
    fun n => (Classical.choose_spec (h_step n)).1
  have hG_comp_memLp : ∀ n i, MemLp (fun x => G n x i) (ENNReal.ofReal p) volume :=
    fun n i => (Classical.choose_spec (h_step n)).2.1 i
  have hG_bound : ∀ n,
      (∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume)
        ≤ (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in B, (ENNReal.ofReal |ψ n x|) ^ p ∂volume +
             ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) :=
    fun n => (Classical.choose_spec (h_step n)).2.2.2.1
  have h_step_approx : ∀ n, ∃ Φ : ℕ → E → ℝ,
      (∀ m, ContDiff ℝ (⊤ : ℕ∞) (Φ m)) ∧ (∀ m, HasCompactSupport (Φ m)) ∧
      Tendsto (fun m => eLpNorm (fun x => Φ m x - unitBallExtension (d := d) (ψ n) x)
        (ENNReal.ofReal p) volume) atTop (nhds 0) ∧
      ∀ i : Fin d, Tendsto (fun m => eLpNorm
        (fun x => (fderiv ℝ (Φ m) x) (EuclideanSpace.single i 1) - G n x i)
        (ENNReal.ofReal p) volume) atTop (nhds 0) :=
    fun n => (Classical.choose_spec (h_step n)).2.2.2.2
  have hV_wd : ∀ n i,
      HasWeakPartialDeriv i (fun x => G n x i)
        (unitBallExtension (d := d) (ψ n)) Set.univ := by
    intro n i
    rcases h_step_approx n with ⟨Φn, hΦn_smooth, hΦn_cpt, hΦn_fun, hΦn_grad⟩
    exact (hasWeakPartials_of_global_smoothApprox (d := d) hp
      (hV_memLp n) (fun j => hG_comp_memLp n j)
      hΦn_smooth hΦn_cpt hΦn_fun hΦn_grad) i
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  -- Function energy bound (doesn't need MemLp)
  have huExt_fun_bound :
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in B, (ENNReal.ofReal |u x|) ^ p ∂volume := by
    have h0 := lintegral_rpow_abs_unitBallExtension_sub_le_local (d := d) (p := p)
      (by linarith : 0 < p) (u := u) (v := fun _ => 0)
    simp only [unitBallExtension_zero, sub_zero] at h0
    exact h0
  -- V_n → unitBallExtension u in eLpNorm (doesn't need MemLp for uExt)
  have hV_fun :
      Tendsto (fun n => eLpNorm (fun x => unitBallExtension (d := d) (ψ n) x -
        unitBallExtension (d := d) u x) (ENNReal.ofReal p) volume) atTop (nhds 0) := by
    let K : ℝ≥0∞ := (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p)
    have hbound : ∀ n,
        eLpNorm (fun x => unitBallExtension (d := d) (ψ n) x -
          unitBallExtension (d := d) u x) (ENNReal.ofReal p) volume
        ≤ K * eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB :=
      fun n => eLpNorm_unitBallExtension_sub_le_local (d := d) hp
    have hKψ : Tendsto (fun n => K * eLpNorm (fun x => ψ n x - u x)
        (ENNReal.ofReal p) μB) atTop (nhds 0) := by
      have h := ENNReal.Tendsto.const_mul hψ_fun (Or.inr (show K ≠ ⊤ by simp [K]))
      rwa [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKψ
      (fun _ => bot_le) hbound
  -- MemLp for unitBallExtension u: V_n Cauchy → Lp limit → ae_eq uExt → transfer
  have huExt_memLp : MemLp (unitBallExtension (d := d) u) (ENNReal.ofReal p) volume := by
    -- V_n is pair-Cauchy
    have hψ_memLp_restrict : ∀ n, MemLp (ψ n) (ENNReal.ofReal p) μB :=
      fun n => ((hψ_smooth n).continuous.memLp_of_hasCompactSupport (hψ_cpt n)).restrict B
    have hV_pair : Tendsto (fun nm : ℕ × ℕ =>
        eLpNorm (fun x => unitBallExtension (d := d) (ψ nm.1) x -
          unitBallExtension (d := d) (ψ nm.2) x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) := by
      let K : ℝ≥0∞ := (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p)
      have hKψ_fun : Tendsto (fun n =>
          K * eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB) atTop (nhds 0) := by
        have h := ENNReal.Tendsto.const_mul hψ_fun (Or.inr (show K ≠ ⊤ by simp [K]))
        rwa [mul_zero] at h
      refine tendsto_zero_of_le_pair_sum (fun nm => ?_) hKψ_fun
      calc eLpNorm (fun x => unitBallExtension (d := d) (ψ nm.1) x -
              unitBallExtension (d := d) (ψ nm.2) x) (ENNReal.ofReal p) volume
          ≤ K * eLpNorm (fun x => ψ nm.1 x - ψ nm.2 x) (ENNReal.ofReal p) μB :=
            eLpNorm_unitBallExtension_sub_le_local (d := d) hp
        _ ≤ K * (eLpNorm (fun x => ψ nm.1 x - u x) (ENNReal.ofReal p) μB +
              eLpNorm (fun x => ψ nm.2 x - u x) (ENNReal.ofReal p) μB) := by
            gcongr; rw [show (fun x => ψ nm.1 x - ψ nm.2 x) =
              (fun x => (ψ nm.1 x - u x) - (ψ nm.2 x - u x)) from by ext x; ring]
            exact eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
        _ = K * eLpNorm (fun x => ψ nm.1 x - u x) (ENNReal.ofReal p) μB +
              K * eLpNorm (fun x => ψ nm.2 x - u x) (ENNReal.ofReal p) μB := by ring
    -- Extract Lp limit with MemLp
    obtain ⟨f_lim, hf_lim_memLp, hf_lim_tendsto⟩ :=
      BareFunction.scalar_cauchy_to_limit
        (by simpa using ENNReal.ofReal_le_ofReal hp.le) (by simp) hV_memLp hV_pair
    -- f_lim =ᵐ unitBallExtension u (both are eLpNorm limits of V_n)
    -- eLpNorm(V_n - f_lim) → 0 and eLpNorm(V_n - uExt) → 0, so eLpNorm(f_lim - uExt) = 0
    have hae : f_lim =ᵐ[volume] unitBallExtension (d := d) u := by
      exact BareFunction.ae_eq_of_tendsto_eLpNorm_sub
        (by simpa using ENNReal.ofReal_le_ofReal hp.le)
        hf_lim_tendsto
        (by exact hV_fun)
    exact (memLp_congr_ae hae).mp hf_lim_memLp
  have hG_comp_cauchy : ∀ i : Fin d, Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (fun x => G nm.1 x i - G nm.2 x i) (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
    intro i
    -- ∫ |G nm.1 · i - G nm.2 · i|^p ≤ ∫ ‖exactGrad(ψ nm.1 - ψ nm.2)‖^p
    have hcomp_le : ∀ nm : ℕ × ℕ,
        ∫⁻ x, (ENNReal.ofReal |G nm.1 x i - G nm.2 x i|) ^ p ∂volume ≤
          ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d)
            (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p ∂volume :=
      fun nm => weakGrad_component_cauchy_bound (d := d) hp
        (hψ_smooth nm.1) (hψ_smooth nm.2) (hψ_cpt nm.1) (hψ_cpt nm.2)
        (hV_wd nm.1 i) (hV_wd nm.2 i) (hG_comp_memLp nm.1 i) (hG_comp_memLp nm.2 i)
    have hgrad_bound_nm : ∀ nm : ℕ × ℕ,
        ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d)
          (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p ∂volume ≤
          (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
            ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in B, (ENNReal.ofReal |ψ nm.1 x - ψ nm.2 x|) ^ p ∂volume +
             ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
              ∂volume) :=
      fun nm => exactUnitBallExtensionGrad_bound (d := d) hp
        ((hψ_smooth nm.1).sub (hψ_smooth nm.2))
    have hfull_le : ∀ nm : ℕ × ℕ,
        ∫⁻ x, (ENNReal.ofReal |G nm.1 x i - G nm.2 x i|) ^ p ∂volume ≤
          (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
            ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in B, (ENNReal.ofReal |ψ nm.1 x - ψ nm.2 x|) ^ p ∂volume +
             ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
              ∂volume) :=
      fun nm => le_trans (hcomp_le nm) (hgrad_bound_nm nm)
    have hp0 : (0 : ℝ) < p := by linarith
    -- Convert eLpNorm = (∫⁻ |·|^p)^(1/p)
    suffices hlint : Tendsto (fun nm : ℕ × ℕ =>
        ∫⁻ x, (ENNReal.ofReal |G nm.1 x i - G nm.2 x i|) ^ p ∂volume) atTop (nhds 0) by
      -- eLpNorm(f) = (∫⁻ |f|^p)^(1/p) conversion + Tendsto rpow
      have hconv : ∀ nm : ℕ × ℕ,
          eLpNorm (fun x => G nm.1 x i - G nm.2 x i) (ENNReal.ofReal p) volume =
            (∫⁻ x, (ENNReal.ofReal |G nm.1 x i - G nm.2 x i|) ^ p ∂volume) ^ (1 / p) := by
        intro nm
        have hp_enn_ne : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
        simpa [ENNReal.toReal_ofReal hp0.le, Real.enorm_eq_ofReal_abs] using
          (MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
            (μ := volume) (p := ENNReal.ofReal p) hp_enn_ne (by simp)
            (f := fun x => G nm.1 x i - G nm.2 x i)
            ((hG_comp_memLp nm.1 i).sub (hG_comp_memLp nm.2 i)).aestronglyMeasurable)
      rw [show (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ (1 / p) from by
        rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)]]
      exact Filter.Tendsto.congr (fun nm => (hconv nm).symm)
        (hlint.ennrpow_const (1 / p))
    -- Auxiliary: ψ_n restricted to B is MemLp
    have hψ_memLp_restrict : ∀ n, MemLp (ψ n) (ENNReal.ofReal p) μB :=
      fun n => ((hψ_smooth n).continuous.memLp_of_hasCompactSupport (hψ_cpt n)).restrict B
    -- Function term: ∫_B |ψ nm.1 - ψ nm.2|^p → 0
    have hfun_pair : Tendsto (fun nm : ℕ × ℕ =>
        ∫⁻ x in B, (ENNReal.ofReal |ψ nm.1 x - ψ nm.2 x|) ^ p ∂volume) atTop (nhds 0) := by
      have hpair_eLpNorm : Tendsto (fun nm : ℕ × ℕ =>
          eLpNorm (fun x => ψ nm.1 x - ψ nm.2 x) (ENNReal.ofReal p) μB) atTop (nhds 0) := by
        refine tendsto_zero_of_le_pair_sum (fun nm => ?_) hψ_fun
        rw [show (fun x => ψ nm.1 x - ψ nm.2 x) =
          (fun x => (ψ nm.1 x - u x) - (ψ nm.2 x - u x)) from by ext x; ring]
        exact eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
      have hconv_fun : ∀ nm : ℕ × ℕ,
          ∫⁻ x in B, (ENNReal.ofReal |ψ nm.1 x - ψ nm.2 x|) ^ p ∂volume =
            eLpNorm (fun x => ψ nm.1 x - ψ nm.2 x) (ENNReal.ofReal p) μB ^ p := by
        intro nm
        simpa only [Real.norm_eq_abs] using
          (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB)
            (f := fun x => ψ nm.1 x - ψ nm.2 x) hp0
            (((hψ_smooth nm.1).continuous.sub
              (hψ_smooth nm.2).continuous).aestronglyMeasurable))
      simp_rw [hconv_fun]
      rw [show (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ p from by rw [ENNReal.zero_rpow_of_pos hp0]]
      exact hpair_eLpNorm.ennrpow_const p
    -- Gradient term: ∫_B ‖∇(ψ nm.1 - ψ nm.2)‖^p → 0
    -- Strategy: ‖fderiv f x‖ = ‖(fun i => (fderiv f x)(e_i))‖_E by norm_fderiv_eq_norm_partials.
    -- For EuclideanSpace, ‖v‖^p ≤ d^(p/2) * ∑ᵢ |vᵢ|^p (norm-component bridge).
    -- Each component ∫_B |(fderiv(ψ₁-ψ₂))(e_i)|^p → 0 from hψ_grad via triangle.
    have hgrad_pair : Tendsto (fun nm : ℕ × ℕ =>
        ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
          ∂volume) atTop (nhds 0) := by
      -- Step A: Component-level pair Cauchy for each i.
      -- (fderiv(ψ₁-ψ₂))(eᵢ) = (fderiv ψ₁)(eᵢ) - (fderiv ψ₂)(eᵢ) by fderiv_sub.
      -- hψ_grad i says eLpNorm((fderiv ψ_n)(eᵢ) - weakGrad · i) → 0.
      -- By triangle: eLpNorm((fderiv ψ₁)(eᵢ) - (fderiv ψ₂)(eᵢ)) → 0 as pair.
      have hcomp_pair : ∀ j : Fin d, Tendsto (fun nm : ℕ × ℕ =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x)
                (EuclideanSpace.single j 1))
            (ENNReal.ofReal p) μB) atTop (nhds 0) := by
        intro j
        have hpair_comp_eLpNorm : Tendsto (fun nm : ℕ × ℕ =>
            eLpNorm (fun x => (fderiv ℝ (ψ nm.1) x) (EuclideanSpace.single j 1) -
              (fderiv ℝ (ψ nm.2) x) (EuclideanSpace.single j 1))
              (ENNReal.ofReal p) μB) atTop (nhds 0) := by
          refine tendsto_zero_of_le_pair_sum (fun nm => ?_) (hψ_grad j)
          rw [show (fun x => (fderiv ℝ (ψ nm.1) x) (EuclideanSpace.single j 1) -
              (fderiv ℝ (ψ nm.2) x) (EuclideanSpace.single j 1)) =
            (fun x => ((fderiv ℝ (ψ nm.1) x) (EuclideanSpace.single j 1) - hw.weakGrad x j) -
              ((fderiv ℝ (ψ nm.2) x) (EuclideanSpace.single j 1) - hw.weakGrad x j))
            from by ext x; ring]
          exact eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
        refine (Filter.tendsto_congr fun nm => eLpNorm_congr_ae ?_).mpr hpair_comp_eLpNorm
        filter_upwards with x
        exact congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
          (fderiv_sub ((hψ_smooth nm.1).differentiable (by simp)).differentiableAt
            ((hψ_smooth nm.2).differentiable (by simp)).differentiableAt)
      let H : (ℕ × ℕ) → E → E := fun nm x =>
        WithLp.toLp 2 fun j =>
          (fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x)
            (EuclideanSpace.single j 1)
      have hH_pair : Tendsto (fun nm : ℕ × ℕ =>
          eLpNorm (H nm) (ENNReal.ofReal p) μB) atTop (nhds 0) := by
        have hle : ∀ nm : ℕ × ℕ,
            eLpNorm (H nm) (ENNReal.ofReal p) μB ≤
              ∑ j : Fin d, eLpNorm (fun x => H nm x j) (ENNReal.ofReal p) μB := by
          intro nm
          refine euclidean_eLpNorm_le_component_sum (d := d) (μ := μB) (p := p) hp.le ?_
          intro j
          have hmeas :
              Measurable (fun x =>
                (fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x)
                  (EuclideanSpace.single j 1)) := by
            exact ((((hψ_smooth nm.1).sub (hψ_smooth nm.2)).continuous_fderiv
              (by simp)).clm_apply continuous_const).measurable
          simpa [H, PiLp.toLp_apply] using hmeas.aestronglyMeasurable
        have hsum : Tendsto (fun nm : ℕ × ℕ =>
            ∑ j : Fin d, eLpNorm (fun x => H nm x j) (ENNReal.ofReal p) μB)
            atTop (nhds 0) := by
          have h0 : (0 : ℝ≥0∞) = ∑ _j : Fin d, (0 : ℝ≥0∞) := by simp
          rw [h0]
          exact tendsto_finsetSum Finset.univ (fun j _ => by
            simpa [H, PiLp.toLp_apply] using hcomp_pair j)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ => bot_le) hle
      have hconv : ∀ nm : ℕ × ℕ,
          ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
            ∂volume =
            eLpNorm (H nm) (ENNReal.ofReal p) μB ^ p := by
        intro nm
        calc
          ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x‖) ^ p
              ∂volume
              = ∫⁻ x in B, (ENNReal.ofReal ‖H nm x‖) ^ p ∂volume := by
                  congr 1
                  ext x
                  simp [H, norm_fderiv_eq_norm_partials_local (d := d)]
          _ = eLpNorm (H nm) (ENNReal.ofReal p) μB ^ p := by
                have hH_aesm : AEStronglyMeasurable (H nm) μB := by
                  refine aestronglyMeasurable_euclidean_of_components (d := d) (μ := μB) ?_
                  intro j
                  have hmeas :
                      Measurable (fun x =>
                        (fderiv ℝ (fun x => ψ nm.1 x - ψ nm.2 x) x)
                          (EuclideanSpace.single j 1)) :=
                    ((((hψ_smooth nm.1).sub (hψ_smooth nm.2)).continuous_fderiv
                      (by simp)).clm_apply continuous_const).measurable
                  simpa [H, PiLp.toLp_apply] using hmeas.aestronglyMeasurable
                simpa [μB] using
                  (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB) hp0 hH_aesm)
      simp_rw [hconv]
      rw [show (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ p from by
        rw [ENNReal.zero_rpow_of_pos hp0]]
      exact hH_pair.ennrpow_const p
    -- Combine: bound = grad_pair + C * (fun_pair + grad_pair), all → 0
    have hC_ne_top : CUnitBallExtensionGrad d p ≠ ⊤ := by
      unfold CUnitBallExtensionGrad
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => bot_le) hfull_le
    have hsum := hfun_pair.add hgrad_pair
    rw [add_zero] at hsum
    have hCmul := ENNReal.Tendsto.const_mul hsum (Or.inr hC_ne_top)
    rw [mul_zero] at hCmul
    have hfinal := hgrad_pair.add hCmul
    rwa [add_zero] at hfinal
  obtain ⟨Gext, hGext_comp_memLp, hG_comp_tendsto⟩ :=
    cauchy_Lp_component_limit (d := d) hp hG_comp_memLp hG_comp_cauchy
  have hweak : ∀ i : Fin d,
      HasWeakPartialDeriv i (fun x => Gext x i)
        (unitBallExtension (d := d) u) Set.univ := by
    intro i
    exact HasWeakPartialDeriv.of_eLpNormApprox_p (d := d) (Ω := Set.univ) isOpen_univ hp
      (by rw [Measure.restrict_univ]; exact huExt_memLp)
      (by rw [Measure.restrict_univ]; exact hGext_comp_memLp i)
      (fun n => hV_wd n i)
      (fun n => by rw [Measure.restrict_univ]; exact (hV_memLp n).sub huExt_memLp)
      (by rw [Measure.restrict_univ]; exact hV_fun)
      (fun n => by rw [Measure.restrict_univ]; exact (hG_comp_memLp n i).sub (hGext_comp_memLp i))
      (by rw [Measure.restrict_univ]; exact hG_comp_tendsto i)
  let hwExt : MemW1pWitness (ENNReal.ofReal p)
      (unitBallExtension (d := d) u) Set.univ :=
    { memLp := by rw [Measure.restrict_univ]; exact huExt_memLp
      weakGrad := Gext
      weakGrad_component_memLp := by
        intro i; rw [Measure.restrict_univ]; exact hGext_comp_memLp i
      isWeakGrad := hweak }
  rcases exists_global_smooth_W1p_approx_of_localizedWitness
      (d := d) (Ω := Set.univ) isOpen_univ hp hwExt
      (unitBallExtension_hasCompactSupport (d := d) u) (Set.subset_univ _) with
    ⟨Φ, hΦ_smooth, hΦ_cpt, hΦ_fun, hΦ_grad⟩
  refine ⟨Gext, huExt_memLp, hGext_comp_memLp, huExt_fun_bound, ?_,
    Φ, hΦ_smooth, hΦ_cpt, hΦ_fun, ?_⟩
  · -- Gradient energy bound via semicontinuity
    -- Each G_n satisfies: ∫ ‖G_n‖^p ≤ bound(ψ_n).
    -- G_n → Gext in Lp (componentwise), so ∫ ‖Gext‖^p ≤ lim bound(ψ_n) = bound(u).
    --        (2) component eLpNorm ≤ vector eLpNorm (pre-compiled in geometry)
    -- This uses G n → Gext componentwise in Lp, hence a.e. along a subsequence,
    -- then Fatou's lemma on ‖·‖^p (or norm-equivalence + component Fatou).
    have hFatou : (∫⁻ x, (ENNReal.ofReal ‖Gext x‖) ^ p ∂volume) ≤
        atTop.liminf (fun n => ∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume) := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hG_aesm : ∀ n, AEStronglyMeasurable (G n) volume := by
        intro n
        exact aestronglyMeasurable_euclidean_of_components (d := d) (μ := volume)
          (fun i => (hG_comp_memLp n i).aestronglyMeasurable)
      have hGext_aesm : AEStronglyMeasurable Gext volume :=
        aestronglyMeasurable_euclidean_of_components (d := d) (μ := volume)
          (fun i => (hGext_comp_memLp i).aestronglyMeasurable)
      have hGext_memLp_vec : MemLp Gext (ENNReal.ofReal p) volume :=
        memLp_euclidean_of_components (d := d) (μ := volume) hp.le
          (fun i => hGext_comp_memLp i)
      have hG_tendsto : Tendsto
          (fun n => eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
        have hle : ∀ n,
            eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume ≤
              ∑ i : Fin d, eLpNorm (fun x => G n x i - Gext x i) (ENNReal.ofReal p) volume := by
          intro n
          exact euclidean_eLpNorm_le_component_sum (d := d) (μ := volume) (p := p) hp.le
            (fun i =>
              ((hG_comp_memLp n i).aestronglyMeasurable.sub
                (hGext_comp_memLp i).aestronglyMeasurable))
        have hsum : Tendsto (fun n =>
            ∑ i : Fin d, eLpNorm (fun x => G n x i - Gext x i) (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by
          have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin d, (0 : ℝ≥0∞) := by simp
          rw [h0]
          exact tendsto_finsetSum Finset.univ (fun i _ => hG_comp_tendsto i)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ => bot_le) hle
      have hGnorm_tendsto :
          Tendsto (fun n => eLpNorm (G n) (ENNReal.ofReal p) volume)
            atTop (nhds (eLpNorm Gext (ENNReal.ofReal p) volume)) := by
        have hle : ∀ n, eLpNorm (G n) (ENNReal.ofReal p) volume ≤
            eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume +
              eLpNorm Gext (ENNReal.ofReal p) volume := by
          intro n
          calc eLpNorm (G n) (ENNReal.ofReal p) volume
              = eLpNorm (fun x => (G n x - Gext x) + Gext x) (ENNReal.ofReal p) volume := by
                  congr 1
                  ext x
                  simp
            _ ≤ eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume +
                  eLpNorm Gext (ENNReal.ofReal p) volume :=
                eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
        have hge : ∀ n, eLpNorm Gext (ENNReal.ofReal p) volume ≤
            eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume +
              eLpNorm (G n) (ENNReal.ofReal p) volume := by
          intro n
          calc eLpNorm Gext (ENNReal.ofReal p) volume
              = eLpNorm (fun x => (Gext x - G n x) + G n x) (ENNReal.ofReal p) volume := by
                  congr 1
                  ext x
                  simp
            _ ≤ eLpNorm (fun x => Gext x - G n x) (ENNReal.ofReal p) volume +
                  eLpNorm (G n) (ENNReal.ofReal p) volume :=
                eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp.le)
            _ = eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume +
                  eLpNorm (G n) (ENNReal.ofReal p) volume := by
                have hneg_eq :
                    eLpNorm (fun x => Gext x - G n x) (ENNReal.ofReal p) volume =
                      eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume := by
                  calc
                    eLpNorm (fun x => Gext x - G n x) (ENNReal.ofReal p) volume
                        = eLpNorm (fun x => -(G n x - Gext x)) (ENNReal.ofReal p) volume := by
                            congr 1
                            ext x
                            simp
                    _ = eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume := by
                          change eLpNorm (-(fun x => G n x - Gext x))
                            (ENNReal.ofReal p) volume = _
                          exact eLpNorm_neg (fun x => G n x - Gext x)
                            (ENNReal.ofReal p) volume
                simp [hneg_eq]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
          (fun n => tsub_le_iff_right.mpr (by simpa [add_comm] using hge n))
          (fun n => hle n)
        · have hsub :
              Tendsto
                (fun n =>
                  eLpNorm Gext (ENNReal.ofReal p) volume -
                    eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume)
                atTop (nhds (eLpNorm Gext (ENNReal.ofReal p) volume - 0)) := by
              change Tendsto
                ((fun x => eLpNorm Gext (ENNReal.ofReal p) volume - x) ∘
                  fun n => eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume)
                atTop (nhds (eLpNorm Gext (ENNReal.ofReal p) volume - 0))
              exact ((ENNReal.continuous_sub_left hGext_memLp_vec.eLpNorm_ne_top).tendsto 0).comp
                hG_tendsto
          simpa using hsub
        · have hadd :
              Tendsto
                (fun n =>
                  eLpNorm (fun x => G n x - Gext x) (ENNReal.ofReal p) volume +
                    eLpNorm Gext (ENNReal.ofReal p) volume)
                atTop (nhds (0 + eLpNorm Gext (ENNReal.ofReal p) volume)) := by
              exact hG_tendsto.add tendsto_const_nhds
          rwa [zero_add] at hadd
      have hpow_tendsto : Tendsto
          (fun n => ∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume)
          atTop (nhds (∫⁻ x, (ENNReal.ofReal ‖Gext x‖) ^ p ∂volume)) := by
        have hEq : ∀ n,
            ∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume =
              eLpNorm (G n) (ENNReal.ofReal p) volume ^ p := by
          intro n
          simpa using
            (lintegral_rpow_norm_eq_eLpNorm_pow (μ := volume) hp0 (hG_aesm n))
        have hEqLim :
            ∫⁻ x, (ENNReal.ofReal ‖Gext x‖) ^ p ∂volume =
              eLpNorm Gext (ENNReal.ofReal p) volume ^ p := by
          simpa using
            (lintegral_rpow_norm_eq_eLpNorm_pow (μ := volume) hp0 hGext_aesm)
        simp_rw [hEq, hEqLim]
        exact hGnorm_tendsto.ennrpow_const p
      rw [hpow_tendsto.liminf_eq]
    -- Define the RHS as a function of n
    let RHS : ℕ → ℝ≥0∞ := fun n =>
      (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) +
        CUnitBallExtensionGrad d p *
          (∫⁻ x in B, (ENNReal.ofReal |ψ n x|) ^ p ∂volume +
           ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume)
    let RHS_lim : ℝ≥0∞ :=
      (∫⁻ x in B, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
        CUnitBallExtensionGrad d p *
          (∫⁻ x in B, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in B, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume)
    -- bound(ψ n) → bound(u)
    have hRHS_tendsto : Tendsto RHS atTop (nhds RHS_lim) := by
      -- Abbreviations
      let Fn : ℕ → ℝ≥0∞ := fun n =>
        ∫⁻ x in B, (ENNReal.ofReal |ψ n x|) ^ p ∂volume
      let An : ℕ → ℝ≥0∞ := fun n =>
        ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume
      let F_lim : ℝ≥0∞ := ∫⁻ x in B, (ENNReal.ofReal |u x|) ^ p ∂volume
      let A_lim : ℝ≥0∞ := ∫⁻ x in B, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume
      have hp0 : (0 : ℝ) < p := by linarith
      have h1p : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
      -- Reverse triangle: eLpNorm(ψ n - u) → 0 ⟹ eLpNorm(ψ n) → eLpNorm(u).
      have hψ_memLp_B : ∀ n, MemLp (ψ n) (ENNReal.ofReal p) μB :=
        fun n => ((hψ_smooth n).continuous.memLp_of_hasCompactSupport (hψ_cpt n)).restrict B
      have heLpNorm_fun : Tendsto (fun n => eLpNorm (ψ n) (ENNReal.ofReal p) μB)
          atTop (nhds (eLpNorm u (ENNReal.ofReal p) μB)) := by
        -- Upper: eLpNorm(ψ n) ≤ eLpNorm(ψ n - u) + eLpNorm(u)
        have hle : ∀ n, eLpNorm (ψ n) (ENNReal.ofReal p) μB ≤
            eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB +
              eLpNorm u (ENNReal.ofReal p) μB := by
          intro n
          calc eLpNorm (ψ n) (ENNReal.ofReal p) μB
              = eLpNorm (fun x => (ψ n x - u x) + u x) (ENNReal.ofReal p) μB := by
                congr 1; ext x; simp
            _ ≤ eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB +
                  eLpNorm u (ENNReal.ofReal p) μB :=
                eLpNorm_add_le h1p
        -- Lower: eLpNorm(u) ≤ eLpNorm(ψ n - u) + eLpNorm(ψ n)
        have hge : ∀ n, eLpNorm u (ENNReal.ofReal p) μB ≤
            eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB +
              eLpNorm (ψ n) (ENNReal.ofReal p) μB := by
          intro n
          calc eLpNorm u (ENNReal.ofReal p) μB
              = eLpNorm (fun x => (u x - ψ n x) + ψ n x) (ENNReal.ofReal p) μB := by
                congr 1; ext x; simp
            _ ≤ eLpNorm (fun x => u x - ψ n x) (ENNReal.ofReal p) μB +
                  eLpNorm (ψ n) (ENNReal.ofReal p) μB :=
                eLpNorm_add_le h1p
            _ = eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB +
                  eLpNorm (ψ n) (ENNReal.ofReal p) μB := by
                have hneg_eq :
                    eLpNorm (fun x => u x - ψ n x) (ENNReal.ofReal p) μB =
                      eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB := by
                  calc
                    eLpNorm (fun x => u x - ψ n x) (ENNReal.ofReal p) μB
                        = eLpNorm (fun x => -(ψ n x - u x)) (ENNReal.ofReal p) μB := by
                            congr 1
                            ext x
                            ring
                    _ = eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB := by
                          change eLpNorm (-(fun x => ψ n x - u x)) (ENNReal.ofReal p) μB = _
                          exact eLpNorm_neg (fun x => ψ n x - u x) (ENNReal.ofReal p) μB
                simp [hneg_eq]
        -- Squeeze: eLpNorm(u) - eLpNorm(ψ n - u) ≤ eLpNorm(ψ n) ≤ eLpNorm(ψ n - u) + eLpNorm(u)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
          (fun n => by
            have hge' : eLpNorm u (ENNReal.ofReal p) μB ≤
                eLpNorm (ψ n) (ENNReal.ofReal p) μB +
                  eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB := by
              simpa [add_comm] using hge n
            exact tsub_le_iff_right.mpr hge')
          (fun n => hle n)
        · have hsub :
              Tendsto
                (fun n =>
                  eLpNorm u (ENNReal.ofReal p) μB -
                    eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB)
                atTop (nhds (eLpNorm u (ENNReal.ofReal p) μB - 0)) := by
              change Tendsto
                ((fun x => eLpNorm u (ENNReal.ofReal p) μB - x) ∘
                  fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB)
                atTop (nhds (eLpNorm u (ENNReal.ofReal p) μB - 0))
              exact ((ENNReal.continuous_sub_left hw.memLp.eLpNorm_ne_top).tendsto 0).comp hψ_fun
          simpa using hsub
        · have hadd :
              Tendsto
                (fun n =>
                  eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) μB +
                    eLpNorm u (ENNReal.ofReal p) μB)
                atTop (nhds (0 + eLpNorm u (ENNReal.ofReal p) μB)) := by
              exact hψ_fun.add tendsto_const_nhds
          rwa [zero_add] at hadd
      -- Fn n = eLpNorm(ψ n)^p and F_lim = eLpNorm(u)^p
      have hFn_eq : ∀ n, Fn n = eLpNorm (ψ n) (ENNReal.ofReal p) μB ^ p := by
        intro n
        simpa only [Fn, Real.norm_eq_abs] using
          (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB) (f := ψ n) hp0
            (hψ_smooth n).continuous.aestronglyMeasurable)
      have hF_lim_eq : F_lim = eLpNorm u (ENNReal.ofReal p) μB ^ p := by
        simpa only [F_lim, Real.norm_eq_abs] using
          (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB) (f := u) hp0
            hw.memLp.aestronglyMeasurable)
      have hFn_tendsto : Tendsto Fn atTop (nhds F_lim) := by
        change Tendsto (fun n => Fn n) atTop (nhds F_lim)
        simp_rw [hFn_eq, hF_lim_eq]
        exact heLpNorm_fun.ennrpow_const p
      -- Component-level: eLpNorm(fderiv(ψ n)(eⱼ) - weakGrad · j) → 0 for each j.
      -- By reverse triangle, eLpNorm(fderiv(ψ n)(eⱼ)) → eLpNorm(weakGrad · j),
      -- hence ∫|comp_j(ψ n)|^p → ∫|comp_j(weakGrad)|^p for each j.
      -- Bridge: ∫‖fderiv(ψ n)‖^p ≈ ∑ⱼ ∫|comp_j(ψ n)|^p up to d^{p/2} (EuclideanSpace).
      -- Since all component integrals converge, the sandwich gives An n → A_lim.
      have hAn_tendsto : Tendsto An atTop (nhds A_lim) := by
        let gradVec : ℕ → E → E := fun n x =>
          WithLp.toLp 2 fun i =>
            (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1)
        have hgradVec_comp_aesm : ∀ n i, AEStronglyMeasurable (fun x => gradVec n x i) μB := by
          intro n i
          have hmeas :
              Measurable (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1)) := by
            exact (((hψ_smooth n).continuous_fderiv (by simp)).clm_apply
              continuous_const).measurable
          simpa [gradVec, PiLp.toLp_apply] using hmeas.aestronglyMeasurable
        have hgradVec_aesm : ∀ n, AEStronglyMeasurable (gradVec n) μB := by
          intro n
          exact aestronglyMeasurable_euclidean_of_components (d := d) (μ := μB)
            (fun i => hgradVec_comp_aesm n i)
        have hweakGrad_aesm : AEStronglyMeasurable hw.weakGrad μB :=
          aestronglyMeasurable_euclidean_of_components (d := d) (μ := μB)
            (fun i => (hw.weakGrad_component_memLp i).aestronglyMeasurable)
        have hweakGrad_memLp_vec : MemLp hw.weakGrad (ENNReal.ofReal p) μB :=
          memLp_euclidean_of_components (d := d) (μ := μB) hp.le
            (fun i => hw.weakGrad_component_memLp i)
        have hgradVec_tendsto : Tendsto
            (fun n => eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB)
            atTop (nhds 0) := by
          have hle : ∀ n,
              eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB ≤
                ∑ i : Fin d,
                  eLpNorm (fun x => gradVec n x i - hw.weakGrad x i) (ENNReal.ofReal p) μB := by
            intro n
            exact euclidean_eLpNorm_le_component_sum (d := d) (μ := μB) (p := p) hp.le
              (fun i => (hgradVec_comp_aesm n i).sub
                (hw.weakGrad_component_memLp i).aestronglyMeasurable)
          have hsum : Tendsto (fun n =>
              ∑ i : Fin d,
                eLpNorm (fun x => gradVec n x i - hw.weakGrad x i) (ENNReal.ofReal p) μB)
              atTop (nhds 0) := by
            have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin d, (0 : ℝ≥0∞) := by simp
            rw [h0]
            exact tendsto_finsetSum Finset.univ (fun i _ => by
              simpa [gradVec, PiLp.toLp_apply] using hψ_grad i)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
            (fun _ => bot_le) hle
        have hgradVec_norm_tendsto :
            Tendsto (fun n => eLpNorm (gradVec n) (ENNReal.ofReal p) μB)
              atTop (nhds (eLpNorm hw.weakGrad (ENNReal.ofReal p) μB)) := by
          have hle : ∀ n, eLpNorm (gradVec n) (ENNReal.ofReal p) μB ≤
              eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB +
                eLpNorm hw.weakGrad (ENNReal.ofReal p) μB := by
            intro n
            calc eLpNorm (gradVec n) (ENNReal.ofReal p) μB
                = eLpNorm (fun x => (gradVec n x - hw.weakGrad x) + hw.weakGrad x)
                    (ENNReal.ofReal p) μB := by
                      congr 1
                      ext x
                      simp
              _ ≤ eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB +
                    eLpNorm hw.weakGrad (ENNReal.ofReal p) μB :=
                  eLpNorm_add_le h1p
          have hge : ∀ n, eLpNorm hw.weakGrad (ENNReal.ofReal p) μB ≤
              eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB +
                eLpNorm (gradVec n) (ENNReal.ofReal p) μB := by
            intro n
            calc eLpNorm hw.weakGrad (ENNReal.ofReal p) μB
                = eLpNorm (fun x => (hw.weakGrad x - gradVec n x) + gradVec n x)
                    (ENNReal.ofReal p) μB := by
                      congr 1
                      ext x
                      simp
              _ ≤ eLpNorm (fun x => hw.weakGrad x - gradVec n x) (ENNReal.ofReal p) μB +
                    eLpNorm (gradVec n) (ENNReal.ofReal p) μB :=
                  eLpNorm_add_le h1p
              _ = eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB +
                    eLpNorm (gradVec n) (ENNReal.ofReal p) μB := by
                  have hneg_eq :
                      eLpNorm (fun x => hw.weakGrad x - gradVec n x) (ENNReal.ofReal p) μB =
                        eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB := by
                    calc
                      eLpNorm (fun x => hw.weakGrad x - gradVec n x) (ENNReal.ofReal p) μB
                          = eLpNorm (fun x => -(gradVec n x - hw.weakGrad x)) (ENNReal.ofReal p)
                            μB := by
                              congr 1
                              ext x
                              simp
                      _ = eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB := by
                            change eLpNorm (-(fun x => gradVec n x - hw.weakGrad x))
                              (ENNReal.ofReal p) μB = _
                            exact eLpNorm_neg (fun x => gradVec n x - hw.weakGrad x)
                              (ENNReal.ofReal p) μB
                  simp [hneg_eq]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
            (fun n => by
              have hge' : eLpNorm hw.weakGrad (ENNReal.ofReal p) μB ≤
                  eLpNorm (gradVec n) (ENNReal.ofReal p) μB +
                    eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB := by
                simpa [add_comm] using hge n
              exact tsub_le_iff_right.mpr hge')
            (fun n => hle n)
          · have hsub :
                Tendsto
                  (fun n =>
                    eLpNorm hw.weakGrad (ENNReal.ofReal p) μB -
                      eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB)
                  atTop (nhds (eLpNorm hw.weakGrad (ENNReal.ofReal p) μB - 0)) := by
                change Tendsto
                  ((fun x => eLpNorm hw.weakGrad (ENNReal.ofReal p) μB - x) ∘
                    fun n => eLpNorm (fun x => gradVec n x - hw.weakGrad x)
                      (ENNReal.ofReal p) μB)
                  atTop (nhds (eLpNorm hw.weakGrad (ENNReal.ofReal p) μB - 0))
                exact
                  ((ENNReal.continuous_sub_left hweakGrad_memLp_vec.eLpNorm_ne_top).tendsto 0).comp
                    hgradVec_tendsto
            simpa using hsub
          · have hadd :
                Tendsto
                  (fun n =>
                    eLpNorm (fun x => gradVec n x - hw.weakGrad x) (ENNReal.ofReal p) μB +
                      eLpNorm hw.weakGrad (ENNReal.ofReal p) μB)
                  atTop (nhds (0 + eLpNorm hw.weakGrad (ENNReal.ofReal p) μB)) := by
                exact hgradVec_tendsto.add tendsto_const_nhds
            rwa [zero_add] at hadd
        have hAn_eq : ∀ n, An n = eLpNorm (gradVec n) (ENNReal.ofReal p) μB ^ p := by
          intro n
          change
            (∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume) =
              eLpNorm (gradVec n) (ENNReal.ofReal p) μB ^ p
          calc
            ∫⁻ x in B, (ENNReal.ofReal ‖fderiv ℝ (ψ n) x‖) ^ p ∂volume
                = ∫⁻ x in B, (ENNReal.ofReal ‖gradVec n x‖) ^ p ∂volume := by
                    congr 1
                    ext x
                    simp [gradVec, norm_fderiv_eq_norm_partials_local (d := d)]
            _ = eLpNorm (gradVec n) (ENNReal.ofReal p) μB ^ p := by
                  simpa [μB] using
                    (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB) hp0 (hgradVec_aesm n))
        have hA_lim_eq : A_lim = eLpNorm hw.weakGrad (ENNReal.ofReal p) μB ^ p := by
          change
            (∫⁻ x in B, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) =
              eLpNorm hw.weakGrad (ENNReal.ofReal p) μB ^ p
          simpa [μB] using
            (lintegral_rpow_norm_eq_eLpNorm_pow (μ := μB) hp0 hweakGrad_aesm)
        rw [hA_lim_eq]
        convert hgradVec_norm_tendsto.ennrpow_const p using 1
        ext n
        exact hAn_eq n
      have hC_ne_top : CUnitBallExtensionGrad d p ≠ ⊤ := by
        unfold CUnitBallExtensionGrad
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      have hsum := hFn_tendsto.add hAn_tendsto
      have hCmul := ENNReal.Tendsto.const_mul hsum (Or.inr hC_ne_top)
      exact hAn_tendsto.add hCmul
    have hliminf_le : atTop.liminf (fun n => ∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume)
        ≤ RHS_lim := by
      calc atTop.liminf (fun n => ∫⁻ x, (ENNReal.ofReal ‖G n x‖) ^ p ∂volume)
          ≤ atTop.liminf RHS := by
            exact Filter.liminf_le_liminf (Eventually.of_forall hG_bound)
              (⟨0, Eventually.of_forall fun _ => bot_le⟩)
              (⟨⊤, fun _ _ => le_top⟩)
        _ = RHS_lim := hRHS_tendsto.liminf_eq
    exact le_trans hFatou hliminf_le
  · -- Gradient convergence: convert Set.univ.indicator to identity
    intro i
    refine (Filter.tendsto_congr fun n => eLpNorm_congr_ae ?_).mpr (hΦ_grad i)
    filter_upwards with x
    exact by
      simp [hwExt]

/-- Packaged explicit unit-ball `W^{1,p}` extension witness, assuming the single
global smoothing theorem above. -/
noncomputable def unitBallExtensionMemW1pWitness
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ :=
  let h := exists_smooth_global_approx_of_unitBallExtension (d := d) hp hw
  let Gext := Classical.choose h
  let hspec := Classical.choose_spec h
  { memLp := by rw [Measure.restrict_univ]; exact hspec.1
    weakGrad := Gext
    weakGrad_component_memLp := by
      intro i; rw [Measure.restrict_univ]; exact hspec.2.1 i
    isWeakGrad := by
      have hΦ := hspec.2.2.2.2
      let Φ := Classical.choose hΦ
      have hΦspec := Classical.choose_spec hΦ
      exact hasWeakPartials_of_global_smoothApprox (d := d) hp
        hspec.1 hspec.2.1 hΦspec.1 hΦspec.2.1 hΦspec.2.2.1 hΦspec.2.2.2 }

theorem exists_unitBall_W1p_extension
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ,
      HasCompactSupport (unitBallExtension (d := d) u) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, unitBallExtension (d := d) u x = u x) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ CUnitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) := by
  -- Build the witness directly from exists_smooth_global_approx (single Classical.choose)
  rcases exists_smooth_global_approx_of_unitBallExtension (d := d) hp hw with
    ⟨Gext, huExt_memLp, hGext_comp_memLp, hfun_bound, hgrad_bound,
     Φ, hΦ_smooth, hΦ_cpt, hΦ_fun, hΦ_grad⟩
  let hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ :=
    { memLp := by rw [Measure.restrict_univ]; exact huExt_memLp
      weakGrad := Gext
      weakGrad_component_memLp := by
        intro i; rw [Measure.restrict_univ]; exact hGext_comp_memLp i
      isWeakGrad :=
        hasWeakPartials_of_global_smoothApprox (d := d) hp
          huExt_memLp hGext_comp_memLp hΦ_smooth hΦ_cpt hΦ_fun hΦ_grad }
  exact ⟨hwExt,
    unitBallExtension_hasCompactSupport (d := d) u,
    fun x hx => unitBallExtension_eq_of_mem_ball (d := d) hx,
    hfun_bound, hgrad_bound⟩

theorem exists_unitBall_W1p_extension'
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ uExt : E → ℝ, ∃ _ : MemW1pWitness (ENNReal.ofReal p) uExt Set.univ,
      HasCompactSupport uExt ∧
      (∀ x ∈ Metric.ball (0 : E) 1, uExt x = u x) := by
  rcases exists_unitBall_W1p_extension (d := d) hp hw with ⟨hwExt, hcpt, heq, _, _⟩
  exact ⟨_, hwExt, hcpt, heq⟩


end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/BallExtensionEstimates.lean ======
