-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/SobolevChainRule.lean, DifferentialGeometry/External/DeGiorgi/StampacchiaTruncation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Submission.DG.External.DeGiorgi.UnitBallApproximation
import Submission.DG.External.DeGiorgi.Common

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/SobolevChainRule.lean ======
section


/-!
# Chapter 02: Sobolev Chain Rule

If `u ∈ W^{1,2}(Ω)` with weak derivative `g` in direction `i`, and `Φ : ℝ → ℝ` is
smooth with bounded derivative and `Φ(0) = 0`, then `Φ ∘ u` has weak partial derivative
`Φ'(u) · g` in direction `i`.

## Proof

1. Fix a test function `φ` with compact support in `Ω`.
2. Find a ball `B ⊆ Ω` containing `tsupport φ`.
3. Restrict `u` to `B`, rescale to the unit ball.
4. Apply `exists_smooth_W12_approx_on_unitBall` to get smooth `ψ_n → u`.
5. Classical chain rule: `∫ Φ(ψ_n) · ∂ᵢφ = -∫ Φ'(ψ_n) · ∂ᵢψ_n · φ`.
6. Pass to the limit:
   - LHS: Φ is Lipschitz, so Φ(ψ_n) → Φ(u) in L².
   - RHS: split as Φ'(ψ_n)(∂ᵢψ_n - g) + (Φ'(ψ_n) - Φ'(u))g;
     first term → 0 by bounded × L² → L¹; second by dominated convergence.

This section isolates the Sobolev chain rule used by the Chapter 02
Stampacchia argument while keeping the proof independent of
`StampacchiaTruncation.lean`.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal Manifold

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Classical chain rule for smooth functions

For smooth `f` and smooth `Φ`, the composition `Φ ∘ f` is smooth with
`∂ᵢ(Φ ∘ f)(x) = Φ'(f(x)) · ∂ᵢf(x)`. The IBP identity follows. -/

/-- If `f : E → ℝ` is smooth on an open set `Ω`, then `Φ ∘ f` satisfies
the weak derivative identity with derivative `Φ'(f) · ∂ᵢf`.
This is just the classical IBP for smooth functions + the classical chain rule. -/
private theorem chain_rule_smooth_ibp
    {Ω : Set E} (hΩ : IsOpen Ω) (i : Fin d)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (_hf_cs : HasCompactSupport f)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (_hΦ0 : Φ 0 = 0) :
    ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, (Φ (f x)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, (deriv Φ (f x) * (fderiv ℝ f x) (EuclideanSpace.single i 1)) * φ x := by
  let _ := (inferInstance : NeZero d)
  have hΦf : ContDiff ℝ (⊤ : ℕ∞) (Φ ∘ f) := hΦ.comp hf
  have hfderiv : ∀ x, fderiv ℝ (Φ ∘ f) x =
      (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x) := by
    intro x
    exact (hΦ.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt |>.fderiv
  have hweak := HasWeakPartialDeriv.of_contDiff (i := i) hΩ (hΦf.of_le (by simp))
  intro φ hφ hφ_cs hφ_supp
  have hkey := hweak φ hφ hφ_cs hφ_supp
  simp only [comp_apply] at hkey
  convert hkey using 2
  congr 1
  ext x
  rw [hfderiv x, ContinuousLinearMap.comp_apply]
  have hΦ_diff : DifferentiableAt ℝ Φ (f x) := hΦ.differentiable (by simp) (f x)
  rw [hΦ_diff.hasDerivAt.hasFDerivAt.fderiv]
  simp [smul_eq_mul, mul_comm]

/-! ## Limit passage lemmas -/

omit [NeZero d] in
private theorem integral_mul_tendsto_of_eLpNorm_tendsto
    {S : Set E} (_hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (h_conv : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0))
    {ψ : E → ℝ} (hψ_bdd : ∃ C, ∀ x, |ψ x| ≤ C)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict S)) :
    Tendsto (fun n => ∫ x in S, f n x * ψ x) atTop
      (nhds (∫ x in S, g x * ψ x)) := by
  obtain ⟨C, hC⟩ := hψ_bdd
  set μ := volume.restrict S
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_lt hS_fin)
  -- Pointwise bound: ‖(f n x - g x) * ψ x‖ₑ ≤ ‖C‖ₑ * ‖f n x - g x‖ₑ
  have h_ptwise : ∀ n x, ‖(f n x - g x) * ψ x‖ₑ ≤ ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ := by
    intro n x
    simp only [enorm_mul]
    calc ‖f n x - g x‖ₑ * ‖ψ x‖ₑ
        = ‖ψ x‖ₑ * ‖f n x - g x‖ₑ := mul_comm _ _
      _ ≤ ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ := by
          gcongr
          rw [enorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (hC x).trans (le_abs_self C)
  -- ‖C‖ₑ is finite
  have hC_ne_top : ‖(C : ℝ)‖ₑ ≠ ⊤ := enorm_ne_top
  -- Bound lintegral: ∫⁻ ‖(f_n - g) * ψ‖ₑ ≤ ‖C‖ₑ * eLpNorm(f_n - g, 1, μ)
  have h_lintegral_bound : ∀ n, ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ ≤
      ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := by
    intro n
    calc ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ
        ≤ ∫⁻ x, ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ ∂μ :=
          lintegral_mono (h_ptwise n)
      _ = ‖(C : ℝ)‖ₑ * ∫⁻ x, ‖f n x - g x‖ₑ ∂μ :=
          lintegral_const_mul' _ _ hC_ne_top
      _ = ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_enorm
            (f := fun x => f n x - g x) ((hf_meas n).sub hg_meas)]
  -- L1 ≤ L2 * vol^{1/2}
  have h_L1_le_L2 : ∀ n, eLpNorm (fun x => f n x - g x) 1 μ ≤
      eLpNorm (fun x => f n x - g x) 2 μ * μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2) :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ((hf_meas n).sub hg_meas)
  -- vol^{1/2} is finite
  have hV_ne_top : μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  -- K := ‖C‖ₑ * vol^{1/2}
  set K : ℝ≥0∞ := ‖(C : ℝ)‖ₑ * μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)
  have hK_ne_top : K ≠ ⊤ := ENNReal.mul_ne_top hC_ne_top hV_ne_top
  -- ∫⁻ ‖(f_n-g)*ψ‖ₑ ≤ K * eLpNorm(f_n-g, 2)
  have h_bound2 : ∀ n, ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ ≤
      K * eLpNorm (fun x => f n x - g x) 2 μ := by
    intro n
    calc ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ
        ≤ ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := h_lintegral_bound n
      _ ≤ ‖(C : ℝ)‖ₑ * (eLpNorm (fun x => f n x - g x) 2 μ *
            μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)) := by gcongr; exact h_L1_le_L2 n
      _ = K * eLpNorm (fun x => f n x - g x) 2 μ := by dsimp [K]; ring
  -- Squeeze: upper bound → 0
  have h_lintegral_tendsto : Tendsto (fun n => ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0) from tendsto_const_nhds) _
      (Eventually.of_forall (fun _ => show (0 : ℝ≥0∞) ≤ _ from bot_le))
      (Eventually.of_forall h_bound2)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_conv (Or.inr hK_ne_top)
  have h_diff_int : ∀ᶠ n in atTop,
      Integrable (fun x => (f n x - g x) * ψ x) μ := by
    have h_diff_memLp : ∀ᶠ n in atTop, MemLp (fun x => f n x - g x) 2 μ := by
      have := h_conv.eventually (gt_mem_nhds ENNReal.zero_lt_top)
      filter_upwards [this] with n hn
      exact hn
    filter_upwards [h_diff_memLp] with n hn
    exact (memLp_one_iff_integrable.mp
      (hn.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))).mul_bdd
      hψ_meas (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x))
  -- ∫ (f_n - g) * ψ → 0
  have h_diff_integral : Tendsto (fun n => ∫ x, (f n x - g x) * ψ x ∂μ) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂μ from by simp]
    apply tendsto_integral_of_L1 (fun _ => (0 : ℝ)) aestronglyMeasurable_zero
    · filter_upwards [h_diff_int] with n hn; exact hn
    · simpa [sub_zero] using h_lintegral_tendsto
  by_cases hgψ_int : Integrable (fun x => g x * ψ x) μ
  · -- g * ψ integrable
    have h_fnψ_int : ∀ᶠ n in atTop, Integrable (fun x => f n x * ψ x) μ := by
      filter_upwards [h_diff_int] with n hn
      have heq : (fun x => f n x * ψ x) = (fun x => (f n x - g x) * ψ x + g x * ψ x) := by
        ext x; ring
      rw [heq]; exact hn.add hgψ_int
    -- The sequence ∫ f_n * ψ ∂μ - ∫ g * ψ ∂μ = ∫ (f_n - g) * ψ ∂μ → 0
    have h_sub_eq : ∀ᶠ n in atTop,
        ∫ x, f n x * ψ x ∂μ - ∫ x, g x * ψ x ∂μ =
        ∫ x, (f n x - g x) * ψ x ∂μ := by
      filter_upwards [h_fnψ_int] with n hn
      rw [← integral_sub hn hgψ_int]
      congr 1; ext x; ring
    have h_sub_tendsto : Tendsto
        (fun n => ∫ x, f n x * ψ x ∂μ - ∫ x, g x * ψ x ∂μ) atTop (nhds 0) :=
      h_diff_integral.congr' (h_sub_eq.mono fun n hn => hn.symm)
    exact tendsto_sub_nhds_zero_iff.mp h_sub_tendsto
  · -- g * ψ not integrable ⟹ f_n * ψ eventually not integrable
    have h_fnψ_not_int : ∀ᶠ n in atTop, ¬Integrable (fun x => f n x * ψ x) μ := by
      filter_upwards [h_diff_int] with n hn hfn
      exact hgψ_int (show Integrable (fun x => g x * ψ x) μ from by
        have heq : (fun x => g x * ψ x) = (fun x => f n x * ψ x - (f n x - g x) * ψ x) := by
          ext x; ring
        rw [heq]; exact hfn.sub hn)
    rw [show (∫ x in S, g x * ψ x) = ∫ x, g x * ψ x ∂μ from rfl,
        show (fun n => ∫ x in S, f n x * ψ x) = (fun n => ∫ x, f n x * ψ x ∂μ) from rfl,
        integral_undef hgψ_int]
    exact tendsto_nhds_of_eventually_eq (h_fnψ_not_int.mono fun n hn => integral_undef hn)

omit [NeZero d] in
private theorem integral_bdd_mul_L1_tendsto
    {S : Set E} (_hS : MeasurableSet S) (_hS_fin : volume S < ⊤)
    {h : ℕ → E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh_bdd : ∀ n x, |h n x| ≤ M)
    {g_diff : ℕ → E → ℝ}
    (hg_int : ∀ n, IntegrableOn (g_diff n) S volume)
    (hg_L1 : Tendsto (fun n => ∫ x in S, ‖g_diff n x‖) atTop (nhds 0))
    {ψ : E → ℝ} {C : ℝ} (hψ_bdd : ∀ x, |ψ x| ≤ C) :
    Tendsto (fun n => ∫ x in S, h n x * g_diff n x * ψ x) atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun n => M * |C| * ∫ x in S, ‖g_diff n x‖)
  · intro n
    -- Pointwise bound: ‖h n x * g_diff n x * ψ x‖ ≤ M * |C| * ‖g_diff n x‖
    have key : ∀ x, ‖h n x * g_diff n x * ψ x‖ ≤ M * |C| * ‖g_diff n x‖ := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |h n x| * |g_diff n x| * |ψ x|
          ≤ M * |g_diff n x| * |C| :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hh_bdd n x) (abs_nonneg _))
            ((hψ_bdd x).trans (le_abs_self C)) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
        _ = M * |C| * |g_diff n x| := by ring
        _ = M * |C| * ‖g_diff n x‖ := by rw [Real.norm_eq_abs]
    calc ‖∫ x in S, h n x * g_diff n x * ψ x‖
        ≤ ∫ x in S, M * |C| * ‖g_diff n x‖ :=
        norm_integral_le_of_norm_le
          ((hg_int n).norm.const_mul _)
          (Eventually.of_forall (fun x => key x))
      _ = M * |C| * ∫ x in S, ‖g_diff n x‖ := integral_const_mul _ _
  · -- M * |C| * ∫_S ‖g_n‖ → 0
    have : Tendsto (fun n => M * |C| * (∫ x in S, ‖g_diff n x‖)) atTop (nhds (M * |C| * 0)) :=
      hg_L1.const_mul (M * |C|)
    simp only [mul_zero] at this; exact this

omit [NeZero d] in
private theorem integral_dominated_convergence_term
    {S : Set E} (_hS : MeasurableSet S)
    {h : ℕ → E → ℝ} {M : ℝ} (hh_bdd : ∀ n x, |h n x| ≤ M)
    (hh_meas : ∀ n, AEStronglyMeasurable (fun x => h n x) (volume.restrict S))
    (hh_ae : ∀ᵐ x ∂(volume.restrict S), Tendsto (fun n => h n x) atTop (nhds 0))
    {w : E → ℝ} (hw_int : IntegrableOn w S volume) :
    Tendsto (fun n => ∫ x in S, h n x * w x) atTop (nhds 0) := by
  rw [show (0 : ℝ) = ∫ _ in S, (0 : ℝ) from by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => |M| * ‖w x‖)
    (μ := volume.restrict S)
  · intro n; exact (hh_meas n).mul hw_int.aestronglyMeasurable
  · exact hw_int.norm.const_mul _
  · intro n; filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hh_bdd n x).trans (le_abs_self M)) (abs_nonneg _)
  · filter_upwards [hh_ae] with x hx
    simpa using hx.mul_const _

/-! ## L² → L¹ and a.e. convergence extraction -/

omit [NeZero d] in
private theorem eLpNorm_one_tendsto_of_eLpNorm_two_tendsto
    {S : Set E} (hS_fin : volume S < ⊤)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in S, ‖f n x - g x‖) atTop (nhds 0) := by
  set μ := volume.restrict S
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_lt hS_fin)
  set K := μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)
  have h_L1_le_L2 : ∀ n, eLpNorm (fun x => f n x - g x) 1 μ ≤
      eLpNorm (fun x => f n x - g x) 2 μ * K :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      ((hf_meas n).sub hg_meas)
  have h_L1_tendsto : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 1 μ)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ * K)
        atTop (nhds 0) from ?_)
      (Eventually.of_forall (fun _ => bot_le))
      (Eventually.of_forall h_L1_le_L2)
    rw [show (0 : ℝ≥0∞) = 0 * K from by simp]
    exact ENNReal.Tendsto.mul_const h (Or.inr (by
      simp only [K]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)))
  have h_eq : ∀ n, ∫ x in S, ‖f n x - g x‖ =
      (eLpNorm (fun x => f n x - g x) 1 μ).toReal := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm
      (f := fun x => f n x - g x) ((hf_meas n).sub hg_meas)]
    exact integral_norm_eq_lintegral_enorm
      ((hf_meas n).sub hg_meas)
  rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal from by simp]
  exact (Filter.Tendsto.congr (fun n => (h_eq n).symm))
    ((ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h_L1_tendsto)

omit [NeZero d] in
private theorem exists_ae_tendsto_of_eLpNorm_tendsto
    {S : Set E} (_hS : MeasurableSet S)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0)) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ᵐ x ∂(volume.restrict S), Tendsto (fun k => f (ns k) x) atTop (nhds (g x)) := by
  have htim : TendstoInMeasure (volume.restrict S) f atTop g := by
    exact MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) h
  exact htim.exists_seq_tendsto_ae

/-! ## Main theorem: chain rule on the unit ball -/

theorem sobolev_chain_rule_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (i : Fin d)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball (0 : E) 1) := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_pos : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hB_fin : volume (Metric.ball (0 : E) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : E) 1).measure_lt_top
  obtain ⟨ψ, hψ_smooth, hψ_cs, hψ_L2, hψ_grad⟩ :=
    exists_smooth_W12_approx_on_unitBall (d := d) hw
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_ae_tendsto_of_eLpNorm_tendsto
    measurableSet_ball
    hψ_L2
  intro φ hφ hφ_cs hφ_supp
  have hIBP : ∀ n,
      ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x := by
    intro n
    exact chain_rule_smooth_ibp isOpen_ball i (hψ_smooth (ns n)) (hψ_cs (ns n)) hΦ hΦ0
      φ hφ hφ_cs hφ_supp
  -- === hLHS ===
  have hLHS : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop
      (nhds (∫ x in Metric.ball (0 : E) 1, Φ (u x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    have hΦ_lip : LipschitzWith (NNReal.mk M hM_pos) Φ :=
      lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
        simp only [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnnorm]
        exact (Real.norm_eq_abs _).symm ▸ hM t)
    have hΦ_ptwise : ∀ n x, ‖Φ (ψ (ns n) x) - Φ (u x)‖ ≤ M * ‖ψ (ns n) x - u x‖ := by
      intro n x
      have := hΦ_lip.dist_le_mul (ψ (ns n) x) (u x)
      rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_mk] at this
    set μ := volume.restrict (Metric.ball (0 : E) 1)
    have hΦψ_L2 : Tendsto (fun n => eLpNorm (fun x => Φ (ψ (ns n) x) - Φ (u x)) 2 μ)
        atTop (nhds 0) := by
      have hψ_sub : Tendsto (fun n => eLpNorm (fun x => ψ (ns n) x - u x) 2 μ)
          atTop (nhds 0) := hψ_L2.comp hns_mono.tendsto_atTop
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n => ‖(M : ℝ)‖ₑ * eLpNorm (fun x => ψ (ns n) x - u x) 2 μ)
          atTop (nhds 0) from ?_)
        (Eventually.of_forall (fun _ => bot_le))
        (Eventually.of_forall (fun n => ?_))
      · rw [show (0 : ℝ≥0∞) = ‖(M : ℝ)‖ₑ * 0 from by simp]
        exact ENNReal.Tendsto.const_mul hψ_sub (Or.inr enorm_ne_top)
      · calc eLpNorm (fun x => Φ (ψ (ns n) x) - Φ (u x)) 2 μ
            ≤ eLpNorm (fun x => M * (ψ (ns n) x - u x)) 2 μ := by
              apply eLpNorm_mono
                ((hΦ.continuous.comp_aestronglyMeasurable
                  ((hψ_smooth (ns n)).continuous.aestronglyMeasurable.restrict)).sub
                  (hΦ.continuous.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable))
                (fun x => ?_)
              calc ‖Φ (ψ (ns n) x) - Φ (u x)‖
                  ≤ M * ‖ψ (ns n) x - u x‖ := hΦ_ptwise n x
                _ = ‖M * (ψ (ns n) x - u x)‖ := by
                    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos]
          _ = ‖(M : ℝ)‖ₑ * eLpNorm (fun x => ψ (ns n) x - u x) 2 μ := by
              rw [show (fun x => M * (ψ (ns n) x - u x)) = M • (fun x => ψ (ns n) x - u x)
                from by ext; simp [smul_eq_mul]]
              exact eLpNorm_const_smul M _ _ _
    have hφ_deriv_cont : Continuous (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ_bdd : ∃ C, ∀ x, |(fderiv ℝ φ x) (EuclideanSpace.single i 1)| ≤ C := by
      obtain ⟨C, hC⟩ := (hφ_cs.fderiv_apply (𝕜 := ℝ)
        (EuclideanSpace.single i 1)).exists_bound_of_continuous
        hφ_deriv_cont
      exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
    exact integral_mul_tendsto_of_eLpNorm_tendsto measurableSet_ball hB_fin
      (fun n => hΦ.continuous.comp_aestronglyMeasurable
        ((hψ_smooth (ns n)).continuous.aestronglyMeasurable.restrict))
      (hΦ.continuous.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
      hΦψ_L2 hφ_bdd hφ_deriv_cont.aestronglyMeasurable.restrict
  -- === hRHS ===
  have hRHS : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x)
      atTop
      (nhds (∫ x in Metric.ball (0 : E) 1,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    obtain ⟨C_φ, hC_φ⟩ : ∃ C, ∀ x, |φ x| ≤ C := by
      obtain ⟨C, hC⟩ := hφ_cs.exists_bound_of_continuous hφ.continuous
      exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
    have hgi_int : IntegrableOn (fun x => hw.weakGrad x i)
        (Metric.ball (0 : E) 1) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) :=
        isFiniteMeasure_restrict.mpr (ne_top_of_lt hB_fin)
      exact (hw.weakGrad_component_memLp i).integrable one_le_two
    -- Term 1: ∫ Φ'(ψ_n)·(∂ᵢψ_n - gi)·φ → 0
    have hT1 : Tendsto
        (fun n => ∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)
        atTop (nhds 0) := by
      have hgrad_L1 : Tendsto
          (fun n => ∫ x in Metric.ball (0 : E) 1,
            ‖(fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖)
          atTop (nhds 0) :=
        eLpNorm_one_tendsto_of_eLpNorm_two_tendsto hB_fin
          (fun n => ((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
            |>.clm_apply continuous_const).aestronglyMeasurable.restrict)
          (hw.weakGrad_component_memLp i).aestronglyMeasurable
          ((hψ_grad i).comp hns_mono.tendsto_atTop)
      exact integral_bdd_mul_L1_tendsto measurableSet_ball hB_fin
        hM_pos (fun n x => hM _)
        (fun n =>
          Integrable.sub
            (((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
              |>.clm_apply continuous_const).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : E) 1) |>.mono_set ball_subset_closedBall)
            hgi_int)
        hgrad_L1 hC_φ
    -- Term 2: ∫ (Φ'(ψ_n) - Φ'(u))·gi·φ → 0
    have hT2 : Tendsto
        (fun n => ∫ x in Metric.ball (0 : E) 1,
          (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x))
        atTop (nhds 0) := by
      apply integral_dominated_convergence_term measurableSet_ball
      · intro n x
        have h1 : |deriv Φ (ψ (ns n) x) - deriv Φ (u x)| ≤
            |deriv Φ (ψ (ns n) x)| + |deriv Φ (u x)| := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (deriv Φ (ψ _ _)),
              ← Real.norm_eq_abs (deriv Φ (u _))]
          exact norm_sub_le _ _
        exact h1.trans (add_le_add (hM _) (hM _))
      · intro n
        have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
        exact ((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict.sub
          (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable))
      · filter_upwards [hns_ae] with x hx
        have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
        -- Φ'(ψ_n(x)) → Φ'(u(x)) since ψ_n(x) → u(x) and Φ' is continuous
        have h1 : Tendsto (fun k => deriv Φ (ψ (ns k) x)) atTop
            (nhds (deriv Φ (u x))) :=
          (hΦ'_cont.tendsto (u x)).comp hx
        rw [show (0 : ℝ) = deriv Φ (u x) - deriv Φ (u x) from by ring]
        exact h1.sub tendsto_const_nhds
      · exact hgi_int.mul_bdd hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
    -- Algebraic rearrangement + combine T1, T2
    -- Key identity: RHS_n(x) = target(x) + T1_integrand(x) + T2_integrand(x)
    have h_split : ∀ n,
        ∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x =
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (u x) * hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) *
          (hw.weakGrad x i * φ x)) := by
      intro n
      -- Integrability of the three summands (each is bounded × L¹ × bounded on finite measure)
      have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
      have hgiφ_int := hgi_int.mul_bdd hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      have hT2_int : IntegrableOn (fun x =>
          (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x))
          (Metric.ball (0 : E) 1) volume :=
        hgiφ_int.bdd_mul
          (((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict.sub
            (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)))
          (Eventually.of_forall (fun x => by
            rw [Real.norm_eq_abs]
            calc |deriv Φ (ψ (ns n) x) - deriv Φ (u x)|
                = ‖deriv Φ (ψ (ns n) x) - deriv Φ (u x)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖deriv Φ (ψ (ns n) x)‖ + ‖deriv Φ (u x)‖ := norm_sub_le _ _
              _ ≤ M + M := by
                  rw [Real.norm_eq_abs, Real.norm_eq_abs]
                  exact add_le_add (hM _) (hM _)))
      have hTarget_int : IntegrableOn (fun x =>
          (deriv Φ (u x) * hw.weakGrad x i) * φ x) (Metric.ball (0 : E) 1) volume :=
        (hgi_int.bdd_mul
          (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM _))).mul_bdd
          hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      have hT1_int : IntegrableOn (fun x =>
          deriv Φ (ψ (ns n) x) *
            ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)
          (Metric.ball (0 : E) 1) volume :=
        ((Integrable.sub
            (((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
              |>.clm_apply continuous_const).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : E) 1) |>.mono_set ball_subset_closedBall)
            hgi_int).bdd_mul
          ((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict)
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM _))).mul_bdd
          hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      -- Use linearity of integral + pointwise identity (as function-level equality)
      have h_eq : (fun x => (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) =
          ((fun x => (deriv Φ (u x) * hw.weakGrad x i) * φ x) +
          (fun x => deriv Φ (ψ (ns n) x) *
            ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)) +
          (fun x => (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x)) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [h_eq, integral_add' (hTarget_int.add hT1_int) hT2_int,
          integral_add' hTarget_int hT1_int]
    -- RHS_n = target + T1_n + T2_n, and T1_n + T2_n → 0
    -- Use sub_tendsto: show ∫ RHS_n - ∫ target = T1_n + T2_n → 0
    apply tendsto_sub_nhds_zero_iff.mp
    have h_sub_eq : ∀ n,
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) -
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (u x) * hw.weakGrad x i) * φ x) =
        (∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) *
          (hw.weakGrad x i * φ x)) := by
      intro n; simp only [h_split n]; ring
    refine (Filter.Tendsto.congr (fun n => (h_sub_eq n).symm) ?_)
    rw [show (0 : ℝ) = 0 + 0 from by ring]
    exact hT1.add hT2
  -- Uniqueness of limits: hIBP says LHS_n = -RHS_n, so limit of LHS = -(limit of RHS)
  have hLHS2 : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop (nhds (-∫ x in Metric.ball (0 : E) 1,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    have hIBP' : (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      (fun n => -∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) := by
      ext n; exact hIBP n
    rw [hIBP']
    exact hRHS.neg
  exact tendsto_nhds_unique hLHS hLHS2

/-! ## Chain rule on an arbitrary ball -/

/-- Chain rule on an arbitrary ball `B(x₀, R)`. Proved by rescaling to the
unit ball and applying `sobolev_chain_rule_unitBall`. -/
private theorem sobolev_chain_rule_ball
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R))
    {i : Fin d}
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball x₀ R) := by
  set hwU := hw.rescaleToUnitBall hR with hwU_def
  -- hwU is a witness for ũ(z) = u(x₀ + R·z) on ball(0,1),
  -- with hwU.weakGrad z i = R * hw.weakGrad (x₀ + R·z) i.
  have hUB := sobolev_chain_rule_unitBall hwU i Φ hΦ hΦ0 hΦ'_bdd
  -- hUB : HasWeakPartialDeriv' i
  --   (fun z => deriv Φ (u(x₀+R·z)) * hwU.weakGrad z i) (fun z => Φ(u(x₀+R·z))) (ball 0 1)
  have cov_helper : ∀ f : E → ℝ,
      ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
        (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
    intro f
    open scoped Pointwise in
    have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
      (Metric.ball (0 : E) 1) hR
    open scoped Pointwise in
    rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
      rw [smul_unitBall hR.ne']
      simp [Real.norm_of_nonneg hR.le]] at hscale
    rw [hscale]
    congr 1
    rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
    exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm
  intro φ hφ hφ_cs hφ_supp
  set T := fun z : E => x₀ + R • z with hT_def
  set ψ : E → ℝ := fun z => φ (x₀ + R • z) with hψ_def
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ.comp (contDiff_const.add ((contDiff_const_smul R).comp contDiff_id))
  have hψ_cs : HasCompactSupport ψ := by
    set h : E ≃ₜ E := (Homeomorph.smulOfNeZero R (hR.ne')).trans (Homeomorph.addLeft x₀)
    exact (show ψ = φ ∘ h from by
      ext z; simp [ψ, h, Homeomorph.smulOfNeZero, Homeomorph.addLeft]) ▸
      hφ_cs.comp_homeomorph h
  have hψ_supp : tsupport ψ ⊆ Metric.ball (0 : E) 1 := by
    intro z hz
    have hcont : Continuous T := continuous_const.add (continuous_const_smul R)
    have h2 := hφ_supp ((tsupport_comp_subset_preimage φ hcont) hz)
    rw [Metric.mem_ball] at h2 ⊢
    rw [dist_zero_right]
    rw [dist_eq_norm] at h2
    have : x₀ + R • z - x₀ = R • z := by abel
    rw [this, norm_smul, Real.norm_of_nonneg hR.le] at h2
    rwa [show R * ‖z‖ < R ↔ ‖z‖ < 1 from by constructor <;> intro hh <;> nlinarith] at h2
  have hUB_applied := hUB ψ hψ_smooth hψ_cs hψ_supp
  -- hUB_applied :
  --   ∫ z in ball 0 1, Φ(u(x₀+R·z)) * (fderiv ℝ ψ z)(single i 1)
  --     = -∫ z in ball 0 1, (Φ'(u(x₀+R·z)) * hwU.weakGrad z i) * ψ z
  -- ψ = φ ∘ T where T z = x₀ + R·z, so fderiv ψ z = fderiv φ (T z) ∘ (R · id).
  -- Hence (fderiv ψ z)(single i 1) = R * (fderiv φ (T z))(single i 1).
  have hfderiv_ψ : ∀ z : E, (fderiv ℝ ψ z) (EuclideanSpace.single i 1) =
      R * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1) := by
    intro z
    have hT_fd : HasFDerivAt T (R • ContinuousLinearMap.id ℝ E) z := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) x₀ z).add
        ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul R)
      have hfun : (fun _ : E => x₀) + R • (⇑(ContinuousLinearMap.id ℝ E)) = T := by
        funext y
        change x₀ + R • y = T y
        rfl
      rw [hfun, zero_add] at h1
      exact h1
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ (x₀ + R • z)) (x₀ + R • z) :=
      ((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h_comp := hφ_at.comp z hT_fd
    rw [show ψ = φ ∘ T from rfl, h_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hgrad_eq : ∀ z : E, hwU.weakGrad z i = R * hw.weakGrad (x₀ + R • z) i := by
    intro z
    simp [hwU_def, MemW1pWitness.rescaleToUnitBall, smul_eq_mul]
  -- LHS of hUB_applied becomes:
  --   ∫ z in B₁, Φ(u(T z)) * R * (fderiv ℝ φ (T z))(single i 1)
  -- = R * ∫ z in B₁, Φ(u(T z)) * (fderiv ℝ φ (T z))(single i 1)
  -- = R * (R^d)⁻¹ * ∫ x in B_R, Φ(u x) * (fderiv ℝ φ x)(single i 1)    [by cov_helper]
  set c := (R ^ Module.finrank ℝ E)⁻¹ with hc_def
  have lhs_eq :
      ∫ z in Metric.ball (0 : E) 1, Φ (u (x₀ + R • z)) *
        (fderiv ℝ ψ z) (EuclideanSpace.single i 1) =
      R * (c * ∫ x in Metric.ball x₀ R,
        Φ (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    simp_rw [hfderiv_ψ, show ∀ z : E,
      Φ (u (x₀ + R • z)) * (R * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1)) =
        R * (Φ (u (x₀ + R • z)) * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    exact cov_helper (fun x => Φ (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
  -- RHS of hUB_applied becomes:
  --   -∫ z in B₁, (Φ'(u(T z)) * R * hw.weakGrad(T z) i) * φ(T z)
  -- = -(R * (R^d)⁻¹ * ∫ x in B_R, (Φ'(u x) * hw.weakGrad x i) * φ x)
  -- (where we factor out R from the inner product using hgrad_eq)
  have rhs_eq :
      -∫ z in Metric.ball (0 : E) 1, (deriv Φ (u (x₀ + R • z)) *
        hwU.weakGrad z i) * ψ z =
      -(R * (c * ∫ x in Metric.ball x₀ R,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    simp_rw [hgrad_eq, hψ_def, show ∀ z : E,
      (deriv Φ (u (x₀ + R • z)) * (R * hw.weakGrad (x₀ + R • z) i)) * φ (x₀ + R • z) =
        R * ((deriv Φ (u (x₀ + R • z)) * hw.weakGrad (x₀ + R • z) i) * φ (x₀ + R • z))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    congr 1
    exact cov_helper (fun x => (deriv Φ (u x) * hw.weakGrad x i) * φ x)
  -- From hUB_applied: lhs_eq.lhs = rhs_eq.lhs
  -- So: R * c * ∫ B_R Φ(u) * ∂ᵢφ = -(R * c * ∫ B_R (Φ'u · gi) · φ)
  -- Since R > 0 and c = (R^d)⁻¹ > 0, we can cancel R * c.
  rw [lhs_eq, rhs_eq] at hUB_applied
  have hRc_pos : 0 < R * c := by
    apply mul_pos hR
    simp only [hc_def]; positivity
  -- hUB_applied : R * (c * LHS) = -(R * (c * RHS))
  -- Cancel R * c > 0.
  nlinarith

/-! ## Localization to general open sets -/

omit [NeZero d] in
/-- The integrals in the weak derivative definition depend only on the values of the
integrand on `tsupport φ`. When `tsupport φ ⊆ Ω' ⊆ Ω`, the set-integral over Ω
equals the set-integral over Ω'. -/
private theorem setIntegral_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} :
    ∫ x in Ω, f x * φ x = ∫ x in Ω', f x * φ x := by
  have h1 : ∀ x, x ∉ Ω' → f x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h2 : ∀ x, x ∉ Ω → f x * φ x = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]

omit [NeZero d] in
/-- The fderiv of φ vanishes outside tsupport φ.
If `x ∉ tsupport φ` then `φ =ᶠ[𝓝 x] 0`, so `fderiv ℝ φ x = 0`. -/
private theorem fderiv_eq_zero_of_notMem_tsupport
    {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 :=
    (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx |>.mono
      (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  rw [Filter.EventuallyEq.fderiv_eq hev]
  simp

omit [NeZero d] in
private theorem setIntegral_fderiv_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} (i : Fin d) :
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    ∫ x in Ω', f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]; simp
  have h2 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]

-- partition-of-unity decomposition of test functions
omit [NeZero d] in
/-- Local-to-global for `HasWeakPartialDeriv'`: if the property holds on every
ball `B(x, r) ⊆ Ω` (with `x ∈ Ω`), then it holds on `Ω`.

The proof uses a smooth partition of unity to decompose a test function `φ`
(with `tsupport φ ⊆ Ω`) into finitely many pieces, each supported in a ball
`B ⊆ Ω`. The IBP identity is applied to each piece on its ball, converted to `Ω`
(since the integrands vanish outside the ball), then summed. -/
private theorem HasWeakPartialDeriv'_of_local
    {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f : E → ℝ}
    (hf_loc : LocallyIntegrable f (volume.restrict Ω))
    (hg_loc : LocallyIntegrable g (volume.restrict Ω))
    (hloc : ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
      HasWeakPartialDeriv' (d := d) i g f (Metric.ball x₀ r)) :
    HasWeakPartialDeriv' (d := d) i g f Ω := by
  intro φ hφ hφ_cs hφ_supp
  set K := tsupport φ
  have hK_compact : IsCompact K := hφ_cs
  have hK_closed : IsClosed K := isClosed_tsupport φ
  -- For each x ∈ K ⊆ Ω, pick a ball in Ω
  have hR : ∀ (x : K), ∃ r, 0 < r ∧ Metric.ball (x : E) r ⊆ Ω := by
    intro ⟨x, hx⟩; exact Metric.isOpen_iff.mp hΩ x (hφ_supp hx)
  set U : K → Set E := fun x => Metric.ball (x : E) (hR x).choose
  have hU_pos : ∀ x : K, 0 < (hR x).choose := fun x => (hR x).choose_spec.1
  have hU_sub : ∀ x : K, U x ⊆ Ω := fun x => (hR x).choose_spec.2
  have hcover : K ⊆ ⋃ (x : K), U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hU_pos ⟨x, hx⟩)⟩
  -- Smooth partition of unity subordinate to {U x}
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK_closed
    U (fun _ => isOpen_ball) hcover
  have hρ_fin_supp : ∀ x, (support (fun k => (ρ k : E → ℝ) x)).Finite :=
    fun x => ρ.locallyFinite.point_finite x
  have hρ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ρ k : E → ℝ) :=
    fun k => contMDiff_iff_contDiff.mp (ρ k).contMDiff
  -- ψ_k := ρ_k * φ is smooth, compactly supported, with tsupport ⊆ ball_k
  have hψ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun x => (ρ k : E → ℝ) x * φ x) :=
    fun k => (hρ_smooth k).mul hφ
  have hψ_tsupp_ρ : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ tsupport (ρ k : E → ℝ) := by
    intro k; apply closure_minimal _ (isClosed_tsupport _)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport _ (left_ne_zero_of_mul hx)
  have hψ_supp_ball : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ U k :=
    fun k => (hψ_tsupp_ρ k).trans (hρ_sub k)
  have hψ_cs : ∀ k, HasCompactSupport (fun x => (ρ k : E → ℝ) x * φ x) := by
    intro k
    apply IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport φ (right_ne_zero_of_mul hx)
  -- φ = Σᶠ ρ_k · φ pointwise
  have hφ_sum : ∀ x, φ x = ∑ᶠ k, (ρ k : E → ℝ) x * φ x := by
    intro x
    by_cases hx : x ∈ K
    · conv_lhs => rw [show φ x = 1 * φ x from (one_mul _).symm, ← ρ.sum_eq_one hx]
      exact finsum_mul' (fun k => (ρ k : E → ℝ) x) (φ x) (hρ_fin_supp x)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- For each k: IBP on ball_k, converted to Ω
  have hIBP_Ω : ∀ k : K,
      ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) =
        -∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro k
    have hIBP_ball := hloc (k : E) (hU_sub k (Metric.mem_ball_self (hU_pos k)))
      (hR k).choose (hU_pos k) (hU_sub k)
      (fun x => (ρ k : E → ℝ) x * φ x) (hψ_smooth k) (hψ_cs k) (hψ_supp_ball k)
    rw [setIntegral_fderiv_eq_of_tsupport_subset (hU_sub k) (hψ_smooth k) (hψ_supp_ball k),
        setIntegral_eq_of_tsupport_subset (hU_sub k) (hψ_supp_ball k)]
    exact hIBP_ball
  -- Finite set S of active POU indices (those with support meeting K)
  have hS_fin : {k : K | (support (ρ k : E → ℝ) ∩ K).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK_compact
  set S := hS_fin.toFinset
  -- φ = Σ_{k ∈ S} ρ_k * φ (finite sum)
  have hfinsum_eq_finset : ∀ x,
      ∑ᶠ k, (ρ k : E → ℝ) x * φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := by
    intro x
    refine finsum_eq_sum_of_support_subset _ (fun k hk => ?_)
    rw [mem_support] at hk
    change k ∈ S; rw [Finite.mem_toFinset]; change (support (ρ k : E → ℝ) ∩ K).Nonempty
    by_cases hx : x ∈ K
    · exact ⟨x, mem_support.mpr (left_ne_zero_of_mul hk), hx⟩
    · exact absurd (image_eq_zero_of_notMem_tsupport hx) (right_ne_zero_of_mul hk)
  have hφ_finsum : ∀ x, φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x :=
    fun x => (hφ_sum x).trans (hfinsum_eq_finset x)
  -- Decompose g·φ and f·∂ᵢφ as finite sums
  have hgφ_sum : ∀ x, g x * φ x = ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro x; conv_lhs => rw [hφ_finsum x]; rw [Finset.mul_sum]
  have hfun_eq : (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) =
      ∑ k ∈ S, (fun x => (ρ k : E → ℝ) x * φ x) := by
    ext x; simp [Finset.sum_apply]
  have hfderiv_sum : ∀ x,
      (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x
    have heq : φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := funext hφ_finsum
    have hfd_sum : fderiv ℝ (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) x =
        ∑ k ∈ S, fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x := by
      rw [hfun_eq]; exact fderiv_sum (fun k _ => (hψ_smooth k).differentiable (by simp) x)
    conv_lhs => rw [show φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x from heq]
    rw [hfd_sum, sum_apply]
  have hf_dφ_sum : ∀ x,
      f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x; rw [hfderiv_sum x, Finset.mul_sum]
  -- Assembly: ∫_Ω f·∂ᵢφ = Σ_k ∫_Ω f·∂ᵢ(ρ_k·φ) = -Σ_k ∫_Ω g·(ρ_k·φ) = -∫_Ω g·φ
  calc ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x in Ω, ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x)
        (EuclideanSpace.single i 1) := by
        congr 1; ext x; exact hf_dφ_sum x
    _ = ∑ k ∈ S, ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x)
      (EuclideanSpace.single i 1) := by
        rw [integral_finsetSum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          have hψk_cont : Continuous (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            ((hψ_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
          have hψk_cs : HasCompactSupport (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            (hψ_cs k).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
          simpa [ψk, smul_eq_mul] using
            hf_loc.integrable_smul_right_of_hasCompactSupport hψk_cont hψk_cs)]
    _ = ∑ k ∈ S, -(∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1; ext k; exact hIBP_Ω k
    _ = -(∑ k ∈ S, ∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) :=
        by rw [Finset.sum_neg_distrib]
    _ = -(∫ x in Ω, ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1
        rw [integral_finsetSum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          simpa [ψk, smul_eq_mul] using
            hg_loc.integrable_smul_right_of_hasCompactSupport
              (hψ_smooth k).continuous (hψ_cs k))]
    _ = -(∫ x in Ω, g x * φ x) := by
        congr 1; congr 1; ext x; exact (hgφ_sum x).symm

/-! ## Main localization theorem -/

/-- Build a `MemW1pWitness` from the propositional `MemW1p` using choice. -/
private noncomputable def MemW1p.toWitness
    {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E} (hu : MemW1p (d := d) p f Ω) :
    MemW1pWitness p f Ω where
  memLp := hu.1
  weakGrad := fun x => (WithLp.toLp 2 fun j => (hu.2 j).choose x : E)
  weakGrad_component_memLp := fun j => by
    change MemLp (fun x => (WithLp.toLp 2 fun j' => (hu.2 j').choose x : E) j) p _
    simpa using (hu.2 j).choose_spec.1
  isWeakGrad := fun j => by
    change HasWeakPartialDeriv (d := d) j
      (fun x => (WithLp.toLp 2 fun j' => (hu.2 j').choose x : E) j) f Ω
    simpa using (hu.2 j).choose_spec.2

theorem sobolev_chain_rule
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g : E → ℝ} {i : Fin d}
    (hwd : HasWeakPartialDeriv' (d := d) i g u Ω)
    (hu : MemW1p 2 u Ω)
    (hg_Lp : MemLp g 2 (volume.restrict Ω))
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i (fun x => deriv Φ (u x) * g x) (fun x => Φ (u x)) Ω := by
  set hw := hu.toWitness with hw_def
  set gi := fun x => hw.weakGrad x i with gi_def
  have hgi_Lp : MemLp gi 2 (volume.restrict Ω) := hw.weakGrad_component_memLp i
  have hgi_weak : HasWeakPartialDeriv (d := d) i gi u Ω := hw.isWeakGrad i
  -- Both are weak i-derivatives of u, both in L²(Ω) ⊆ L^1_loc(Ω).
  have hg_ae : g =ᵐ[volume.restrict Ω] gi := by
    exact HasWeakPartialDeriv.ae_eq hΩ
      (show HasWeakPartialDeriv (d := d) i g u Ω by
        simpa [HasWeakPartialDeriv, HasWeakPartialDeriv'] using hwd)
      hgi_weak
      (hg_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hgi_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  suffices h : HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * gi x) (fun x => Φ (u x)) Ω by
    intro φ hφ hφ_cs hφ_supp
    have key := h φ hφ hφ_cs hφ_supp
    -- Replace gi by g in the RHS using g =ᵐ gi.
    convert key using 2
    -- Goal: ∫_Ω (Φ'(u) * g) * φ = ∫_Ω (Φ'(u) * gi) * φ
    -- Use integral_congr_ae on the restricted measure.
    apply integral_congr_ae
    -- Goal: ∀ᵐ x ∂(volume.restrict Ω), (Φ'(u x) * g x) * φ x = (Φ'(u x) * gi x) * φ x
    filter_upwards [hg_ae] with x hx
    rw [hx]
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_pos : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  -- Use HasWeakPartialDeriv'_of_local: prove on every ball, then extend to Ω.
  apply HasWeakPartialDeriv'_of_local hΩ
  · -- Φ ∘ u is locally integrable on Ω
    have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
      hw.memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hMu_loc : LocallyIntegrable (fun x => M * u x) (volume.restrict Ω) := by
      exact (hu_loc.smul M).congr (Filter.Eventually.of_forall fun _ => rfl)
    have hΦ_lip : LipschitzWith (NNReal.mk M hM_pos) Φ :=
      lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
        simp only [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnnorm]
        exact (Real.norm_eq_abs _).symm ▸ hM t)
    have hΦ_abs_le : ∀ t, |Φ t| ≤ M * |t| := by
      intro t
      have ht := hΦ_lip.dist_le_mul t 0
      simp only [hΦ0, Real.dist_eq, sub_zero, NNReal.coe_mk] at ht
      exact ht
    exact hMu_loc.mono
      (hΦ.continuous.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos] using hΦ_abs_le (u x))
  · -- Φ'(u) · gi is locally integrable on Ω
    have hgi_loc : LocallyIntegrable gi (volume.restrict Ω) :=
      hgi_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hMgi_loc : LocallyIntegrable (fun x => M * gi x) (volume.restrict Ω) := by
      exact (hgi_loc.smul M).congr (Filter.Eventually.of_forall fun _ => rfl)
    exact hMgi_loc.mono
      (((hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable
        hw.memLp.aestronglyMeasurable).mul hgi_Lp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        calc
          ‖deriv Φ (u x) * gi x‖ = |deriv Φ (u x)| * |gi x| := by
            rw [Real.norm_eq_abs, abs_mul]
          _ ≤ M * |gi x| := mul_le_mul_of_nonneg_right (hM (u x)) (abs_nonneg _)
          _ = ‖M * gi x‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos])
  intro x₀ _hx₀ r hr hball
  -- On ball x₀ r ⊆ Ω, restrict the witness and apply sobolev_chain_rule_ball.
  let hw_ball := MemW1pWitness.restrict (d := d) isOpen_ball hball hw
  -- hw_ball.weakGrad = hw.weakGrad (same function, restricted domain)
  -- So hw_ball.weakGrad · i = gi
  -- Apply chain rule on the ball
  -- Apply chain rule on the ball.
  -- sobolev_chain_rule_ball gives:
  --   HasWeakPartialDeriv' i (fun x => deriv Φ (u x) * hw_ball.weakGrad x i) (Φ ∘ u) (ball x₀ r)
  -- Since hw_ball = MemW1pWitness.restrict isOpen_ball hball hw,
  -- hw_ball.weakGrad = hw.weakGrad, so hw_ball.weakGrad x i = gi x.
  -- We unfold to show the two functions are the same.
  exact sobolev_chain_rule_ball hr hw_ball (i := i) Φ hΦ hΦ0 ⟨M, hM⟩

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/SobolevChainRule.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/StampacchiaTruncation.lean ======
section


/-!
# Chapter 02: Stampacchia

This module proves the Stampacchia truncation lemma used in the Sobolev and
iteration machinery.

## Proof strategy

**1D case**: if `f : ℝ → ℝ` is differentiable a.e., then `f' = 0` a.e. on `{f = 0}`.
Key insight: at a point where `f(x) = 0` and `f'(x) ≠ 0`, `x` is an isolated zero.
But isolated points of any set in ℝ are countable (hence measure 0).
So `{f = 0 ∧ f' ≠ 0}` is contained in a countable set and has measure 0.

**d-dimensional case**: reduce to 1D via Fubini. The restriction of `u ∈ W^{1,2}(ℝ^d)`
to a.e. coordinate line is in `W^{1,1}` (hence AC) with the right derivative.
Apply the 1D result on each line, recombine by Fubini.
-/

noncomputable section

open MeasureTheory Metric Set Function intervalIntegral
open scoped NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Section 1: Pointwise 1D Stampacchia -/

/-- **Core lemma**: if `f` is differentiable at `x` with `f(x) = 0` and
`f'(x) ≠ 0`, then `f(x+h) ≠ 0` for all sufficiently small `h ≠ 0`.

Proof: the little-o condition gives `|f(x+h) - c·h| ≤ (|c|/2)·|h|` for small `h`.
Since `f(x) = 0`, triangle inequality gives `|f(x+h)| ≥ |c|·|h|/2 > 0`. -/
theorem deriv_ne_zero_implies_isolated_zero {f : ℝ → ℝ} {x : ℝ} {c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0) (hc : c ≠ 0) :
    ∃ δ > 0, ∀ h, 0 < |h| → |h| < δ → f (x + h) ≠ 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [Asymptotics.isLittleO_iff] at hf
  have hfilt := hf (half_pos hc_pos)
  rw [Filter.eventually_iff_exists_mem] at hfilt
  obtain ⟨S, hS_mem, hS⟩ := hfilt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hS_mem
  refine ⟨δ, hδ_pos, fun h hh_pos hh_lt hf_eq => ?_⟩
  have hh_in : h ∈ S := hδ_sub
    (by simp only [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hh_lt)
  have h1 := hS h hh_in
  simp only [hfx, sub_zero, Real.norm_eq_abs, smul_eq_mul] at h1
  rw [hf_eq, zero_sub, abs_neg, abs_mul] at h1
  nlinarith

/-- Contrapositive: at a non-isolated zero where `f` is differentiable, `f'(x) = 0`. -/
theorem HasDerivAt.deriv_eq_zero_of_zero_and_not_isolated {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0)
    (hni : ∀ δ > 0, ∃ y, y ≠ x ∧ |y - x| < δ ∧ f y = 0) :
    c = 0 := by
  by_contra hc
  obtain ⟨δ, hδ_pos, hδ⟩ := deriv_ne_zero_implies_isolated_zero hf hfx hc
  obtain ⟨y, hy_ne, hy_lt, hy_zero⟩ := hni δ hδ_pos
  exact hδ (y - x) (by rwa [abs_pos, sub_ne_zero]) hy_lt (by rwa [add_sub_cancel])

/-! ## Section 2: Isolated points are countable → a.e. version -/

/-- In ℝ, the set of isolated points of any subset S is countable.

Proof: cover by ⋃_{p,q ∈ ℚ} {unique element of S in (p,q)}.
Each fiber has at most one element (uniqueness), and ℚ × ℚ is countable. -/
theorem countable_isolated (S : Set ℝ) :
    Set.Countable {x ∈ S | ∃ ε > 0, ∀ y ∈ S, dist y x < ε → y = x} := by
  set T := {x ∈ S | ∃ ε > 0, ∀ y ∈ S, dist y x < ε → y = x}
  apply Set.Countable.mono (show T ⊆
    ⋃ p : ℚ, ⋃ q : ℚ, {x ∈ S | (p : ℝ) < x ∧ x < q ∧ ∀ y ∈ S, (p : ℝ) < y → y < q → y = x}
    from ?_)
  · apply Set.countable_iUnion; intro p
    apply Set.countable_iUnion; intro q
    rcases Set.eq_empty_or_nonempty
      {x ∈ S | (p : ℝ) < x ∧ x < q ∧ ∀ y ∈ S, (p : ℝ) < y → y < q → y = x} with h | ⟨z, hz⟩
    · rw [h]; exact Set.countable_empty
    · apply (Set.countable_singleton z).mono
      intro y hy
      simp only [Set.mem_sep_iff] at hy hz
      exact hz.2.2.2 y hy.1 hy.2.1 hy.2.2.1
  · intro x ⟨hxS, ε, hε, hiso⟩
    simp only [Set.mem_iUnion, Set.mem_sep_iff]
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    exact ⟨p, q, hxS, hp2, hq1, fun y hyS hpy hyq => hiso y hyS (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩

/-- **1D Stampacchia (a.e.)**: for `f` differentiable a.e., `f' = 0` a.e. on `{f = 0}`.

Proof: {f=0 ∧ f'≠0 ∧ f differentiable} ⊆ {isolated points of {f=0}}, which is
countable (hence measure 0). The remaining set {f not differentiable} has measure 0
by hypothesis. -/
theorem deriv_eq_zero_ae_on_zeroSet {f : ℝ → ℝ}
    (hf_diff : ∀ᵐ x, HasDerivAt f (deriv f x) x) :
    ∀ᵐ x, f x = 0 → deriv f x = 0 := by
  rw [ae_iff]
  have heq : {x | ¬(f x = 0 → deriv f x = 0)} = {x | f x = 0 ∧ deriv f x ≠ 0} := by
    ext x; simp only [mem_ofPred_eq, Classical.not_imp, ne_eq]
  rw [heq]
  rw [ae_iff] at hf_diff
  apply le_antisymm _ bot_le
  calc volume {x | f x = 0 ∧ deriv f x ≠ 0}
      ≤ volume ({x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} ∪
                {x | ¬HasDerivAt f (deriv f x) x}) := by
        apply measure_mono; intro x ⟨hfx, hdx⟩
        by_cases h : HasDerivAt f (deriv f x) x
        · left; exact ⟨hfx, hdx, h⟩
        · right; exact h
    _ ≤ volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} +
        volume {x | ¬HasDerivAt f (deriv f x) x} := measure_union_le _ _
    _ ≤ volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} + 0 := by
        gcongr; exact hf_diff.le
    _ = volume {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} := add_zero _
    _ ≤ 0 := by
        -- Every such point is isolated in {f = 0}
        have hsub : {x | f x = 0 ∧ deriv f x ≠ 0 ∧ HasDerivAt f (deriv f x) x} ⊆
            {x ∈ {x | f x = 0} | ∃ ε > 0, ∀ y ∈ {x | f x = 0}, dist y x < ε → y = x} := by
          intro x ⟨hfx, hdx, hd⟩
          refine ⟨hfx, ?_⟩
          obtain ⟨δ, hδ, hiso⟩ := deriv_ne_zero_implies_isolated_zero hd hfx hdx
          exact ⟨δ, hδ, fun y hy hyd => by
            by_contra hne
            exact hiso (y - x) (by rwa [abs_pos, sub_ne_zero])
              (by rwa [Real.dist_eq] at hyd) (by rwa [add_sub_cancel])⟩
        calc volume _ ≤ volume _ := measure_mono hsub
          _ = 0 := (countable_isolated _).measure_zero _

/-! ## Section 3: 1D Sobolev → AC → Stampacchia

### Helper lemmas
-/

/-- Smooth (C^1) functions are absolutely continuous on intervals.
Proof: continuous derivative → bounded on compact [a,b] → Lipschitz → AC. -/
private theorem contDiff_ac {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    AbsolutelyContinuousOnInterval φ a b := by
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_uIcc.exists_isMaxOn
    (nonempty_uIcc) ((hφ.continuous_deriv le_rfl).nnnorm.continuousOn)
  exact (Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_uIcc a b)
    (fun x _ => (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun x hx => hx₀_max hx)).absolutelyContinuousOnInterval

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

private lemma integrableOn_Ioo_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc]

private theorem integrableOn_Icc_of_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn g (Icc a b) volume := by
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private theorem integrable_primitive {a b : ℝ} (_hab : a < b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn (fun x => ∫ t in a..x, g t) (Ioo a b) volume := by
  have hcont := intervalIntegral.continuousOn_primitive (μ := volume) (integrableOn_Icc_of_Ioo hg)
  have hcont' : ContinuousOn (fun x => ∫ t in a..x, g t) (Icc a b) :=
    hcont.congr (fun x hx => by simp only [intervalIntegral.integral_of_le hx.1])
  exact (hcont'.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- AC-IBP for the integral function: `∫ F·φ' = -∫ g·φ` where `F(x) = ∫_a^x g`
and `φ` is smooth with compact support in `(a,b)`. -/
private theorem ac_ibp_step {a b : ℝ} (hab : a < b) {g φ : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Ioo a b) :
    ∫ x in a..b, (∫ t in a..x, g t) * deriv φ x =
      -(∫ x in a..b, g x * φ x) := by
  have hg_ii : IntervalIntegrable g volume a b :=
    (uIcc_of_le hab.le ▸ integrableOn_Icc_of_Ioo hg).intervalIntegrable
  have hF_ac := hg_ii.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have ibp := hF_ac.integral_mul_deriv_eq_deriv_mul (contDiff_ac (hφ.of_le (by norm_cast)))
  have hFa : (∫ t in a..a, g t) = 0 := intervalIntegral.integral_same
  have hφb : φ b = 0 := by
    by_contra h; exact lt_irrefl b (hφ_supp (subset_tsupport φ h)).2
  have hφa : φ a = 0 := by
    by_contra h; exact lt_irrefl a (hφ_supp (subset_tsupport φ h)).1
  rw [ibp, hFa, hφb, hφa, mul_zero, zero_mul, sub_zero, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg_ii.ae_hasDerivAt_integral] with x hx hx_mem
  rw [(hx (uIoc_subset_uIcc hx_mem) a left_mem_uIcc).deriv]

/-- The Evans antiderivative lemma: if η ∈ C_c^∞(a,b) has zero integral,
then η = φ' for some φ ∈ C_c^∞(a,b). Proof: φ(x) = ∫_a^x η is smooth
(η is smooth), vanishes for x ≤ a (η = 0 there), and vanishes for x ≥ b
(∫η = 0 means the antiderivative returns to 0). -/
private theorem exists_antideriv_of_zero_integral {a b : ℝ} (_hab : a < b)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Ioo a b) (hη_int : ∫ x, η x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioo a b ∧ ∀ x, deriv φ x = η x := by
  let φ : ℝ → ℝ := fun x => ∫ t in a..x, η t
  have hη_cont : Continuous η := hη.continuous
  have hderiv : ∀ x, HasDerivAt φ (η x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable _ _)
      hη_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hη_cont.continuousAt
  have hderiv_eq : deriv φ = η := funext fun x => (hderiv x).deriv
  have hφ_diff : Differentiable ℝ φ := fun x => (hderiv x).differentiableAt
  have hη_zero : ∀ x, x ∉ Ioo a b → η x = 0 := fun x hx => by
    by_contra h; exact hx (hη_supp (subset_tsupport η (Function.mem_support.mpr h)))
  have hint_ab : ∫ t in a..b, η t = 0 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      ((subset_tsupport η).trans (hη_supp.trans Ioo_subset_Ioc_self)), hη_int]
  have hφ_zero_ge_b : ∀ x, x ≥ b → φ x = 0 := by
    intro x hx; change ∫ t in a..x, η t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη_cont.intervalIntegrable a b) (hη_cont.intervalIntegrable b x), hint_ab]
    rw [intervalIntegral.integral_congr (show EqOn η 0 (Set.uIcc b x) from fun t ht => by
      simp only [Pi.zero_apply]; exact hη_zero t (fun h => not_le.mpr h.2 (uIcc_of_le hx ▸ ht).1))]
    simp
  obtain ⟨ε, hε_pos, hε_thick⟩ :=
    hη_cs.isCompact.exists_cthickening_subset_open isOpen_Ioo hη_supp
  have hη_supp_Icc : tsupport η ⊆ Icc (a + ε) (b - ε) := by
    intro x hx; have hx_Ioo := hη_supp hx; constructor
    · by_contra h; push Not at h
      exact lt_irrefl a (hε_thick (Metric.mem_cthickening_of_dist_le a x ε _ hx
        (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_Ioo.1.le)]; linarith))).1
    · by_contra h; push Not at h
      exact lt_irrefl b (hε_thick (Metric.mem_cthickening_of_dist_le b x ε _ hx
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_Ioo.2.le)]; linarith))).2
  have hη_zero_lt : ∀ x, x < a + ε → η x = 0 := fun x hx => by
    by_contra h; exact not_lt.mpr (hη_supp_Icc (subset_tsupport η (Function.mem_support.mpr h))).1
      hx
  have hη_zero_gt : ∀ x, x > b - ε → η x = 0 := fun x hx => by
    by_contra h; exact not_lt.mpr (hη_supp_Icc (subset_tsupport η (Function.mem_support.mpr h))).2
      hx
  have hφ_zero_lt : ∀ x, x < a + ε → φ x = 0 := by
    intro x hx; change ∫ t in a..x, η t = 0
    rw [intervalIntegral.integral_congr (show EqOn η 0 (Set.uIcc a x) from fun t ht => by
      simp only [Pi.zero_apply]; apply hη_zero_lt
      rcases le_total a x with hax | hxa
      · rw [uIcc_of_le hax] at ht; linarith [ht.2]
      · rw [uIcc_of_ge hxa] at ht; linarith [ht.2])]
    exact intervalIntegral.integral_zero
  have hφ_zero_gt : ∀ x, x > b - ε → φ x = 0 := by
    intro x hx; change ∫ t in a..x, η t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη_cont.intervalIntegrable a b) (hη_cont.intervalIntegrable b x), hint_ab]
    rw [intervalIntegral.integral_congr (show EqOn η 0 (Set.uIcc b x) from fun t ht => by
      simp only [Pi.zero_apply]; apply hη_zero_gt
      rcases le_total b x with hbx | hxb
      · rw [uIcc_of_le hbx] at ht; linarith [ht.1]
      · rw [uIcc_of_ge hxb] at ht; linarith [ht.1, hx])]
    simp
  have hφ_supp_Icc : Function.support φ ⊆ Icc (a + ε) (b - ε) := by
    intro x hx; constructor
    · by_contra h; push Not at h; exact Function.mem_support.mp hx (hφ_zero_lt x h)
    · by_contra h; push Not at h; exact Function.mem_support.mp hx (hφ_zero_gt x h)
  exact ⟨φ,
    contDiff_infty_iff_deriv.mpr ⟨hφ_diff, hderiv_eq ▸ hη⟩,
    IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
      (closure_minimal hφ_supp_Icc isClosed_Icc),
    (closure_minimal hφ_supp_Icc isClosed_Icc).trans (fun x ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩),
    fun x => by rw [hderiv_eq]⟩

/-- If ∫_{(a,b)} f·η = 0 for all smooth η with support in (a,b), then f = 0 a.e.
on (a,b), hence ∫_{(a,b)} f·ψ = 0 for any ψ. Uses Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. -/
private theorem smooth_cutoff_approximation {a b : ℝ} (_hab : a < b)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume)
    {ψ : ℝ → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (_hψ_cs : HasCompactSupport ψ)
    (hmain : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∫ x in Ioo a b, f x * η x = 0) :
    ∫ x in Ioo a b, f x * ψ x = 0 := by
  have hf_ae : ∀ᵐ x ∂volume, x ∈ Ioo a b → f x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
    · exact hf.locallyIntegrableOn
    · intro η hη hη_cs hη_supp
      have hη_zero : ∀ x, x ∉ Ioo a b → η x = 0 :=
        fun x hx => by by_contra h; exact hx (hη_supp (subset_tsupport _ h))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)
        (fun x hx => by simp [hη_zero x hx])]
      simp only [smul_eq_mul]
      rw [show (∫ x in Ioo a b, η x * f x) = (∫ x in Ioo a b, f x * η x) from by
        congr 1; ext x; ring]
      exact hmain η hη hη_cs hη_supp
  exact integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
    (hf_ae.mono fun x hx hx_mem => by simp [hx hx_mem]))

private lemma integrable_of_smooth_cs {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf_cs

private lemma integrableOn_mul_of_smooth_cs {a b : ℝ} {g f : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    IntegrableOn (fun x => g x * f x) (Ioo a b) volume := by
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
    have hb := hf_cont.norm.bddAbove_range_of_hasCompactSupport hf_cs.norm
    obtain ⟨C, hC⟩ := hb
    exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩
  exact (hg.norm.mul_const M).mono'
    (hg.aestronglyMeasurable.mul hf_cont.measurable.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM x)
        (abs_nonneg _))

private lemma support_sub_tsupport {f g : ℝ → ℝ} :
    support (f - g) ⊆ tsupport f ∪ tsupport g := by
  intro x hx; simp only [mem_support, Pi.sub_apply, sub_ne_zero] at hx
  by_contra h; simp only [mem_union, not_or] at h
  exact hx (by rw [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2])

/-- **Du Bois-Reymond lemma**: if `g ∈ L^1(a,b)` and `∫ g · φ' = 0` for all
smooth compactly supported `φ` in `(a,b)`, then `g` is constant a.e.

Proof (Evans, Appendix C): fix `ψ₀ ∈ C_c^∞(a,b)` with `∫ψ₀ = 1`, set `c = ∫g·ψ₀`.
For any test `η`, decompose `η = [η - (∫η)·ψ₀] + (∫η)·ψ₀`. The first part has zero
integral, hence is `φ'` for some test `φ` (antiderivative lemma). The hypothesis gives
`∫g·φ' = 0`, so `∫g·η = c·∫η`. Then `∫(g-c)·η = 0` for all test `η`, and the
fundamental lemma (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`) gives `g = c` a.e. -/
theorem du_bois_reymond
    {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x in Ioo a b, g x * deriv φ x = 0) :
    ∃ C : ℝ, g =ᵐ[volume.restrict (Ioo a b)] fun _ => C := by
  have ⟨ψ₀, hψ₀_smooth, hψ₀_cs, hψ₀_supp, hψ₀_int⟩ :
      ∃ ψ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ₀ ∧ HasCompactSupport ψ₀ ∧
        tsupport ψ₀ ⊆ Ioo a b ∧ ∫ x, ψ₀ x = 1 := by
    set f : ContDiffBump ((a + b) / 2) :=
      ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
    refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_,
      f.integral_normed⟩
    rw [f.tsupport_normed_eq]; intro x hx
    simp only [mem_closedBall, Real.dist_eq] at hx; rw [mem_Ioo]
    have := abs_le.mp (show |x - (a + b) / 2| ≤ (b - a) / 4 from hx)
    constructor <;> linarith
  set c := ∫ x in Ioo a b, g x * ψ₀ x
  have hmain : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∫ x in Ioo a b, (g x - c) * η x = 0 := by
    intro η hη hη_cs hη_supp
    set α := ∫ x, η x
    set η₀ : ℝ → ℝ := fun x => η x - α * ψ₀ x with hη₀_def
    have hαψ₀_cs : HasCompactSupport (fun x => α * ψ₀ x) := by
      rw [hasCompactSupport_def]
      apply hψ₀_cs.isCompact.of_isClosed_subset isClosed_closure
      exact closure_mono (fun x hx => by
        simp only [mem_support] at hx ⊢; intro h; exact hx (by simp [h]))
    have hαψ₀_tsup : tsupport (fun x => α * ψ₀ x) ⊆ tsupport ψ₀ :=
      closure_mono (fun x hx => by simp only [mem_support] at hx ⊢; intro h; exact hx (by simp [h]))
    have hunion_closed : IsClosed (tsupport η ∪ tsupport (fun x => α * ψ₀ x)) :=
      isClosed_closure.union isClosed_closure
    have hη₀_smooth : ContDiff ℝ (⊤ : ℕ∞) η₀ := hη.sub (contDiff_const.mul hψ₀_smooth)
    have hη₀_cs : HasCompactSupport η₀ := by
      rw [hasCompactSupport_def]; exact (hη_cs.isCompact.union hαψ₀_cs.isCompact).of_isClosed_subset
        isClosed_closure (closure_minimal (show support η₀ ⊆ _ from hη₀_def ▸ support_sub_tsupport)
          hunion_closed)
    have hη₀_supp : tsupport η₀ ⊆ Ioo a b :=
      (closure_minimal (hη₀_def ▸ support_sub_tsupport) hunion_closed).trans
        (union_subset hη_supp (hαψ₀_tsup.trans hψ₀_supp))
    have hη₀_int : ∫ x, η₀ x = 0 := by
      have : ∫ x, η₀ x = (∫ x, η x) - ∫ x, α * ψ₀ x :=
        integral_sub (integrable_of_smooth_cs hη hη_cs)
          ((integrable_of_smooth_cs hψ₀_smooth hψ₀_cs).const_mul α)
      rw [this, MeasureTheory.integral_const_mul, hψ₀_int, mul_one, sub_self]
    obtain ⟨φ, hφ_smooth, hφ_cs, hφ_supp, hφ_deriv⟩ :=
      exists_antideriv_of_zero_integral hab hη₀_smooth hη₀_cs hη₀_supp hη₀_int
    have key : ∫ x in Ioo a b, g x * η₀ x = 0 := by
      rw [show (fun x => g x * η₀ x) = (fun x => g x * deriv φ x) from by ext x; rw [hφ_deriv]]
      exact htest φ hφ_smooth hφ_cs hφ_supp
    have hgη := integrableOn_mul_of_smooth_cs hg hη.continuous hη_cs
    have hgψ₀ := integrableOn_mul_of_smooth_cs hg hψ₀_smooth.continuous hψ₀_cs
    have gη_eq : ∫ x in Ioo a b, g x * η x = α * ∫ x in Ioo a b, g x * ψ₀ x := by
      have h_pw : ∀ x, g x * η₀ x = g x * η x - α * (g x * ψ₀ x) := by
        intro x; simp [hη₀_def, mul_sub, mul_comm α, mul_assoc]
      have h_sub : ∫ x in Ioo a b, g x * η₀ x =
          (∫ x in Ioo a b, g x * η x) - ∫ x in Ioo a b, α * (g x * ψ₀ x) := by
        simp_rw [h_pw]; exact integral_sub hgη (hgψ₀.const_mul α)
      have h_smul : ∫ x in Ioo a b, α * (g x * ψ₀ x) =
          α * ∫ x in Ioo a b, g x * ψ₀ x := by
        simp_rw [show ∀ x, α * (g x * ψ₀ x) = α • (g x * ψ₀ x) from
          fun x => (smul_eq_mul _ _).symm]; exact integral_smul α _
      linarith [key, h_sub, h_smul]
    have hcη : IntegrableOn (fun x => c * η x) (Ioo a b) :=
      ((integrable_of_smooth_cs hη hη_cs).integrableOn).const_mul c
    have hη_Ioo : ∫ x in Ioo a b, η x = α :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hmem => hx (hη_supp hmem)))
    have hcη_eq : ∫ x in Ioo a b, c * η x = c * α := by
      simp_rw [show ∀ x, c * η x = c • η x from fun x => (smul_eq_mul _ _).symm]
      rw [MeasureTheory.integral_smul, hη_Ioo, smul_eq_mul]
    simp_rw [fun x => show (g x - c) * η x = g x * η x - c * η x from by ring]
    rw [integral_sub hgη hcη, gη_eq, hcη_eq]; ring
  refine ⟨c, ?_⟩
  set h := (Ioo a b).indicator (fun x => g x - c)
  have hh_li : LocallyIntegrable h volume := by
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr
      (hg.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)))).locallyIntegrable
  have hh_zero : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, ψ x • h x = 0 := by
    intro ψ hψ hψ_cs
    simp only [smul_eq_mul]
    rw [show (fun x => ψ x * h x) = (Ioo a b).indicator (fun x => ψ x * (g x - c)) from by
      ext x; by_cases hx : x ∈ Ioo a b <;> simp [indicator, hx, h]]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
        show (fun x => ψ x * (g x - c)) = (fun x => (g x - c) * ψ x) from by ext; ring]
    exact smooth_cutoff_approximation hab
      (hg.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))) hψ hψ_cs hmain
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_li hh_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx hx_mem
  simp only [h, indicator_of_mem hx_mem] at hx
  linarith

/-- For `u ∈ W^{1,1}(a,b)` with weak derivative `g`, `u` agrees a.e. with
`x ↦ C + ∫_a^x g(t) dt` for some constant `C`.

Proof: define `F(x) = ∫_a^x g`. By AC-IBP, `F` also has weak derivative `g` on `(a,b)`.
Then `u - F` has zero weak derivative. By `du_bois_reymond`, `u - F = D` a.e. -/
theorem w11_ae_eq_ac_representative
    {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, u x * deriv φ x = -∫ x in Ioo a b, g x * φ x) :
    ∃ C : ℝ, u =ᵐ[volume.restrict (Ioo a b)]
      fun x => C + ∫ t in a..x, g t := by
  set F := fun x => ∫ t in a..x, g t
  have h_uF_test : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, (u x - F x) * deriv φ x = 0 := by
    intro φ hφ hφ_cs hφ_supp
    -- Convert set integral on Ioo to interval integral (they agree for volume)
    have conv := setIntegral_Ioo_eq_interval hab.le
    rw [conv]; simp_rw [sub_mul]
    -- Split ∫(u*φ' - F*φ') = ∫u*φ' - ∫F*φ'
    have hu_ii : IntervalIntegrable (fun x => u x * deriv φ x) volume a b :=
      integrableOn_Ioo_intervalIntegrable hab.le
        ((hu.bdd_mul (hφ.continuous_deriv (by norm_cast)).aestronglyMeasurable.restrict
          (ae_of_all _ fun x => (hφ_cs.deriv.exists_bound_of_continuous
            (hφ.continuous_deriv (by norm_cast))).choose_spec x)).congr
          (ae_of_all _ fun x => by ring))
    have hF_ii : IntervalIntegrable (fun x => (∫ t in a..x, g t) * deriv φ x) volume a b := by
      apply integrableOn_Ioo_intervalIntegrable hab.le
      have hcont : ContinuousOn (fun x => ∫ t in a..x, g t) (Icc a b) :=
        (intervalIntegral.continuousOn_primitive (μ := volume)
          (integrableOn_Icc_of_Ioo hg)).congr
          (fun x hx => by simp only [intervalIntegral.integral_of_le hx.1])
      exact (hcont.mul (hφ.continuous_deriv (by norm_cast)).continuousOn).integrableOn_compact
        isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    rw [intervalIntegral.integral_sub hu_ii hF_ii,
        ← conv, hweak φ hφ hφ_cs hφ_supp, conv, ac_ibp_step hab hg hφ hφ_supp]; ring
  obtain ⟨D, hD⟩ := du_bois_reymond hab
    (hu.sub (integrable_primitive hab hg))
    h_uF_test
  exact ⟨D, hD.mono (fun x hx => by simp at hx; linarith)⟩

/-- **1D Stampacchia for W^{1,1}**: the weak derivative `g` vanishes a.e. on `{u = 0}`.

Proof: replace `u` by its AC representative `F` (from `w11_ae_eq_ac_representative`).
Then `F' = g` a.e. by the FTC. Apply `deriv_eq_zero_ae_on_zeroSet` to `F`. -/
theorem stampacchia_1d {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, u x * deriv φ x = -∫ x in Ioo a b, g x * φ x) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)), u x = 0 → g x = 0 := by
  obtain ⟨C, hC⟩ := w11_ae_eq_ac_representative hab hu hg hweak
  set F := fun x => C + ∫ t in a..x, g t
  -- We need global a.e. differentiability. Use g̃ = indicator (Ioo a b) g (globally integrable).
  -- F̃(x) = C + ∫_a^x g̃ agrees with F on (a,b) and is globally a.e. differentiable.
  set g' := (Ioo a b).indicator g
  have hg'_li : LocallyIntegrable g' volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg).locallyIntegrable
  -- F̃ has derivative g̃ a.e. globally (by FTC for locally integrable functions)
  set F' := fun x => C + ∫ t in a..x, g' t
  have hF'_ae : ∀ᵐ x, HasDerivAt F' (g' x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg'_li] with x hx
    have := (hasDerivAt_const x C).add (hx a)
    simp only [zero_add] at this; exact this
  -- Apply deriv_eq_zero_ae_on_zeroSet to F'
  have hF'_deriv_ae : ∀ᵐ x, HasDerivAt F' (deriv F' x) x :=
    hF'_ae.mono fun x hx => by rwa [hx.deriv]
  have hF'_zero := deriv_eq_zero_ae_on_zeroSet hF'_deriv_ae
  -- On (a,b): g' = g, F' = F, so combine with hC and hF'_zero.
  have hint_eq : ∀ x ∈ Ioo a b,
      (∫ t in a..x, g' t) = ∫ t in a..x, g t := by
    intro x hx; apply intervalIntegral.integral_congr_ae; apply ae_of_all
    intro t ht; rw [uIoc_of_le hx.1.le] at ht
    exact indicator_of_mem (show t ∈ Ioo a b from ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩) g
  filter_upwards [ae_restrict_of_ae (s := Ioo a b) hF'_ae,
                   ae_restrict_of_ae (s := Ioo a b) hF'_zero,
                   hC, ae_restrict_mem measurableSet_Ioo] with x hF'_d hF'_z hu_eq hx_mem
  intro hu_zero
  have hg'_eq : g' x = g x := indicator_of_mem hx_mem g
  have hF'_eq : F' x = C + ∫ t in a..x, g t := by
    change C + ∫ t in a..x, g' t = _; congr 1; exact hint_eq x hx_mem
  rw [← hg'_eq, ← hF'_d.deriv]
  exact hF'_z (by rw [hF'_eq]; show C + ∫ t in a..x, g t = 0; linarith [hu_eq])

/-! ## Section 4: d-dimensional Stampacchia via truncation

Instead of Fubini, we use the truncation approach: compose u with smooth
approximations Φ_ε of the sign function, apply the Sobolev chain rule to get
∫ Φ_ε(u)·∂ᵢψ = -∫ Φ_ε'(u)·Gᵢ·ψ, then take ε → 0.
-/

/-- For each ε > 0, there exists a smooth truncation Φ_ε with Φ_ε(0) = 0,
|Φ_ε| ≤ ε, |Φ_ε'| ≤ 1, and Φ_ε'(s) = 1 for |s| ≤ ε/2.

Construction: take β = ContDiffBump 0 with rIn = ε/2, rOut = ε.
Define Φ(s) = ∫₀ˢ β(t) dt. Then Φ' = β, giving all properties. -/
private theorem exists_smooth_trunc (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ ε) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ ε / 2 → deriv Φ s = 1) ∧
      (∀ s, ε ≤ |s| → deriv Φ s = 0) := by
  set β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, β t
  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) (β : ℝ → ℝ) := β.contDiff
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_infty_iff_deriv]; exact ⟨fun x =>
      (β.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt,
      (show deriv Φ = β from funext fun s => Continuous.deriv_integral _ β.continuous 0 s) ▸
        hβ_smooth⟩
  have hderiv_eq : ∀ s, deriv Φ s = β s := fun s =>
    Continuous.deriv_integral _ β.continuous 0 s
  have hΦ_zero : Φ 0 = 0 := integral_same
  have hΦ_lip : LipschitzWith 1 Φ := by
    apply lipschitzWith_of_nnnorm_deriv_le (hΦ_smooth.differentiable (by norm_cast))
    intro x; simp only [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      hderiv_eq]
    exact abs_le.mpr ⟨by linarith [β.nonneg' x], β.le_one⟩
  have hΦ_abs_le : ∀ s, |Φ s| ≤ |s| := fun s => by
    have := hΦ_lip.dist_le_mul s 0
    simp only [dist_eq_norm, hΦ_zero, sub_zero, Real.norm_eq_abs, NNReal.coe_one, one_mul] at this
    linarith
  have hderiv_vanish : ∀ s, ε ≤ |s| → deriv Φ s = 0 := fun s hs => by
    rw [hderiv_eq]; exact β.zero_of_le_dist
      (by simp only [dist_zero_right, Real.norm_eq_abs]; exact hs)
  have hΦ_const_pos : ∀ s, ε ≤ s → Φ s = Φ ε := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hlt; · rfl
    exact constant_of_derivWithin_zero (hΦ_smooth.differentiable (by norm_cast)).differentiableOn
      (fun x ⟨hxl, _⟩ => by rw
                              [DifferentiableAt.derivWithin _
        (uniqueDiffOn_Icc hlt x ⟨hxl, by linarith⟩)]
                            · exact hderiv_vanish x (by rw [abs_of_nonneg (by linarith)]; exact hxl)
                            · exact (hΦ_smooth.differentiable (by norm_cast)) x)
      s (right_mem_Icc.mpr hs)
  have hΦ_const_neg : ∀ s, s ≤ -ε → Φ s = Φ (-ε) := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hlt; · rfl
    have hdiff := (hΦ_smooth.differentiable (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
    exact (constant_of_derivWithin_zero hdiff.differentiableOn
      (fun x hx => by
        rw [DifferentiableAt.derivWithin (hdiff x) (uniqueDiffOn_Icc hlt x ⟨hx.1, le_of_lt hx.2⟩)]
        exact hderiv_vanish x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]))
      (-ε) (right_mem_Icc.mpr hs)).symm
  refine ⟨Φ, hΦ_smooth, hΦ_zero, fun s => ?_, fun s => ?_, fun s hs => ?_, hderiv_vanish⟩
  · by_cases h : |s| ≤ ε
    · exact le_trans (hΦ_abs_le s) h
    · push Not at h; cases le_or_gt 0 s with
      | inl hs => rw [hΦ_const_pos s (by linarith [abs_of_nonneg hs])]; exact le_trans (hΦ_abs_le ε)
                    (by rw [abs_of_pos hε])
      | inr hs => rw [hΦ_const_neg s (by linarith [abs_of_neg hs])]; exact le_trans (hΦ_abs_le (-ε))
                    (by rw [abs_neg, abs_of_pos hε])
  · rw [hderiv_eq, abs_le]; exact ⟨by linarith [β.nonneg' s], β.le_one⟩
  · rw [hderiv_eq]; exact β.one_of_mem_closedBall
      (by simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hs)

/-- Enhanced smooth truncation: also includes vanishing for |s| ≥ ε. -/
private theorem exists_smooth_trunc' (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ ε) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ ε / 2 → deriv Φ s = 1) ∧
      (∀ s, ε ≤ |s| → deriv Φ s = 0) := by
  obtain ⟨Φ, hΦ_smooth, hΦ_zero, hΦ_bdd, hΦ'_bdd, hΦ'_one, hΦ'_vanish⟩ :=
    exists_smooth_trunc ε hε
  exact ⟨Φ, hΦ_smooth, hΦ_zero, hΦ_bdd, hΦ'_bdd, hΦ'_one, hΦ'_vanish⟩

/-- **Stampacchia's Theorem**: the weak gradient of a W^{1,2}(Ω) function
vanishes a.e. on the zero set.

Proof: for ε > 0, let Φ_ε be the smooth truncation from `exists_smooth_trunc`.
By the chain rule, Φ_ε∘u has weak derivative Φ_ε'(u)·G_i. The IBP identity
∫ Φ_ε(u)·∂ᵢψ = -∫ Φ_ε'(u)·G_i·ψ gives, as ε → 0:
- LHS → 0 (since |Φ_ε(u)| ≤ ε → 0)
- RHS → -∫ 1_{u=0}·G_i·ψ (since Φ_ε'(u) → 1_{u=0} by the support condition)
Hence ∫ 1_{u=0}·G_i·ψ = 0 for all test ψ. By the fundamental lemma
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), 1_{u=0}·G_i = 0 a.e. -/
-- Helper: the sequence of truncations and their properties
private theorem weakGrad_integral_test_eq_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : MemW1p 2 u Ω) (hu_meas : Measurable u)
    {G : E → E} (hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) :
    ∫ x, ψ x • (fun x => if u x = 0 then G x i else 0) x = 0 := by
  have hGi_li_restrict : LocallyIntegrable (fun x => G x i) (volume.restrict Ω) := by
    exact hGi_mem.locallyIntegrable (by norm_num)
  have hGi_li : LocallyIntegrableOn (fun x => G x i) Ω := by
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hGi_li_restrict
  have hΦ : ∀ n : ℕ, ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ 1 / ((n : ℝ) + 1)) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ 1 / ((n : ℝ) + 1) / 2 → deriv Φ s = 1) ∧
      (∀ s, 1 / ((n : ℝ) + 1) ≤ |s| → deriv Φ s = 0) :=
    fun n => exists_smooth_trunc' (1 / ((n : ℝ) + 1)) (by positivity)
  choose Φ hΦ_smooth hΦ_zero hΦ_bdd hΦ'_bdd hΦ'_one hΦ'_vanish using hΦ
  have hchain : ∀ n, HasWeakPartialDeriv' i (fun x => deriv (Φ n) (u x) * G x i)
      (fun x => Φ n (u x)) Ω :=
    fun n => DeGiorgi.sobolev_chain_rule hΩ (hG i) hu hGi_mem
      (Φ n) (hΦ_smooth n) (hΦ_zero n) ⟨1, hΦ'_bdd n⟩
  --   ∫_Ω Φ_n(u(x)) · ∂_iψ(x) = -∫_Ω (Φ_n'(u(x)) · G_i(x)) · ψ(x)
  have hIBP : ∀ n, ∫ x in Ω, Φ n (u x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) =
      -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x) :=
    fun n => hchain n ψ hψ hψ_cs hψ_supp
  have hderiv_ptwise : ∀ x, Filter.Tendsto
      (fun n => deriv (Φ n) (u x))
      Filter.atTop (nhds (if u x = 0 then 1 else 0)) := by
    intro x
    by_cases hux : u x = 0
    · -- When u(x) = 0: Φ_n'(0) = 1 for all n
      simp only [hux, ite_true]
      apply tendsto_atTop_of_eventually_const (i₀ := 0)
      intro n _
      exact hΦ'_one n 0 (by rw [abs_zero]; positivity)
    · -- When u(x) ≠ 0: for large n, Φ_n'(u(x)) = 0
      simp only [hux, ite_false]
      have hux_pos : 0 < |u x| := abs_pos.mpr hux
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |u x|)
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      apply hΦ'_vanish n (u x)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn_pos]
      have hN' : 1 / |u x| < ↑n + 1 := by
        calc 1 / |u x| < ↑N := hN
          _ ≤ ↑n := by exact_mod_cast hn
          _ ≤ ↑n + 1 := le_add_of_nonneg_right (by positivity)
      linarith [(div_lt_iff₀ hux_pos).mp hN']
  -- Pointwise convergence of the full integrand
  have hptwise : ∀ x, Filter.Tendsto
      (fun n => (deriv (Φ n) (u x) * G x i) * ψ x)
      Filter.atTop (nhds ((if u x = 0 then G x i else 0) * ψ x)) := by
    intro x
    have key : Filter.Tendsto (fun n => deriv (Φ n) (u x) * G x i)
        Filter.atTop (nhds ((if u x = 0 then 1 else 0) * G x i)) :=
      (hderiv_ptwise x).mul (tendsto_const_nhds (x := G x i))
    have key2 : Filter.Tendsto (fun n => deriv (Φ n) (u x) * G x i * ψ x)
        Filter.atTop (nhds ((if u x = 0 then 1 else 0) * G x i * ψ x)) :=
      key.mul (tendsto_const_nhds (x := ψ x))
    have htarget : (if u x = 0 then G x i else 0) * ψ x =
        (if u x = 0 then 1 else 0) * G x i * ψ x := by split_ifs <;> ring
    rw [htarget]
    exact key2
  have hLHS_tendsto : Filter.Tendsto
      (fun n => ∫ x in Ω, Φ n (u x) *
        (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
      Filter.atTop (nhds 0) := by
    -- diψ has compact support ⊆ tsupport ψ
    set diψ : E → ℝ := fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
    have hdiψ_cs : HasCompactSupport diψ :=
      hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hdiψ_tsup : tsupport diψ ⊆ tsupport ψ :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
    -- ∫_Ω = ∫_{tsupport ψ} since integrand vanishes outside tsupport diψ ⊆ tsupport ψ ⊆ Ω
    have hK_meas := hψ_cs.isCompact.measure_lt_top (μ := volume)
    -- Get uniform bound M for ‖diψ‖
    have hdiψ_cont : Continuous diψ :=
      (hψ.continuous_fderiv (by norm_cast)).clm_apply continuous_const
    obtain ⟨M, hM_nn, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖diψ x‖ ≤ M := by
      obtain ⟨C, hC⟩ := hdiψ_cont.norm.bddAbove_range_of_hasCompactSupport hdiψ_cs.norm
      exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩
    -- Rewrite ∫_Ω = ∫_{tsupport ψ}
    have heq : ∀ n, ∫ x in Ω, Φ n (u x) * diψ x =
        ∫ x in tsupport ψ, Φ n (u x) * diψ x := by
      intro n
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hψ_supp
        (fun x ⟨_, hx_not⟩ => by simp [image_eq_zero_of_notMem_tsupport
          (show x ∉ tsupport diψ from fun h => hx_not (hdiψ_tsup h))])
    -- Bound: ‖∫ Φ_n(u) * diψ‖ ≤ (1/(n+1)) * M * μ(K)
    set C₀ := M * (volume (tsupport ψ)).toReal
    have hbound : ∀ n : ℕ, ‖∫ x in Ω, Φ n (u x) * diψ x‖ ≤
        1 / ((n : ℝ) + 1) * C₀ := by
      intro n; rw [heq]
      calc ‖∫ x in tsupport ψ, Φ n (u x) * diψ x‖
          ≤ 1 / ((n : ℝ) + 1) * M * (volume (tsupport ψ)).toReal := by
            apply norm_setIntegral_le_of_norm_le_const hK_meas
            intro x _; rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul (hΦ_bdd n (u x)) (hM x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    -- 1/(n+1) → 0
    have h1n : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.inv_tendsto_atTop).congr (fun n => by simp [one_div])
    have h_tend := (h1n.mul_const C₀)
    rw [zero_mul] at h_tend
    exact squeeze_zero_norm hbound (h_tend.congr fun n => by simp [one_div])
  have hRHS_tendsto : Filter.Tendsto
      (fun n => ∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x)
      Filter.atTop (nhds (∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x)) := by
    -- Dominated convergence with bound |G_i · ψ| (since |Φ_n'(u)| ≤ 1)
    -- G_i * ψ is integrable on Ω (G_i locally integrable, ψ bounded with compact support ⊆ Ω)
    have hGψ_int : IntegrableOn (fun x => G x i * ψ x) Ω := by
      -- G_i integrable on tsupport ψ (compact ⊆ Ω, G_i locally integrable on Ω)
      have hGi_int_K : IntegrableOn (fun x => G x i) (tsupport ψ) :=
        hGi_li.integrableOn_compact_subset hψ_supp hψ_cs.isCompact
      -- ψ is bounded
      obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψ_cs.norm
      -- G_i * ψ integrable on tsupport ψ (G_i integrable, ψ bounded)
      have : IntegrableOn (fun x => G x i * ψ x) (tsupport ψ) := by
        apply Integrable.mono' (hGi_int_K.norm.mul_const Mψ)
        · exact hGi_int_K.aestronglyMeasurable.mul
            hψ.continuous.measurable.aestronglyMeasurable.restrict
        · exact ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMψ ⟨x, rfl⟩) (norm_nonneg _)
      -- Extend to Ω: outside tsupport ψ, ψ = 0 so G_i * ψ = 0
      exact this.of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
        (ae_of_all _ fun x ⟨_, hx⟩ => by simp [image_eq_zero_of_notMem_tsupport hx])
    -- Apply dominated convergence
    change Filter.Tendsto (fun n => ∫ x, (deriv (Φ n) (u x) * G x i) * ψ x ∂volume.restrict Ω)
        Filter.atTop (nhds (∫ x, (if u x = 0 then G x i else 0) * ψ x ∂volume.restrict Ω))
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => ‖G x i * ψ x‖)
    -- (1) AEStronglyMeasurable for each n: Φ_n' continuous, u arbitrary, G_i AE-meas, ψ meas
    · intro n
      have h1 : AEStronglyMeasurable (fun x => deriv (Φ n) (u x) * G x i)
          (volume.restrict Ω) := by
        exact (((hΦ_smooth n).continuous_deriv (by norm_cast)).measurable.comp
          hu_meas).aestronglyMeasurable.restrict.mul
          hGi_li.aestronglyMeasurable
      exact h1.mul hψ.continuous.measurable.aestronglyMeasurable.restrict
    -- (2) Dominator integrable
    · exact hGψ_int.norm
    -- (3) Norm bound
    · intro n
      exact ae_of_all _ fun x => by
        calc
          ‖(deriv (Φ n) (u x) * G x i) * ψ x‖
              = |deriv (Φ n) (u x)| * ‖G x i‖ * ‖ψ x‖ := by
                  simp [norm_mul, Real.norm_eq_abs, mul_assoc]
          _ ≤ 1 * ‖G x i‖ * ‖ψ x‖ := by
                gcongr
                exact hΦ'_bdd n (u x)
          _ = ‖G x i * ψ x‖ := by
                simp [norm_mul]
    -- (4) Pointwise convergence
    · exact ae_of_all _ fun x => hptwise x
  have hlim : ∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x = 0 := by
    have hRHS_neg : Filter.Tendsto
        (fun n => -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x))
        Filter.atTop (nhds (-(∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x))) :=
      hRHS_tendsto.neg
    have hseq : (fun n => -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x)) =
        (fun n => ∫ x in Ω, Φ n (u x) *
          (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        funext fun n => (hIBP n).symm
    rw [hseq] at hRHS_neg
    have := tendsto_nhds_unique hRHS_neg hLHS_tendsto
    linarith
  -- Since tsupport ψ ⊆ Ω, the integrand vanishes outside Ω
  have hsupp_eq : (fun x => ψ x • (fun x => if u x = 0 then G x i else 0) x) =
      (fun x => (if u x = 0 then G x i else 0) * ψ x) := by
    ext x; simp [smul_eq_mul, mul_comm]
  rw [hsupp_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
  · exact hlim
  · intro x hx
    have : ψ x = 0 := by
      by_contra hne
      exact hx (hψ_supp (subset_tsupport ψ hne))
    simp [this]

private theorem weakGrad_locallyIntegrableOn
    {Ω : Set E} (_hΩ : IsOpen Ω) {u : E → ℝ} (_hu : MemW1p 2 u Ω)
    {G : E → E} (_hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (hu_meas : Measurable u) :
    LocallyIntegrableOn (fun x => if u x = 0 then G x i else 0) Ω := by
  let _ := (inferInstance : NeZero d)
  have hGi_li_restrict : LocallyIntegrable (fun x => G x i) (volume.restrict Ω) := by
    exact hGi_mem.locallyIntegrable (by norm_num)
  have hGi_li : LocallyIntegrableOn (fun x => G x i) Ω := by
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hGi_li_restrict
  -- For each x ∈ Ω, get a neighborhood where G_i is integrable, then the indicator is too
  intro x hxΩ
  obtain ⟨t, ht_mem, ht_int⟩ := hGi_li x hxΩ
  refine ⟨t, ht_mem, ?_⟩
  -- The indicator function is integrable on t (dominated by G_i on t)
  have heq : (fun x => if u x = 0 then G x i else 0) =
      (u ⁻¹' {0}).indicator (fun x => G x i) := by
    ext x; simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact ht_int.indicator (hu_meas (measurableSet_singleton 0))

theorem weakGrad_ae_eq_zero_on_zeroSet
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : MemW1p 2 u Ω)
    {G : E → E} (hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (hu_meas : Measurable u) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → G x i = 0 := by
  -- Define h(x) = indicator({u=0}) * G_i(x). We show h = 0 a.e. on Ω.
  set h : E → ℝ := fun x => if u x = 0 then G x i else 0 with hh_def
  -- It suffices to show h = 0 a.e. on Ω
  suffices hgoal : ∀ᵐ x ∂volume, x ∈ Ω → h x = 0 by
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hgoal] with x hx hxΩ hux
    have := hx hxΩ
    simp only [hh_def, hux, ite_true] at this
    exact this
  -- Apply the fundamental lemma
  apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  -- Sub-goal 1: h is locally integrable on Ω
  · exact weakGrad_locallyIntegrableOn hΩ hu hG i hGi_mem hu_meas
  -- Sub-goal 2: ∫ ψ • h = 0 for all smooth compactly supported ψ with supp ⊆ Ω
  · intro ψ hψ hψ_cs hψ_supp
    exact weakGrad_integral_test_eq_zero hΩ hu hu_meas hG i hGi_mem ψ hψ hψ_cs hψ_supp

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/StampacchiaTruncation.lean ======
