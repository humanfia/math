import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic
import Submission.Seed.Quadrisecant.ChordArc

/-!
# Local graph lemma (node B2a)

For a `C¹` (continuous derivative), `2π`-periodic, regular curve `f`:

* `exists_dist_le_of_periodic`: an explicit modulus of uniform continuity for continuous periodic
  maps;
* `exists_deriv_bounds`: `0 < c ≤ ‖f' t‖ ≤ M` for all `t`;
* `exists_local_monotone`: there are `μ, λ > 0` such that on every window `[t₀ - λ, t₀ + λ]` the
  projection on `f' t₀` is strictly increasing at a uniform rate:
  `μ * (t - s) ≤ ⟪f' t₀, f t - f s⟫` for `t₀ - λ ≤ s ≤ t ≤ t₀ + λ`;
* `norm_sub_le_lipschitz`: `‖f t - f s‖ ≤ M * |t - s|`.

Together with the uniform chord–arc bound of `ChordArc` (which gives the separation constant
`μ₀ = κ λ` for parameters at circular distance `≥ λ`), these are the constants `λ, μ₀` of the
δ-clean route's B2a. Specialisations to `IsSmoothKnot` are at the end.
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Seed.Quadrisecant

/-- Explicit uniform continuity of a continuous `2π`-periodic map. -/
theorem exists_dist_le_of_periodic {g : ℝ → Space} (hg : Continuous g)
    (hper : Function.Periodic g period) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v, |u - v| ≤ ρ → ‖g u - g v‖ ≤ ε := by
  have hT := period_pos
  have hK : IsCompact (Set.Icc (-period) (2 * period)) := isCompact_Icc
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuousOn_iff_le.1 (hK.uniformContinuousOn_of_continuous hg.continuousOn)
      ε hε
  refine ⟨min δ period, lt_min hδ hT, fun u v huv => ?_⟩
  set n := toIcoDiv period_pos 0 u
  set u' := toIcoMod period_pos 0 u
  have hu' : u' ∈ Set.Ico 0 period := by
    have := toIcoMod_mem_Ico period_pos 0 u; rwa [zero_add] at this
  have hu'eq : u' = u - n • period := (self_sub_toIcoDiv_zsmul ..).symm
  set v' := v - n • period
  have hgu : g u = g u' := by rw [hu'eq, hper.sub_zsmul_eq]
  have hgv : g v = g v' := by simp only [v', hper.sub_zsmul_eq]
  have hdiff : u' - v' = u - v := by simp only [hu'eq, v']; ring
  have hle1 : |u - v| ≤ δ := huv.trans (min_le_left _ _)
  have hle2 : |u - v| ≤ period := huv.trans (min_le_right _ _)
  have hv' : v' ∈ Set.Icc (-period) (2 * period) := by
    rw [← hdiff, abs_le] at hle2
    constructor <;> linarith [hu'.1, hu'.2, hle2.1, hle2.2]
  have hu'K : u' ∈ Set.Icc (-period) (2 * period) := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  rw [hgu, hgv, ← dist_eq_norm]
  apply hunif u' hu'K v' hv'
  rw [Real.dist_eq, hdiff]; exact hle1

variable {f : ℝ → Space}

/-- Two-sided bounds on the speed of a regular periodic `C¹` curve. -/
theorem exists_deriv_bounds (hcont : Continuous (deriv f)) (hper : Function.Periodic f period)
    (hreg : ∀ t, deriv f t ≠ 0) :
    ∃ c M : ℝ, 0 < c ∧ ∀ t, c ≤ ‖deriv f t‖ ∧ ‖deriv f t‖ ≤ M := by
  have hT := period_pos
  have hdp := deriv_periodic_of_periodic hper
  have hK : IsCompact (Set.Icc 0 period) := isCompact_Icc
  have hne : (Set.Icc 0 period).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn hne hcont.norm.continuousOn
  obtain ⟨t₂, ht₂, hmax⟩ := hK.exists_isMaxOn hne hcont.norm.continuousOn
  have hrep : ∀ t, deriv f (toIcoMod period_pos 0 t) = deriv f t := fun t => by
    rw [← self_sub_toIcoDiv_zsmul]; exact hdp.sub_zsmul_eq _
  have hmem : ∀ t, toIcoMod period_pos 0 t ∈ Set.Icc 0 period := fun t => by
    have := toIcoMod_mem_Ico period_pos 0 t
    rw [zero_add] at this; exact Set.Ico_subset_Icc_self this
  refine ⟨‖deriv f t₁‖, ‖deriv f t₂‖, norm_pos_iff.2 (hreg t₁), fun t => ⟨?_, ?_⟩⟩
  · rw [← hrep t]; exact hmin (hmem t)
  · rw [← hrep t]; exact hmax (hmem t)

/-- Lipschitz bound from a speed bound. -/
theorem norm_sub_le_lipschitz (hf : Differentiable ℝ f) {M : ℝ} (hM : ∀ t, ‖deriv f t‖ ≤ M)
    (s t : ℝ) : ‖f t - f s‖ ≤ M * |t - s| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hM x)
    (Set.mem_univ s) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using this

/-- **Local graph lemma.** On every window `[t₀ - λ, t₀ + λ]`, the projection on `f' t₀` grows at
rate at least `μ`. -/
theorem exists_local_monotone (hf : Differentiable ℝ f) (hcont : Continuous (deriv f))
    (hper : Function.Periodic f period) (hreg : ∀ t, deriv f t ≠ 0) :
    ∃ μ lam : ℝ, 0 < μ ∧ 0 < lam ∧ ∀ t₀ s t, t₀ - lam ≤ s → s ≤ t → t ≤ t₀ + lam →
      μ * (t - s) ≤ ⟪deriv f t₀, f t - f s⟫ := by
  obtain ⟨c, M, hc, hcM⟩ := exists_deriv_bounds hcont hper hreg
  obtain ⟨ρ, hρ, hρu⟩ := exists_dist_le_of_periodic hcont (deriv_periodic_of_periodic hper)
    (half_pos hc)
  refine ⟨c ^ 2 / 2, ρ, by positivity, hρ, fun t₀ s t hs hst ht => ?_⟩
  set v := deriv f t₀
  have hv : c ≤ ‖v‖ := (hcM t₀).1
  let φ : ℝ → ℝ := fun u => ⟪v, f u⟫
  have hφ : ∀ u, HasDerivAt φ ⟪v, deriv f u⟫ u := fun u => by
    have := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u (hf u).hasDerivAt
    exact this
  have hD : Convex ℝ (Set.Icc (t₀ - ρ) (t₀ + ρ)) := convex_Icc _ _
  have hge : ∀ u ∈ interior (Set.Icc (t₀ - ρ) (t₀ + ρ)), c ^ 2 / 2 ≤ deriv φ u := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(hφ u).deriv]
    have hclose : ‖deriv f u - v‖ ≤ c / 2 := by
      apply hρu
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    have h1 : ⟪v, deriv f u⟫ = ‖v‖ ^ 2 + ⟪v, deriv f u - v⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h2 : -(‖v‖ * (c / 2)) ≤ ⟪v, deriv f u - v⟫ := by
      have := abs_real_inner_le_norm v (deriv f u - v)
      have h3 : ‖v‖ * ‖deriv f u - v‖ ≤ ‖v‖ * (c / 2) :=
        mul_le_mul_of_nonneg_left hclose (norm_nonneg _)
      linarith [neg_abs_le ⟪v, deriv f u - v⟫]
    rw [h1]
    nlinarith
  have := hD.mul_sub_le_image_sub_of_le_deriv
    (fun u _ => (hφ u).continuousAt.continuousWithinAt)
    (fun u _ => (hφ u).differentiableAt.differentiableWithinAt) hge s
    ⟨hs, by linarith⟩ t ⟨by linarith, ht⟩ hst
  simpa [φ, inner_sub_right] using this

/-! ### Specialisation to smooth knots -/

theorem Knot.exists_deriv_bounds {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∃ c M : ℝ, 0 < c ∧ ∀ t, c ≤ ‖deriv r t‖ ∧ ‖deriv r t‖ ≤ M :=
  Submission.Seed.Quadrisecant.exists_deriv_bounds (Knot.continuous_deriv hr) hr.periodic
    hr.regular

theorem Knot.exists_local_monotone {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∃ μ lam : ℝ, 0 < μ ∧ 0 < lam ∧ ∀ t₀ s t, t₀ - lam ≤ s → s ≤ t → t ≤ t₀ + lam →
      μ * (t - s) ≤ ⟪deriv r t₀, r t - r s⟫ :=
  Submission.Seed.Quadrisecant.exists_local_monotone (Knot.differentiable hr)
    (Knot.continuous_deriv hr) hr.periodic hr.regular

/-- Chord–arc bound for a single smooth knot: `κ |d| ≤ ‖r (a + d) - r a‖` for `|d| ≤ π`. -/
theorem Knot.exists_chordArc {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ t, κ ≤ ‖deriv r t‖) ∧
      ∀ a d : ℝ, |d| ≤ period / 2 → κ * |d| ≤ ‖r (a + d) - r a‖ := by
  obtain ⟨κ, hκ, h⟩ := exists_uniform_chordArc (H := fun t _ => r t)
    (fun _ => Knot.differentiable hr)
    ((Knot.continuous_deriv hr).comp continuous_fst)
    (fun _ _ => ⟨hr.periodic, hr.injective_on_period, hr.regular⟩)
  exact ⟨κ, hκ, (h 0 ⟨le_rfl, zero_le_one⟩).1, (h 0 ⟨le_rfl, zero_le_one⟩).2⟩

end Submission.Seed.Quadrisecant
