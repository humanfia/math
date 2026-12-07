import Submission.Lib.FloerMinmax

/-! Extension of rational action levels and selection from a finite local action spectrum. -/

namespace Submission.Obl.Weinstein__contactFloerClassRepresentatives

open Set Filter
open scoped Topology

/-- Small pairwise oscillation near each point of an open tail gives a unique
limit at each such point. The extension also takes the original rational values. -/
theorem extend_rational_levels (m : ℚ → ℝ) (T : ℝ)
    (hosc : ∀ r > T, ∀ η > (0 : ℝ), ∃ U ∈ 𝓝 r, ∀ p q : ℚ,
      (p : ℝ) ∈ U → (q : ℝ) ∈ U → |m p - m q| < η) :
    ∃ A : ℝ → ℝ, (∀ r > T, ContinuousAt A r) ∧ ∀ q : ℚ, T < (q : ℝ) → A q = m q := by
  -- Adapt x0035's two-endpoint extension (RegularContinuation, db381f2) to ℚ ⊂ ℝ.
  let castQ : ℚ → ℝ := Rat.cast
  have hd := Rat.isDenseEmbedding_coe_real.isDenseInducing
  have hlim (r : ℝ) (hr : T < r) : ∃ v, Tendsto m (comap castQ (𝓝 r)) (𝓝 v) := by
    let l := comap castQ (𝓝 r)
    have : NeBot l := hd.comap_nhds_neBot r
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstanceAs (NeBot (map m l)), fun η hη => ?_⟩
    obtain ⟨U, hU, hpq⟩ := hosc r hr η hη
    refine ⟨m '' (castQ ⁻¹' U), image_mem_map (preimage_mem_comap hU), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact hpq p q hp hq
  refine ⟨hd.extend m, fun r hr => hd.continuousAt_extend ?_, ?_⟩
  · filter_upwards [lt_mem_nhds hr] with t ht using hlim t ht
  · intro q hq
    apply hd.extend_eq_at
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨U, hU, hpq⟩ := hosc q hq η hη
    filter_upwards [Rat.continuous_coe_real.continuousAt.preimage_mem_nhds hU] with p hp
    exact hpq p q hp (mem_of_mem_nhds hU)

/-- A list of continuous branches covering the rational values near a point
covers all the values there. Distinct center values then identify the active germ. -/
theorem active_branch_from_rational_values {T r : ℝ} {A : ℝ → ℝ} (hr : T < r)
    (hA : ∀ t > T, ContinuousAt A t) {k : ℕ} (v : Fin k → C(ℝ, ℝ))
    (hdist : Function.Injective (fun i => v i r)) {U : Set ℝ} (hU : U ∈ 𝓝 r)
    (hq : ∀ q : ℚ, (q : ℝ) ∈ U → ∃ i, A q = v i q) :
    ∃ i, A =ᶠ[𝓝 r] (v i) := by
  apply Submission.Lib.FloerMinmax.exists_active_branch (fun i s => v i s) (hA r hr)
    (fun i => (v i).continuous.continuousAt) _ hdist
  filter_upwards [lt_mem_nhds hr, eventually_mem_nhds_iff.mpr hU] with t ht hUt
  by_contra hmiss
  have hne : ∀ᶠ s in 𝓝 t, ∀ i, A s ≠ v i s := by
    apply eventually_all.mpr
    intro i
    have hdiff : A t - v i t ≠ 0 := sub_ne_zero.mpr (fun h => hmiss ⟨i, h⟩)
    filter_upwards [((hA t ht).sub (v i).continuous.continuousAt).eventually_ne hdiff]
      with s hs using sub_ne_zero.mp hs
  obtain ⟨_, ⟨hs, q, rfl⟩⟩ := mem_closure_iff_nhds.mp (Rat.isDenseEmbedding_coe_real.dense t) _
    (inter_mem hUt hne)
  obtain ⟨i, hi⟩ := hq q hs.1
  exact hs.2 i hi

end Submission.Obl.Weinstein__contactFloerClassRepresentatives
