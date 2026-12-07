import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.MetricSegment

open Set Filter Metric
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Compactness turns fine metric chains into an exact metric segment. -/
theorem exists_metric_segment
    (hsplit : ∀ (x y : X) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ z : X, dist x z = r ∧ dist z y = dist x y - r)
    (x y : X) :
    ∃ γ : unitInterval → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : unitInterval, dist (γ s) (γ t) = dist x y * |(s : ℝ) - t| := by
  classical
  choose f hf0 hf1 hfstep using fun n => exists_equidistant_chain hsplit n x y
  let a : ℕ → unitInterval → X := fun n t => f n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let γ : unitInterval → X := fun t => (U.map (fun n => a n t)).lim
  have hlim (t : unitInterval) : Tendsto (fun n => a n t) (U : Filter ℕ) (𝓝 (γ t)) :=
    (U.map (fun n => a n t)).le_nhds_lim
  have hzero : γ 0 = x := by
    apply tendsto_nhds_unique (hlim 0)
    simp [a, hf0]
  have hone : γ 1 = y := by
    apply tendsto_nhds_unique (hlim 1)
    change Tendsto (fun n => f n ⌊((n + 1 : ℕ) : ℝ) * (1 : ℝ)⌋₊)
      (U : Filter ℕ) (𝓝 y)
    simp only [mul_one, Nat.floor_natCast, hf1]
    exact tendsto_const_nhds
  have hmesh : Tendsto (fun n : ℕ => dist x y / (n + 1 : ℕ)) (U : Filter ℕ) (𝓝 0) := by
    apply Filter.Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_add
          tendsto_const_nhds))
  have hle (s t : unitInterval) : dist (γ s) (γ t) ≤ dist x y * |(s : ℝ) - t| := by
    have hupper : Tendsto
        (fun n : ℕ => dist x y * |(s : ℝ) - t| + dist x y / (n + 1 : ℕ))
        (U : Filter ℕ) (𝓝 (dist x y * |(s : ℝ) - t|)) := by
      simpa using tendsto_const_nhds.add hmesh
    apply le_of_tendsto_of_tendsto ((hlim s).dist (hlim t)) hupper
    apply Filter.Eventually.of_forall
    intro n
    exact chain_floor_dist_le (Nat.succ_pos n) dist_nonneg
      (fun k hk => hfstep n k (by omega)) s.property t.property
  have hLip : LipschitzWith ⟨dist x y, dist_nonneg⟩ γ := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    change dist (γ s) (γ t) ≤ dist x y * dist s t
    simpa only [Subtype.dist_eq, Real.dist_eq] using hle s t
  refine ⟨γ, hLip.continuous, hzero, hone, ?_⟩
  intro s t
  apply le_antisymm (hle s t)
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · simpa only [dist_comm, abs_sub_comm] using this t s (le_of_not_ge hst)
  have hs := hle 0 s
  have ht := hle t 1
  have htri := dist_triangle4 (γ 0) (γ s) (γ t) (γ 1)
  rw [hzero, hone] at htri
  rw [hzero] at hs
  rw [hone] at ht
  have hsabs : |((0 : unitInterval) : ℝ) - s| = (s : ℝ) := by
    simp [abs_of_nonneg s.property.1]
  have htabs : |(t : ℝ) - (1 : unitInterval)| = 1 - (t : ℝ) := by
    change |(t : ℝ) - 1| = 1 - (t : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    ring
  rw [hsabs] at hs
  rw [htabs] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  nlinarith

/-- A metric segment on the unit interval extends continuously to the real line. -/
theorem exists_metric_segment_real
    (hsplit : ∀ (x y : X) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ z : X, dist x z = r ∧ dist z y = dist x y - r)
    (x y : X) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = dist x y * |s - t| := by
  obtain ⟨γ, hγ, h0, h1, hd⟩ := exists_metric_segment hsplit x y
  refine ⟨γ ∘ projIcc 0 1 zero_le_one, hγ.comp continuous_projIcc, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h1
  · intro s hs t ht
    simpa only [Function.comp_apply, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht] using
      hd ⟨s, hs⟩ ⟨t, ht⟩

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
