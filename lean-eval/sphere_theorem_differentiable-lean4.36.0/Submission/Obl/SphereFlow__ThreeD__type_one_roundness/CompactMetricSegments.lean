import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Filter
open scoped Topology NNReal ENNReal

/-- In a connected extended metric space all distances are finite. -/
theorem edist_ne_top_of_preconnected
    {X : Type*} [PseudoEMetricSpace X] [PreconnectedSpace X] (x y : X) :
    edist x y ≠ ⊤ := by
  have hc : IsClopen (Metric.eball x (⊤ : ℝ≥0∞)) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hu := hc.eq_univ (show (Metric.eball x (⊤ : ℝ≥0∞)).Nonempty from
    ⟨x, by simp⟩)
  have hy : y ∈ Metric.eball x (⊤ : ℝ≥0∞) := by rw [hu]; trivial
  simpa only [Metric.mem_eball, edist_comm, lt_top_iff_ne_top] using hy

/-- Compactness turns arbitrarily close Lipschitz realizations of the endpoint
distance into an exact metric segment. No regularity of the approximations is
needed outside the unit interval. -/
theorem exists_metric_segment_of_approximate_lipschitz
    {X : Type*} [MetricSpace X] [CompactSpace X] (x y : X)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (c s) (c t) ≤ (dist x y + ε) * |s - t|) :
    ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (c s) (c t) = dist x y * |s - t| := by
  classical
  choose c hc0 hc1 hc using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  let g : ℝ → X := (F.map c).lim
  have hlim : Tendsto c (F : Filter ℕ) (𝓝 g) := (F.map c).le_nhds_lim
  have heval (s : ℝ) : Tendsto (fun n => c n s) (F : Filter ℕ) (𝓝 (g s)) :=
    (continuous_apply s).tendsto (g) |>.comp hlim
  have hg0 : g 0 = x := by
    apply tendsto_nhds_unique (heval 0)
    simpa only [hc0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) (F : Filter ℕ) (𝓝 x))
  have hg1 : g 1 = y := by
    apply tendsto_nhds_unique (heval 1)
    simpa only [hc1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) (F : Filter ℕ) (𝓝 y))
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)
  have hup : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (g s) (g t) ≤ dist x y * |s - t| := by
    intro s hs t ht
    have hb : Tendsto (fun n : ℕ => (dist x y + 1 / ((n : ℝ) + 1)) * |s - t|)
        (F : Filter ℕ) (𝓝 (dist x y * |s - t|)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hε).mul_const |s - t|
    exact le_of_tendsto_of_tendsto ((heval s).dist (heval t)) hb
      (Eventually.of_forall (fun n => hc n s hs t ht))
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (g s) (g t) = dist x y * (t - s) := by
    intro s hs t ht hst
    have hleft := hup 0 (by simp) s hs
    have hright := hup t ht 1 (by simp)
    have hmid := hup s hs t ht
    rw [hg0, zero_sub, abs_neg, abs_of_nonneg hs.1] at hleft
    rw [hg1, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hright
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hmid
    have htri : dist x y ≤ dist x (g s) + dist (g s) (g t) + dist (g t) y :=
      (dist_triangle x (g s) y).trans (by linarith [dist_triangle (g s) (g t) y])
    nlinarith
  refine ⟨g, hg0, hg1, ?_⟩
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [heq s hs t ht hst, abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  · rw [dist_comm, heq t ht s hs hts, abs_of_nonneg (sub_nonneg.mpr hts)]


/-- A continuous accumulated-length function gives a Lipschitz reparameterization,
even if the original curve has constant pieces. -/
theorem exists_lipschitz_reparam_of_length_function
    {X : Type*} [MetricSpace X] (c : ℝ → X) (ℓ : ℝ → ℝ)
    (hℓ : ContinuousOn ℓ (Icc (0 : ℝ) 1))
    (hmono : MonotoneOn ℓ (Icc (0 : ℝ) 1)) (hzero : ℓ 0 = 0)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (c s) (c t) ≤ ℓ t - ℓ s) :
    ∃ g : ℝ → X, g 0 = c 0 ∧ g 1 = c 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (g s) (g t) ≤ ℓ 1 * |s - t| := by
  classical
  have hL : 0 ≤ ℓ 1 := by
    simpa only [hzero] using hmono (show (0 : ℝ) ∈ Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_le_one
  have hsurj : ∀ s : Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ℓ t = ℓ 1 * s := by
    intro s
    apply intermediate_value_Icc zero_le_one hℓ
    rw [hzero]
    exact ⟨mul_nonneg hL s.2.1, mul_le_of_le_one_right hL s.2.2⟩
  choose τ hτ hv using hsurj
  let g : ℝ → X := fun s => c (τ (projIcc 0 1 zero_le_one s))
  have habs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (c s) (c t) ≤ |ℓ s - ℓ t| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · simpa only [abs_of_nonpos (sub_nonpos.mpr (hmono hs ht hst)), neg_sub] using
        hbound s hs t ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (hmono ht hs hts))]
      exact hbound t ht s hs hts
  have hg0 : g 0 = c 0 := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have h := habs (τ (projIcc 0 1 zero_le_one 0)) (hτ _) 0 (by simp)
    simpa [g, hv, hzero] using h
  have hg1 : g 1 = c 1 := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have h := habs (τ (projIcc 0 1 zero_le_one 1)) (hτ _) 1 (by simp)
    simpa [g, hv] using h
  refine ⟨g, hg0, hg1, ?_⟩
  intro s hs t ht
  have h := habs (τ (projIcc 0 1 zero_le_one s)) (hτ _)
    (τ (projIcc 0 1 zero_le_one t)) (hτ _)
  simpa only [g, hv, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
    ← mul_sub, abs_mul, abs_of_nonneg hL] using h

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
