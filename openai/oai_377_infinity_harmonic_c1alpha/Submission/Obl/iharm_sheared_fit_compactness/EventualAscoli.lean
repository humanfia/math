import Submission.Lib.IHarmAscoli

namespace Submission.Obl.iharm_sheared_fit_compactness

open Filter Topology Set

/-- A continuous family with a common modulus after each finite prefix is equicontinuous. -/
theorem equicontinuous_of_eventual_modulus {X : Type*} [PseudoMetricSpace X]
    (w : ℕ → X → ℝ) (hc : ∀ n, Continuous (w n))
    (he : ∀ x ε, 0 < ε → ∃ δ > 0,
      ∀ᶠ n in atTop, ∀ y, dist y x < δ → dist (w n x) (w n y) < ε) :
    Equicontinuous w := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := he x ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmod
  have hfin : Equicontinuous (fun n : Fin N => w n) :=
    equicontinuous_finite.mpr (fun n => hc n)
  obtain ⟨η, hη, hsmall⟩ := Metric.equicontinuousAt_iff.mp (hfin x) ε hε
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro y hy n
  by_cases hn : n < N
  · exact hsmall y (hy.trans_le (min_le_right _ _)) ⟨n, hn⟩
  · exact hN n (Nat.le_of_not_gt hn) y (hy.trans_le (min_le_left _ _))

/-- Eventual bounds suffice for pointwise boundedness of a real sequence. -/
theorem bound_of_eventual_bound (u : ℕ → ℝ) {M : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ M) : ∃ B, ∀ n, |u n| ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨max M (∑ n ∈ Finset.range N, |u n|), ?_⟩
  intro n
  by_cases hn : n < N
  · exact (Finset.single_le_sum (fun i _ => abs_nonneg (u i))
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n (Nat.le_of_not_gt hn)).trans (le_max_left _ _)

/-- Ascoli extraction when continuity, boundedness, and a local modulus hold eventually.
The discarded prefix may depend on the radius, point, and requested accuracy. -/
theorem exists_subsequence_of_eventual_modulus {X : Type*} [NormedAddCommGroup X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (v : ℕ → X → ℝ)
    (hc : ∀ K : ℝ, 0 < K →
      ∀ᶠ n in atTop, ContinuousOn (v n) (Metric.closedBall (0 : X) K))
    (he : ∀ x ε, 0 < ε → ∃ δ > 0,
      ∀ᶠ n in atTop, ∀ y, dist y x < δ → dist (v n x) (v n y) < ε)
    (hb : ∀ x, ∃ M, ∀ᶠ n in atTop, |v n x| ≤ M) :
    ∃ (s : ℕ → ℕ) (g : X → ℝ), StrictMono s ∧
      TendstoLocallyUniformly (fun n => v (s n)) g atTop ∧ Continuous g := by
  classical
  obtain ⟨s, hs, hsc⟩ := extraction_forall_of_eventually
    (fun n : ℕ => hc ((n : ℝ) + 1) (by positivity))
  have hex (n : ℕ) : ∃ w : C(X, ℝ),
      ∀ x, ‖x‖ ≤ (n : ℝ) + 1 → w x = v (s n) x := by
    let f : C(Metric.closedBall (0 : X) ((n : ℝ) + 1), ℝ) :=
      ⟨_, (hsc n).domRestrict⟩
    obtain ⟨w, hw⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall f
    refine ⟨w, fun x hx => ?_⟩
    exact congrArg (fun a : C(Metric.closedBall (0 : X) ((n : ℝ) + 1), ℝ) =>
      a ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx⟩) hw
  choose w hw using hex
  have hagree (K : ℝ) : ∀ᶠ n in atTop,
      ∀ x, ‖x‖ ≤ K → w n x = v (s n) x := by
    obtain ⟨N, hN⟩ := exists_nat_ge K
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hw n x (by linarith)
  have hwe : Equicontinuous (fun n => (w n : X → ℝ)) := by
    apply equicontinuous_of_eventual_modulus _ (fun n => (w n).continuous)
    intro x ε hε
    obtain ⟨δ, hδ, hmod⟩ := he x ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually hmod, hagree (‖x‖ + 1)] with n hn hna y hy
    rw [hna x (by linarith), hna y ?_]
    · exact hn y (hy.trans_le (min_le_left _ _))
    · have hxy : ‖y - x‖ < 1 := by
        simpa only [dist_eq_norm] using hy.trans_le (min_le_right δ 1)
      calc
        ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
  have hwb : ∀ x, ∃ M : ℝ, ∀ n, |w n x| ≤ M := by
    intro x
    obtain ⟨M, hM⟩ := hb x
    apply bound_of_eventual_bound (fun n => w n x)
    filter_upwards [hs.tendsto_atTop.eventually hM, hagree ‖x‖] with n hn hna
    simpa only [hna x le_rfl] using hn
  obtain ⟨g, hgc, r, hr, hlim⟩ :=
    Submission.Lib.IHarmAscoli.exists_locally_uniform_subsequence
      (fun n => (w n : X → ℝ)) (fun n => (w n).continuous) hwe hwb
  refine ⟨s ∘ r, g, hs.comp hr, ?_, hgc⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hlim ⊢
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  apply (hlim K hK).congr
  filter_upwards [hr.tendsto_atTop.eventually (hagree B)] with n hn x hx
  exact hn x (hB x hx)

end Submission.Obl.iharm_sheared_fit_compactness
