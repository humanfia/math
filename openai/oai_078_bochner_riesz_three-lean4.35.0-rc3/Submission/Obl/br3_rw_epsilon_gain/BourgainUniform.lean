-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainUniform.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainSlack

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence

/-- A robust grid projection gain with every numerical witness fixed. -/
def ProjectionGainAt (t k e η D : ℝ) : Prop := by
  classical
  exact ∀ (N : ℕ), 0 < N →
    let δ := 1 / (N : ℝ)
    δ < D → ∀ P : Finset (Grid N),
    δ ^ (η - t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ δ ^ (-t - η) →
    Nonconcentrated δ k (δ ^ (-η)) (cloud P) →
    ∀ S : Finset ℝ, S.Nonempty →
    (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |a - b|) →
    Nonconcentrated δ k (δ ^ (-η)) S →
    ∃ a ∈ S, ∀ Q : Finset (Grid N), Q ⊆ P →
      δ ^ e * P.card ≤ (Q.card : ℝ) →
      δ ^ (-t / 2 - e) ≤ (projectBins δ a Q).card

theorem exists_projection_gain_at (t k : ℝ)
    (ht : 0 < t) (ht2 : t < 2) (hk : 0 < k) (hkt : k ≤ min 1 t) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ ProjectionGainAt t k e η D := by
  obtain ⟨e, η, D, he, hη, hD, h⟩ := bourgain_cardinality_slack t k ht ht2 hk hkt
  refine ⟨e, η, D, he, hη, hD, ?_⟩
  intro N hN
  dsimp only
  intro hδD P hlow hupp hNC S hS hSbox hSsep hSNC
  apply h N hN hδD P hlow hupp hNC S hS hSbox hSsep
  simpa only [Nonconcentrated, Real.dist_eq] using hSNC

/-- Slack in the cardinality window also allows the dimension parameter to
vary, while the constants and the chosen scale threshold stay fixed. -/
theorem ProjectionGainAt.transfer {t t' k e e' η η' D D' : ℝ}
    (h : ProjectionGainAt t k e η D) (hD : D' ≤ D) (hD1 : D' ≤ 1)
    (he : e' ≤ e) (hη : η' ≤ η)
    (hlow : η' - t' ≤ η - t) (hupp : -t - η ≤ -t' - η')
    (hout : -t / 2 - e ≤ -t' / 2 - e') : ProjectionGainAt t' k e' η' D' := by
  classical
  intro N hN
  dsimp only
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  intro hδD P hPlo hPhi hPNC S hS hSbox hSsep hSNC
  have hδ1 : δ ≤ 1 := hδD.le.trans hD1
  have hC : δ ^ (-η') ≤ δ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  obtain ⟨a, ha, hlarge⟩ := h N hN (hδD.trans_le hD) P
    ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hlow).trans hPlo)
    (hPhi.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hupp))
    (hPNC.mono_constant hδ hC) S hS hSbox hSsep (hSNC.mono_constant hδ hC)
  refine ⟨a, ha, ?_⟩
  intro Q hQP hQ
  have hQ' : δ ^ e * P.card ≤ (Q.card : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he) (Nat.cast_nonneg _)).trans hQ
  exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hout).trans (hlarge Q hQP hQ')

theorem ProjectionGainAt.locally_uniform {t k e η D : ℝ}
    (h : ProjectionGainAt t k e η D) (he : 0 < e) (hη : 0 < η) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ t' : ℝ, |t' - t| < ν →
      ProjectionGainAt t' k (e / 2) (η / 2) (min D 1) := by
  let ν := min (η / 4) (e / 2)
  refine ⟨ν, lt_min (by linarith) (by linarith), ?_⟩
  intro t' ht'
  have hνeta : ν ≤ η / 4 := min_le_left _ _
  have hνe : ν ≤ e / 2 := min_le_right _ _
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ht'
  exact h.transfer (min_le_left _ _) (min_le_right _ _)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- A single positive robust projection gain works for every dimension in a
compact set, including the full cardinality slack and dense-subset quantifier. -/
theorem uniform_projection_gain_on_compact (k : ℝ) (hk : 0 < k)
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKrange : ∀ t ∈ K, 0 < t ∧ t < 2 ∧ k ≤ min 1 t) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ t ∈ K, ProjectionGainAt t k e η D := by
  classical
  have hlocal (t : K) : ∃ e ν η D : ℝ,
      0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧
        ∀ t' : ℝ, |t' - t.val| < ν → ProjectionGainAt t' k e η D := by
    obtain ⟨ht, ht2, hkt⟩ := hKrange t t.property
    obtain ⟨e, η, D, he, hη, hD, h⟩ := exists_projection_gain_at t k ht ht2 hk hkt
    obtain ⟨ν, hν, hloc⟩ := h.locally_uniform he hη
    exact ⟨e / 2, ν, η / 2, min D 1, by linarith, hν, by linarith,
      lt_min hD zero_lt_one, hloc⟩
  choose e ν η D he hν hη hD hl using hlocal
  obtain ⟨F, hFcover⟩ := hK.elim_finite_subcover
    (fun t : K => Metric.ball t.val (ν t)) (fun _ => Metric.isOpen_ball) (by
      intro t ht
      apply Set.mem_iUnion.mpr
      exact ⟨⟨t, ht⟩, by simpa using hν ⟨t, ht⟩⟩)
  have hF : F.Nonempty := by
    obtain ⟨t, ht⟩ := hKne
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hFcover ht)
    obtain ⟨hsF, _⟩ := Set.mem_iUnion.mp hs
    exact ⟨s, hsF⟩
  let e₀ := F.inf' hF e
  let η₀ := F.inf' hF η
  let D₀ := min 1 (F.inf' hF D)
  have he₀ : 0 < e₀ := (Finset.lt_inf'_iff _).mpr (fun t _ => he t)
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr (fun t _ => hη t)
  have hD₀ : 0 < D₀ := lt_min zero_lt_one
    ((Finset.lt_inf'_iff _).mpr (fun t _ => hD t))
  refine ⟨e₀, η₀, D₀, he₀, hη₀, hD₀, ?_⟩
  intro t ht
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hFcover ht)
  obtain ⟨hsF, hts⟩ := Set.mem_iUnion.mp hs
  have hts' : |t - s.val| < ν s := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hts
  have he_le : e₀ ≤ e s := Finset.inf'_le _ hsF
  have hη_le : η₀ ≤ η s := Finset.inf'_le _ hsF
  have hD_le : D₀ ≤ D s := (min_le_right _ _).trans (Finset.inf'_le _ hsF)
  exact (hl s t hts').transfer hD_le (min_le_left _ _) he_le hη_le
    (by linarith) (by linarith) (by linarith)

/-- Stronger point and slope Frostman exponents imply the same gain. -/
theorem ProjectionGainAt.mono_frostman {t k k' e η D : ℝ}
    (h : ProjectionGainAt t k e η D) (hkk : k ≤ k') :
    ProjectionGainAt t k' e η D := by
  classical
  intro N hN
  dsimp only
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  intro hδD P hlow hupp hNC S hS hSbox hSsep hSNC
  exact h N hN hδD P hlow hupp
    (hNC.mono_exponent hδ (Real.rpow_nonneg hδ.le _) hkk)
    S hS hSbox hSsep (hSNC.mono_exponent hδ (Real.rpow_nonneg hδ.le _) hkk)

/-- The gain is uniform as the point-cardinality dimension varies away from
zero and two, and the Frostman exponent is bounded below by a fixed constant. -/
theorem uniform_projection_gain_interval {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ t k : ℝ, κ ≤ t → t ≤ 2 - κ → κ ≤ k → ProjectionGainAt t k e η D := by
  obtain ⟨e, η, D, he, hη, hD, h⟩ :=
    uniform_projection_gain_on_compact κ hκ (K := Set.Icc κ (2 - κ))
      isCompact_Icc (Set.nonempty_Icc.mpr (by linarith)) (by
        intro t ht
        exact ⟨hκ.trans_le ht.1, by linarith [ht.2], le_min hκ1 ht.1⟩)
  exact ⟨e, η, D, he, hη, hD, fun t k ht ht' hk =>
    (h t ⟨ht, ht'⟩).mono_frostman hk⟩

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
