import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.WeakIdentities
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.MeasureOfDensities
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.PrefixAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

noncomputable def cumulativeDensity {n : ℕ} (c : Fin n → ℝ)
    (f : (Fin (n + 1) → ℝ) → ℝ) (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  -(∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
    fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1))

lemma cumulativeDensity_continuous {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (m : ℕ) :
    Continuous (cumulativeDensity c f m) := by
  apply Continuous.neg
  apply continuous_finsetSum
  intro j _
  have hs : ContDiff ℝ 1 (fun q => coordinateDerivative f j.castSucc (planeMap c q)) :=
    (coordinateDerivative_contDiff hf j.castSucc).comp (planeMap c).contDiff
  exact (hs.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma cumulativeDensity_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : Monotone c)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (m : ℕ) (q : ℝ × ℝ)
    (hH : ∀ α β : Fin (n + 1), α ≠ β → mixedDerivative f α β (planeMap c q) ≤ 0) :
    0 ≤ cumulativeDensity c f m q := by
  unfold cumulativeDensity
  apply neg_nonneg.mpr
  simp_rw [fderiv_plane_characteristic c hf]
  exact prefix_characteristic_nonpos c
    (fun j => mixedDerivative f j.castSucc (Fin.last n) (planeMap c q))
    (fun j k => mixedDerivative f j.castSucc k.castSucc (planeMap c q)) hc
    (fun j => hH _ _ (Fin.castSucc_ne_last j))
    (fun j k hjk => hH _ _ (fun h => hjk (Fin.castSucc_injective n h)))
    (fun j k => mixedDerivative_symm hf _ _ _) m

lemma cumulativeDensity_integral {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (m : ℕ)
    {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    (∫ q, φ q * cumulativeDensity c f m q) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
        ∫ q, coordinateDerivative f j.castSucc (planeMap c q) * fderiv ℝ φ q (-c j, 1) := by
  have hs (j : Fin n) : ContDiff ℝ 1
      (fun q => coordinateDerivative f j.castSucc (planeMap c q)) :=
    (coordinateDerivative_contDiff hf j.castSucc).comp (planeMap c).contDiff
  have hi (j : Fin n) : Integrable (fun q =>
      φ q * fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1)) := by
    have hd : Continuous (fun q =>
        fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1)) :=
      ((hs j).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hφ.continuous.mul hd).integrable_of_hasCompactSupport hcφ.mul_right
  unfold cumulativeDensity
  simp_rw [mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum _ (fun j _ => hi j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_comm] using (compact_ibp (hs j) hφ hcφ (-c j, 1)).symm

lemma exists_cumulative_measures {n : ℕ} {c : Fin n → ℝ} (hc : Monotone c)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {d : Fin (n + 1) → ℝ} {A : Fin (n + 1) → (ℝ × ℝ) → ℝ}
    {g : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    (hA : ∀ α, Measurable (A α)) (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    (hsign : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      ∀ᶠ l in atTop, ∀ q ∈ Q, ∀ α β : Fin (n + 1), α ≠ β →
        mixedDerivative (g l) α β (planeMap c q) ≤ 0) :
    ∃ τ : Fin n → Measure (ℝ × ℝ),
      (∀ j Q, IsCompact Q → Q ⊆ W → τ j Q < ⊤) ∧
      (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        ∀ j, (∫ q, φ q ∂τ j) = ∑ k : Fin n,
          if k ≤ j then (∫ q, A k.castSucc q * fderiv ℝ φ q (-c k, 1)) else 0) := by
  classical
  have hconv (m : ℕ) (φ : (ℝ × ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
      (hcφ : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
      Tendsto (fun l => ∫ q, φ q * cumulativeDensity c (g l) m q) atTop
        (𝓝 (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
          ∫ q, A j.castSucc q * fderiv ℝ φ q (-c j, 1))) := by
    have ht (j : Fin n) := gradient_test_tendsto c hA hAbound hg hconv1 j.castSucc
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hcφ.fderiv_apply ℝ (-c j, 1))
      ((tsupport_fderiv_apply_subset ℝ (-c j, 1)).trans hφW)
    exact (tendsto_finsetSum _ (fun j _ => ht j)).congr'
      (Eventually.of_forall (fun l => (cumulativeDensity_integral c (hg l) m hφ hcφ).symm))
  have hm (m : ℕ) : ∃ μ : Measure (ℝ × ℝ),
      (∀ Q, IsCompact Q → Q ⊆ W → μ Q < ⊤) ∧
      (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        (∫ q, φ q ∂μ) = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
          ∫ q, A j.castSucc q * fderiv ℝ φ q (-c j, 1)) := by
    obtain ⟨μ, hμfinite, hμlim⟩ := exists_measure_of_densities volume hW
      (fun l => cumulativeDensity c (g l) m)
      (fun l => cumulativeDensity_continuous c (hg l) m)
      (fun Q hQ hQW => (hsign Q hQ hQW).mono (fun l hl q hq =>
        cumulativeDensity_nonneg hc (hg l) m q (hl q hq)))
      (fun φ hφ hcφ hφW => ⟨_, hconv m φ hφ hcφ hφW⟩)
    exact ⟨μ, hμfinite, fun φ hφ hcφ hφW =>
      tendsto_nhds_unique (hμlim φ hφ hcφ hφW) (hconv m φ hφ hcφ hφW)⟩
  choose μ hμfinite hμeq using hm
  refine ⟨fun j => μ (j.val + 1), fun j => hμfinite (j.val + 1), ?_⟩
  intro φ hφ hcφ hφW j
  rw [hμeq (j.val + 1) φ hφ hcφ hφW, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (k.val < j.val + 1) ↔ k ≤ j := by change _ ↔ k.val ≤ j.val; omega
  simp only [hk]

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
