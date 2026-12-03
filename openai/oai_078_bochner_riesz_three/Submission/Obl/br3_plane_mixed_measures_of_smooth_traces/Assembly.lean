import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.WeakIdentities
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.Adjacent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

lemma smooth_traces_of_prefix_measures {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (hc : StrictMono c) {W : Set (ℝ × ℝ)}
    {d : Fin (n + 1) → ℝ} {A : Fin (n + 1) → (ℝ × ℝ) → ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hA : ∀ α, Measurable (A α))
    (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv0 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      Tendsto (fun l => ∫ q in Q, |g l (planeMap c q) - f (planeMap c q)|) atTop (𝓝 0))
    (hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    (τ : Fin n → Measure (ℝ × ℝ))
    (hτfinite : ∀ j Q, IsCompact Q → Q ⊆ W → τ j Q < ⊤)
    (hτprefix : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∀ j, (∫ q, φ q ∂τ j) = ∑ k : Fin n,
        if k ≤ j then (∫ q, A k.castSucc q * fderiv ℝ φ q (-c k, 1)) else 0) :
    ∃ (ν : Fin n → Fin n → Measure (ℝ × ℝ)) (σ : Fin n → Measure (ℝ × ℝ)),
      (∀ j k, ν j k = ν k j) ∧ (∀ j, ν j j = 0) ∧
      (∀ j k Q, IsCompact Q → Q ⊆ W → ν j k Q < ⊤) ∧
      (∀ j Q, IsCompact Q → Q ⊆ W → σ j Q < ⊤) ∧
      (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        (∫ q, f (planeMap c q) * fderiv ℝ φ q (1, 0)) =
          -(∫ q, (∑ j : Fin n, A j.castSucc q) * φ q) ∧
        (∫ q, f (planeMap c q) * fderiv ℝ φ q (0, 1)) =
          -(∫ q, ((∑ j : Fin n, c j * A j.castSucc q) + A (Fin.last n) q) * φ q) ∧
        (∀ j : Fin n, (∫ q, A j.castSucc q * fderiv ℝ φ q (-c j, 1)) =
          (∫ q, φ q ∂σ j) + ∑ k : Fin n, (c k - c j) * (∫ q, φ q ∂ν j k)) ∧
        (∫ q, A (Fin.last n) q * fderiv ℝ φ q (1, 0)) =
          ∑ j : Fin n, ∫ q, φ q ∂σ j) := by
  refine ⟨adjacentNu c τ, adjacentSigma τ, adjacentNu_symm c τ, adjacentNu_diag c τ,
    ?_, ?_, ?_⟩
  · intro j k Q hQ hQW
    exact adjacentNu_finite c τ Q (fun i => hτfinite i Q hQ hQW) j k
  · intro j Q hQ hQW
    exact adjacentSigma_finite τ Q (fun i => hτfinite i Q hQ hQW) j
  · intro φ hφ hcφ hφW
    obtain ⟨h₁, h₂, htotal⟩ := first_order_weak_identities c hf hA hAbound hg hconv0 hconv1 hφ hcφ hφW
    have hτ (j : Fin n) :
        (∑ k : Fin n, if k ≤ j then (∫ q, A k.castSucc q * fderiv ℝ φ q (-c k, 1)) else 0) =
          ∫ q, φ q ∂τ j := (hτprefix φ hφ hcφ hφW j).symm
    refine ⟨h₁, h₂, ?_, ?_⟩
    · exact adjacent_characteristic c hc τ φ
        (fun k => ∫ q, A k.castSucc q * fderiv ℝ φ q (-c k, 1)) hτ
    · exact htotal.trans (adjacent_label hn τ φ
        (fun k => ∫ q, A k.castSucc q * fderiv ℝ φ q (-c k, 1)) hτ).symm

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
