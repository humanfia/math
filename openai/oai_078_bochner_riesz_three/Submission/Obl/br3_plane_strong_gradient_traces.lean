import Mathlib
import ChallengeDeps
import Submission.Lib.BR3CharacteristicTools.Geometry
import Submission.Obl.br3_smooth_transverse_slice_estimate
import Submission.Obl.br3_essential_gradient_offset_trace
import Submission.Obl.br3_averaged_gradient_of_essential_offset_trace
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
set_option linter.unusedVariables false

/-!
# `Submission.br3_plane_strong_gradient_traces`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_plane_strong_gradient_traces`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_plane_strong_gradient_traces/`
belong to this obligation.
-/

theorem Submission.br3_plane_strong_gradient_traces : ∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ E:Finset (Fin n × Fin n),(∀ e ∈ E,e.1 < e.2) → ∀ d:Fin (n+1) → ℝ,(∀ j,0 ≤ d j) → ∀ (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ),LipschitzWith K f → ∀ (C:Set (Fin (n+1) → ℝ)),C = ({z | ∀ j k:Fin n,(j,k) ∈ E → z k.castSucc - z j.castSucc ≤ (c k - c j)*z (Fin.last n)}) → ∀ (Dm:Set (Fin (n+1) → ℝ)),Dm = ({z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0:ℝ) 1}) → ∀ (W:Set (ℝ × ℝ)),W = ({q | q.2 ∈ Set.Ioo (0:ℝ) 1}) → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → (∀ (z:Fin (n+1) → ℝ) (j:Fin (n+1)) (t:ℝ),z ∈ Dm → 0 ≤ t → z+t • Pi.single j 1 ∈ Dm → 0 ≤ f (z+t • Pi.single j 1) - f z ∧ f (z+t • Pi.single j 1) - f z ≤ d j*t) → (∀ (z:Fin (n+1) → ℝ) (j k:Fin (n+1)) (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z+t • Pi.single j 1 ∈ Dm → z+s • Pi.single k 1 ∈ Dm → z+t • Pi.single j 1+s • Pi.single k 1 ∈ Dm → f (z+t • Pi.single j 1+s • Pi.single k 1) - f (z+t • Pi.single j 1) - f (z+s • Pi.single k 1)+f z ≤ 0) → ∃ (A:Fin (n+1) → (ℝ × ℝ) → ℝ) (g:ℕ → (Fin (n+1) → ℝ) → ℝ), (∀ α,Measurable (A α)) ∧ (∀ α q,0 ≤ A α q ∧ A α q ≤ d α) ∧ (∀ l,ContDiff ℝ 2 (g l)) ∧ (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → Filter.Tendsto (fun l => ∫ q in Q,|g l (P q)-f (P q)|) Filter.atTop (nhds (0:ℝ)) ∧ (∀ α,Filter.Tendsto (fun l => ∫ q in Q,|(fderiv ℝ (g l) (P q)) (Pi.single α 1)-A α q|) Filter.atTop (nhds (0:ℝ))) ∧ (∀ᶠ l in Filter.atTop,∀ q ∈ Q,(∀ α,0 ≤ (fderiv ℝ (g l) (P q)) (Pi.single α 1) ∧ (fderiv ℝ (g l) (P q)) (Pi.single α 1) ≤ d α) ∧ (∀ α β:Fin (n+1),α ≠ β → (fderiv ℝ (fun z => (fderiv ℝ (g l) z) (Pi.single α 1)) (P q)) (Pi.single β 1) ≤ 0))) ∧ (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∀ R:ℝ,0 < R → Filter.Tendsto (fun h:ℝ => ∫ q in Q,∫ ξ in C ∩ Metric.closedBall 0 R,∑ α:Fin (n+1),|(fderiv ℝ f (P q+h • ξ)) (Pi.single α 1)-A α q|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0:ℝ))) := by
  intro n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect
  have hslices := Submission.br3_smooth_transverse_slice_estimate
    n hn c hc d hd W hW P hP
  obtain ⟨A, hAm, hAb, htrace⟩ := Submission.br3_essential_gradient_offset_trace
    n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect hslices
  have hCeq : C = Submission.Lib.BR3CharacteristicTools.depthCone c E := hC
  have hCmeas : MeasurableSet C := by
    rw [hCeq]
    exact (Submission.Lib.BR3CharacteristicTools.isClosed_depthCone c E).measurableSet
  have hscale : ∀ t : ℝ, 0 ≤ t → ∀ ξ ∈ C, t • ξ ∈ C := by
    intro t ht ξ hξ
    rw [hCeq] at hξ ⊢
    exact Submission.Lib.BR3CharacteristicTools.depthCone_smul c E hξ ht
  have hPcont : Continuous P := by
    have hPeq : P = fun q => Submission.Lib.BR3CharacteristicTools.planeMap c q := by
      funext q
      rw [hP]
      exact (Submission.Lib.BR3CharacteristicTools.planeMap_eq_snoc c q).symm
    rw [hPeq]
    exact (Submission.Lib.BR3CharacteristicTools.planeMap c).continuous
  have havg := Submission.br3_averaged_gradient_of_essential_offset_trace
    (n+1) C hCmeas hscale K f hf W P hPcont d hd A hAm hAb htrace
  obtain ⟨g, hgs, hconv⟩ := Submission.br3_inward_smooth_realization_of_averaged_trace
    n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect A hAm hAb havg
  exact ⟨A, g, hAm, hAb, hgs, hconv, havg⟩
