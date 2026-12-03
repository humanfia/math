import Mathlib
import ChallengeDeps
import Submission.Obl.br3_essential_gradient_offset_trace.Slice
import Submission.Obl.br3_essential_gradient_offset_trace.Traces
set_option linter.unusedVariables false

open Submission.Lib.BR3CharacteristicTools
open Submission.Obl.br3_essential_gradient_offset_trace

/-!
# `Submission.br3_essential_gradient_offset_trace`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_essential_gradient_offset_trace`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_essential_gradient_offset_trace/`
belong to this obligation.
-/

theorem Submission.br3_essential_gradient_offset_trace : ∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ E:Finset (Fin n × Fin n),(∀ e ∈ E,e.1 < e.2) → ∀ d:Fin (n+1) → ℝ,(∀ j,0 ≤ d j) → ∀ (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ),LipschitzWith K f → ∀ (C:Set (Fin (n+1) → ℝ)),C = ({z | ∀ j k:Fin n,(j,k) ∈ E → z k.castSucc - z j.castSucc ≤ (c k - c j)*z (Fin.last n)}) → ∀ (Dm:Set (Fin (n+1) → ℝ)),Dm = ({z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0:ℝ) 1}) → ∀ (W:Set (ℝ × ℝ)),W = ({q | q.2 ∈ Set.Ioo (0:ℝ) 1}) → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → (∀ (z:Fin (n+1) → ℝ) (j:Fin (n+1)) (t:ℝ),z ∈ Dm → 0 ≤ t → z+t • Pi.single j 1 ∈ Dm → 0 ≤ f (z+t • Pi.single j 1) - f z ∧ f (z+t • Pi.single j 1) - f z ≤ d j*t) → (∀ (z:Fin (n+1) → ℝ) (j k:Fin (n+1)) (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z+t • Pi.single j 1 ∈ Dm → z+s • Pi.single k 1 ∈ Dm → z+t • Pi.single j 1+s • Pi.single k 1 ∈ Dm → f (z+t • Pi.single j 1+s • Pi.single k 1) - f (z+t • Pi.single j 1) - f (z+s • Pi.single k 1)+f z ≤ 0) → (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∃ (Q':Set (ℝ × ℝ)) (M:ℝ),IsCompact Q' ∧ Q ⊆ interior Q' ∧ Q' ⊆ W ∧ 0 ≤ M ∧ ∀ (u:(Fin (n+1) → ℝ) → ℝ),ContDiff ℝ 2 u → ∀ (α:Fin (n+1)) (η θ:Fin (n+1) → ℝ),η α = θ α → (∀ s:ℝ,s ∈ Set.Icc (0:ℝ) 1 → ∀ q ∈ Q',(∀ β,0 ≤ (fderiv ℝ u (P q+((1-s) • η+s • θ))) (Pi.single β 1) ∧ (fderiv ℝ u (P q+((1-s) • η+s • θ))) (Pi.single β 1) ≤ d β) ∧ (∀ β γ:Fin (n+1),β ≠ γ → (fderiv ℝ (fun z => (fderiv ℝ u z) (Pi.single β 1)) (P q+((1-s) • η+s • θ))) (Pi.single γ 1) ≤ 0)) → (∫ q in Q,|(fderiv ℝ u (P q+η)) (Pi.single α 1)-(fderiv ℝ u (P q+θ)) (Pi.single α 1)|) ≤ M*‖η-θ‖) → ∃ A:Fin (n+1) → (ℝ × ℝ) → ℝ,(∀ α,Measurable (A α)) ∧ (∀ α q,0 ≤ A α q ∧ A α q ≤ d α) ∧ (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∀ ε:ℝ,0 < ε → ∃ δ:ℝ,0 < δ ∧ (∀ᵐ η ∂MeasureTheory.volume.restrict (C ∩ Metric.ball 0 δ),(∫ q in Q,∑ α:Fin (n+1),|(fderiv ℝ f (P q+η)) (Pi.single α 1)-A α q|) ≤ ε)) := by
  intro n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect htrans
  change C = depthCone c E at hC
  change W = planeStrip at hW
  have hDm' : Dm = depthDomain c E := by
    rw [hDm, hC]
    rfl
  have hP' : P = fun q => planeMap c q := by
    funext q
    rw [hP]
    exact (planeMap_eq_snoc c q).symm
  rw [hDm'] at hinc hrect
  rw [hW, hP'] at htrans
  rw [hC, hW, hP']
  obtain ⟨G, hG, hGi, hslice⟩ :=
    exists_good_offsets_slice_estimate c E hd hf hinc hrect htrans
  apply essential_trace_of_slice_estimates c hc E hE d hd f hf hinc hG hGi
  intro α Q hQ hQW
  obtain ⟨r, hr, M, hM, h⟩ := hslice Q hQ hQW
  exact ⟨r, hr, M, hM, h α⟩
