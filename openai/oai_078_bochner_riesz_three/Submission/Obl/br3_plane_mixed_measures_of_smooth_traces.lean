import Mathlib
import ChallengeDeps
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.Assembly
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.Cumulative

open MeasureTheory Filter Topology
open Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
set_option linter.unusedVariables false

/-!
# `Submission.br3_plane_mixed_measures_of_smooth_traces`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_plane_mixed_measures_of_smooth_traces/`
belong to this obligation.
-/

theorem Submission.br3_plane_mixed_measures_of_smooth_traces : ∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ d:Fin (n+1) → ℝ,(∀ α,0 ≤ d α) → ∀ (f:(Fin (n+1) → ℝ) → ℝ),Continuous f → ∀ (W:Set (ℝ × ℝ)),IsOpen W → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → ∀ A:Fin (n+1) → (ℝ × ℝ) → ℝ,(∀ α,Measurable (A α)) → (∀ α q,0 ≤ A α q ∧ A α q ≤ d α) → ∀ g:ℕ → (Fin (n+1) → ℝ) → ℝ,(∀ l,ContDiff ℝ 2 (g l)) → (∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → Filter.Tendsto (fun l => ∫ q in Q,|g l (P q)-f (P q)|) Filter.atTop (nhds (0:ℝ)) ∧ (∀ α,Filter.Tendsto (fun l => ∫ q in Q,|(fderiv ℝ (g l) (P q)) (Pi.single α 1)-A α q|) Filter.atTop (nhds (0:ℝ))) ∧ (∀ᶠ l in Filter.atTop,∀ q ∈ Q,(∀ α,0 ≤ (fderiv ℝ (g l) (P q)) (Pi.single α 1) ∧ (fderiv ℝ (g l) (P q)) (Pi.single α 1) ≤ d α) ∧ (∀ α β:Fin (n+1),α ≠ β → (fderiv ℝ (fun z => (fderiv ℝ (g l) z) (Pi.single α 1)) (P q)) (Pi.single β 1) ≤ 0))) → ∃ (ν:Fin n → Fin n → MeasureTheory.Measure (ℝ × ℝ)) (σ:Fin n → MeasureTheory.Measure (ℝ × ℝ)), (∀ j k,ν j k = ν k j) ∧ (∀ j,ν j j = 0) ∧ (∀ j k (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ν j k Q < ⊤) ∧ (∀ j (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → σ j Q < ⊤) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,f (P q)*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j:Fin n,A j.castSucc q)*φ q) ∧ (∫ q,f (P q)*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j:Fin n,c j*A j.castSucc q)+A (Fin.last n) q)*φ q) ∧ (∀ j:Fin n,(∫ q,A j.castSucc q*(fderiv ℝ φ q) (-c j,1)) = (∫ q,φ q ∂σ j)+∑ k:Fin n,(c k-c j)*(∫ q,φ q ∂ν j k)) ∧ (∫ q,A (Fin.last n) q*(fderiv ℝ φ q) (1,0)) = ∑ j:Fin n,∫ q,φ q ∂σ j) := by
  classical
  intro n hn c hc d hd f hf W hW P hP A hA hAbound g hg hconv
  have hP' : P = fun q => planeMap c q := by
    rw [hP]
    funext q
    exact (planeMap_eq c q).symm
  rcases hP' with rfl
  have hconv0 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      Tendsto (fun l => ∫ q in Q, |g l (planeMap c q) - f (planeMap c q)|) atTop (𝓝 0) :=
    fun Q hQ hQW => (hconv Q hQ hQW).1
  have hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0) :=
    fun Q hQ hQW => (hconv Q hQ hQW).2.1
  have hsign : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      ∀ᶠ l in atTop, ∀ q ∈ Q, ∀ α β : Fin (n + 1), α ≠ β →
        mixedDerivative (g l) α β (planeMap c q) ≤ 0 := by
    intro Q hQ hQW
    exact (hconv Q hQ hQW).2.2.mono (fun l hl q hq => (hl q hq).2)
  obtain ⟨τ, hτfinite, hτprefix⟩ := exists_cumulative_measures hc.monotone hW
    hA hAbound hg hconv1 hsign
  exact smooth_traces_of_prefix_measures (by omega) c hc hf hA hAbound hg
    hconv0 hconv1 τ hτfinite hτprefix
