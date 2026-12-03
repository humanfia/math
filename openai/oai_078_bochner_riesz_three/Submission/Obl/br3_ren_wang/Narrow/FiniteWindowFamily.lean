-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/FiniteWindowFamily.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/FiniteWindowFamily.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.UniformOrdinaryInformation
import Submission.Obl.br3_ren_wang.Narrow.GlobalRates
import Submission.Obl.br3_ren_wang.Narrow.Tolerances

/-!
Common pre-block-size tolerances for a finite grid of BOTH point and
pencil dimensions. The selected dimensions may then vary with the
original source, without choosing any new tolerance after `N`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI

/-- Strengthening the original source tolerance and reducing its scale
threshold preserve a window-information estimate. -/
theorem WindowInformationAt.mono {σ v r ℓ ε η η' D D' : ℝ} {N : ℕ}
    (h : WindowInformationAt σ v r ℓ ε η N D) (hη : η' ≤ η) (hD : D' ≤ D) :
    WindowInformationAt σ v r ℓ ε η' N D' := by
  intro ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T hs hs1
    hsource hlower hprefix hΩ
  apply h ρ hρ (hρD.trans_le hD) hρ1 n a b hab hb hscale hρmesh hwindow
    s d P m T hs hs1 (hsource.mono_eta hρ hρ1.le hη) hlower
  · intro x hx j hj
    exact (hprefix x hx j hj).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
          (Real.rpow_nonneg (mesh_pos N j).le _)) (Nat.cast_nonneg _))

/-- A finite family of separately uniform estimates has common input
tolerance before `N` and a common threshold after `N`. -/
theorem finite_common_window_information (K : ℕ) (σ v r : ℕ → ℝ) (ℓ ε : ℝ)
    (havailable : ∀ i < K, ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ WindowInformationAt (σ i) (v i) (r i) ℓ ε η N D) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, WindowInformationAt (σ i) (v i) (r i) ℓ ε η N D := by
  induction K with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ => ⟨1, zero_lt_one, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
  | succ K ih =>
    obtain ⟨η₀, hη₀, h₀⟩ := ih (fun i hi => havailable i (by omega))
    obtain ⟨η₁, hη₁, h₁⟩ := havailable K (Nat.lt_succ_self K)
    refine ⟨min η₀ η₁, lt_min hη₀ hη₁, ?_⟩
    intro N hN
    obtain ⟨D₀, hD₀, hw₀⟩ := h₀ N hN
    obtain ⟨D₁, hD₁, hw₁⟩ := h₁ N hN
    refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (hw₀ i hi).mono (min_le_left _ _) (min_le_left _ _)
    · exact hw₁.mono (min_le_right _ _) (min_le_right _ _)

/-- Common ordinary-window information for any finite grid of supplied
rates, with both dimension parameters varying on that grid. -/
theorem uniform_finite_window_rates (K : ℕ) (σ v r : ℕ → ℝ)
    (hσ : ∀ i < K, 0 ≤ σ i) (hσ1 : ∀ i < K, σ i ≤ 1)
    (hv : ∀ i < K, 0 ≤ v i) (hv2 : ∀ i < K, v i ≤ 2)
    (hr : ∀ i < K, 0 ≤ r i) (hr2 : ∀ i < K, r i ≤ 2)
    (hR : ∀ i < K, RFrozen (σ i) (v i) (r i))
    {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, WindowInformationAt (σ i) (v i) (r i) ℓ ε η N D := by
  apply finite_common_window_information
  intro i hi
  exact uniform_window_information_of_rate (hσ i hi) (hσ1 i hi) (hv i hi)
    (hv2 i hi) (hr i hi) (hr2 i hi) (hR i hi) hℓ hε

/-- The global baseline supplies a finite two-dimension grid, including
its explicit zero-pencil boundary. -/
theorem uniform_finite_global_windows {γ ℓ ε : ℝ} (hγ : 0 < γ)
    (hR : GlobalRate γ) (hend : EndpointFamily)
    (K : ℕ) (σ v : ℕ → ℝ)
    (hσ : ∀ i < K, 0 ≤ σ i) (hσ1 : ∀ i < K, σ i < 1)
    (hv : ∀ i < K, 0 ≤ v i) (hv2 : ∀ i < K, v i ≤ 2)
    (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, WindowInformationAt (σ i) (v i)
        (availableWindowRate γ (σ i) (v i)) ℓ ε η N D := by
  exact uniform_finite_window_rates K σ v (fun i => availableWindowRate γ (σ i) (v i))
    hσ (fun i hi => (hσ1 i hi).le) hv hv2
    (fun i _ => availableWindowRate_nonneg γ (σ i) (v i))
    (fun i _ => (availableWindowRate_le_one γ (σ i) (v i)).trans (by norm_num))
    (fun i hi => global_available_window_rate hγ hR hend (hσ i hi) (hσ1 i hi) (hv i hi)) hℓ hε

end Submission.Obl.br3_ren_wang.Narrow
