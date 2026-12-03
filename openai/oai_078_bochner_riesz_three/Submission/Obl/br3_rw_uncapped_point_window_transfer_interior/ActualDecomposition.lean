/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ActualDecomposition.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.WindowDecomposition
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileLinearWindows

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (ExactProfile mesh mesh_pos mesh_mono log_mesh)

/-- The accepted regular-prefix lower bound in normalized occupied-count
coordinates. The fine-scale inequality controls the input loss by `eta*n`. -/
theorem gridLogProfile_coarse_prefix_lower {N n : ℕ} {ρ d η : ℝ} {P : Finset Plane}
    (hN : 0 < N) (hp : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N))
    (hne : P.Nonempty) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hscale : mesh N n ≤ ρ / 4) (hnc : Nonconcentrated ρ d (ρ ^ (-η)) P)
    {k : ℕ} (hk : k ≤ n) (hcoarse : ρ ≤ 2 * mesh N k) :
    d * k - (η * n + (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2)) ≤
      gridLogProfile N P k - gridLogProfile N P 0 := by
  let A : ℝ := (N : ℝ) * Real.log 2
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hmeshρ : mesh N n ≤ ρ := hscale.trans (by linarith only [hρ])
  have hlog := Real.log_le_log (mesh_pos N n) hmeshρ
  rw [log_mesh] at hlog
  have hprecision : Real.log (1 / ρ) ≤ A * n := by
    rw [one_div, Real.log_inv]
    dsimp [A]
    nlinarith only [hlog]
  have hηlog := mul_le_mul_of_nonneg_left hprecision hη
  have hprefix := hp.grid_log_prefix_lower hne hρ hρ1 hη hd hnc hk hcoarse
  have hC : ((d * Real.log 2 + Real.log 9) / A) * A = d * Real.log 2 + Real.log 9 := by
    field_simp
  rw [gridLogProfile_interval hp hne (Nat.zero_le _) hk, Nat.Ico_zero_eq_range]
  apply (le_div_iff₀ hA).mpr
  linear_combination hprefix + hηlog - hC

/-- Complete finite point-profile decomposition on any coarse horizon at most
three blocks before the frozen fine depth. All losses and length fractions
precede `N`; the coarse-horizon threshold alone depends on `N`. -/
theorem exists_actual_window_decomposition_fixed_length {c d εB : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2)
    (hεB : 0 < εB) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ εR ω : ℝ, 0 < εR → 0 < ω → ω ≤ 1 / 2 →
      ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, 0 < K ∧
      ∀ N : ℕ, 0 < N → ∃ h₀ : ℕ,
        ∀ n H : ℕ, h₀ ≤ H → 0 < H → H ≤ n → n ≤ H + 3 →
          ∀ (P : Finset Plane) (hp : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.Nonempty → mesh N n ≤ ρ / 4 → ρ ≤ mesh N H →
            Nonconcentrated ρ d (ρ ^ (-η)) P →
          ∃ o a b : ℕ, o ≤ a ∧ a < b ∧ b ≤ H ∧ (o : ℝ) ≤ ω * H ∧
            δ * H ≤ (b : ℝ) - a ∧ c ≤ chordSlope (gridLogProfile N P) a b ∧
            chordSlope (gridLogProfile N P) a b ≤ 2 ∧
            ChordControlled (gridLogProfile N P) εB a b ∧
            Nonempty (SuperlinearPartition (gridLogProfile N P) o a K c εR) ∧
            Nonempty (SuperlinearPartition (gridLogProfile N P) b H K c εR) := by
  obtain ⟨δ, hδ, hδ1, nSel, hfixed⟩ :=
    exists_window_decomposition_fixed_length (by norm_num : (0 : ℝ) < 2) hcd hd2 hεB
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro εR ω hεR hω hωhalf
  obtain ⟨η₀, hη₀, K, hK, hdecomp⟩ := hfixed εR ω hεR hω hωhalf
  let η : ℝ := η₀ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, K, hK, ?_⟩
  intro N hN
  let C : ℝ := (d * Real.log 2 + Real.log 9) / ((N : ℝ) * Real.log 2)
  obtain ⟨hBig, hhBig⟩ := exists_nat_gt (2 * (3 * η + C) / η₀)
  refine ⟨max nSel hBig, ?_⟩
  intro n H hlarge hH hHn hnH P hp ρ hρ hρ1 hne hscale hρH hnc
  have hconst : 3 * η + C ≤ η₀ * H / 2 := by
    have hh := (div_lt_iff₀ hη₀).mp
      (hhBig.trans_le (Nat.cast_le.mpr ((le_max_right nSel hBig).trans hlarge)))
    nlinarith only [hh]
  have hnH' : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hE : η * n + C ≤ η₀ * H := by
    have hh := mul_le_mul_of_nonneg_left hnH' hη.le
    dsimp [η] at hh hconst ⊢
    linarith only [hh, hconst]
  apply hdecomp H ((le_max_left _ _).trans hlarge) hH (gridLogProfile N P) (η * n + C)
  · exact fun i j hij hjH => gridLogProfile_lipschitz hN hp hne i j hij (hjH.trans hHn)
  · intro j hjH
    have hcoarse : ρ ≤ 2 * mesh N j := by
      have hh := hρH.trans (mesh_mono N hjH)
      linarith only [hh, mesh_pos N j]
    exact gridLogProfile_coarse_prefix_lower hN hp hne hρ hρ1 hη.le (hc.trans hcd.le)
      hscale hnc (hjH.trans hHn) hcoarse
  · exact hE

/-- Specialization when the complement and origin losses are already fixed. -/
theorem exists_actual_window_decomposition {c d εB εR ω : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2)
    (hεB : 0 < εB) (hεR : 0 < εR) (hω : 0 < ω) (hωhalf : ω ≤ 1 / 2) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ K : ℕ, 0 < K ∧
      ∀ N : ℕ, 0 < N → ∃ h₀ : ℕ,
        ∀ n H : ℕ, h₀ ≤ H → 0 < H → H ≤ n → n ≤ H + 3 →
          ∀ (P : Finset Plane) (hp : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.Nonempty → mesh N n ≤ ρ / 4 → ρ ≤ mesh N H →
            Nonconcentrated ρ d (ρ ^ (-η)) P →
          ∃ o a b : ℕ, o ≤ a ∧ a < b ∧ b ≤ H ∧ (o : ℝ) ≤ ω * H ∧
            δ * H ≤ (b : ℝ) - a ∧ c ≤ chordSlope (gridLogProfile N P) a b ∧
            chordSlope (gridLogProfile N P) a b ≤ 2 ∧
            ChordControlled (gridLogProfile N P) εB a b ∧
            Nonempty (SuperlinearPartition (gridLogProfile N P) o a K c εR) ∧
            Nonempty (SuperlinearPartition (gridLogProfile N P) b H K c εR) := by
  obtain ⟨δ, hδ, hδ1, hfixed⟩ := exists_actual_window_decomposition_fixed_length hc hcd hd2 hεB
  obtain ⟨η, hη, K, hK, hdecomp⟩ := hfixed εR ω hεR hω hωhalf
  exact ⟨η, δ, hη, hδ, hδ1, K, hK, hdecomp⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
