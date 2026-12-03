import Submission.Obl.br3_ren_wang.ControlledWindowCount
import Submission.Obl.br3_ren_wang.BinaryControlledSoftGain

/-! The prepared dual core gives an actual B middle-window union count. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- All geometric, profile and information inputs of the B branch are
constructed from the actual exactly regular source. The soft baseline
is the only remaining analytic premise. -/
theorem uniform_soft_B_window_count {γ s lo hi : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) :
    ∃ e ε : ℝ, 0 < e ∧ 0 < ε ∧ ∀ ℓ E : ℝ, 0 < ℓ → 0 < E →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n : ℕ, mesh N n ≤ ρ / 4 →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          ∀ a b r : ℕ, a < b → b ≤ r → r ≤ n → ρ ≤ mesh N r → wmesh N a b ≤ ρ ^ ℓ →
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            Real.log (m : ℝ) + WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
              (((chordSlope (gridLogProfile N P) a b + s) / 2 - γ) + e) *
                (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
              WeightedChart.originalWindowProfile N P (s / 2 - γ) b (r - b) - E * Real.log (1 / ρ) ≤
                Real.log ((P.biUnion T).card : ℝ) := by
  obtain ⟨eB, ψ, ηB, DB, cB, heB, hψ, hηB, hDB, hcB, hB⟩ :=
    SoftProfiles.uniform_binary_controlled_soft_gain hγ hbase hs hs1 hγs hlo hlohi hhi
  let e₀ := min eB (1 / 4)
  have he₀ : 0 < e₀ := lt_min heB (by norm_num)
  have he₀B : e₀ ≤ eB := min_le_left _ _
  have he₀4 : e₀ ≤ 1 / 4 := min_le_right _ _
  let rate := fun v : ℝ => (v + s) / 2 - γ + e₀
  have hrate0 : ∀ v ∈ Set.Icc lo hi, 0 ≤ rate v := by
    intro v hv
    dsimp only [rate]
    linarith only [hv.1, hlo, hs, he₀]
  have hrate2 : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2 := by
    intro v hv
    dsimp only [rate]
    linarith only [hv.2, hhi, hγ, he₀4]
  have hB' : ∀ v ∈ Set.Icc lo hi, ∀ δ : ℝ, 0 < δ → δ < DB → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s v P m T → BinaryPrefixes δ ψ v P →
        cB * δ ^ (-rate v) * m ≤ ((P.biUnion T).card : ℝ) := by
    intro v hv δ hδ hδD hδ1 P m T cfg hprefix
    have hh := hB v hv δ hδ hδD hδ1 P m T cfg hprefix
    have hexp : δ ^ (-rate v) ≤ δ ^ (-(((v + s) / 2 - γ) + eB)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by dsimp only [rate]; linarith only [he₀B])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hcB.le)
      (Nat.cast_nonneg _)).trans hh
  have hglobal : Supercritical.GlobalRate γ := hbase
  have hend : EndpointFamily := fun u hu hu1 =>
    frozenR_iff_incidenceBound.mpr (SharpInputs.critical_incidence hu hu1)
  obtain ⟨ε, hε, hcount⟩ := uniform_controlled_B_window_count rate hγ hs hs1 hglobal hend
    (by linarith only [hlo, hγ, hs]) (by linarith only [hhi, hs])
    hψ hηB hDB hcB hrate0 hrate2 hB'
  exact ⟨e₀, ε, he₀, hε, hcount⟩

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
