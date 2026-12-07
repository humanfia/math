import Submission.Obl.br3_ren_wang.ChainCatalogPower
import Submission.Obl.br3_ren_wang.BoundedControlledSoftGain

/-! Closed actual realization of the ordinary-chain catalog under the soft baseline. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The accepted prepared dual core and the old soft baseline supply
all analytic estimates for BOTH S2 choices. No B-family, information,
count or window-geometry premise remains. -/
theorem uniform_soft_chain_catalog_power {γ s lo hi : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) :
    ∃ eB ε : ℝ, 0 < eB ∧ eB ≤ 1 / 4 ∧ 0 < ε ∧
      ∀ A : Finset ℝ, (∀ α ∈ A, 0 < α ∧ α ≤ 1) →
      ∀ t g : ℝ, 0 ≤ t → 0 < g →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          (FullChainCostCertificate A ρ η s γ t g N H P T ∨
            BChainCostCertificate (fun v => (v + s) / 2 - γ + eB) ε lo hi s γ t g N H P) →
          c * ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨eB, ψ, ηB, DB, cB, heB, heB4, hψ, hηB, hDB, hcB, hB⟩ :=
    SoftProfiles.uniform_binary_controlled_soft_gain_bounded hγ hbase hs hs1 hγs hlo hlohi hhi
  let rate := fun v : ℝ => (v + s) / 2 - γ + eB
  have hrate0 : ∀ v ∈ Set.Icc lo hi, 0 ≤ rate v := by
    intro v hv
    dsimp only [rate]
    linarith only [hv.1, hlo, hs, heB]
  have hrate2 : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2 := by
    intro v hv
    dsimp only [rate]
    linarith only [hv.2, hhi, hγ, heB4]
  have hglobal : Supercritical.GlobalRate γ := hbase
  have hend : EndpointFamily := fun u hu hu1 =>
    frozenR_iff_incidenceBound.mpr (SharpInputs.critical_incidence hu hu1)
  obtain ⟨ε, hε, hpower⟩ := uniform_chain_catalog_power rate hγ hs hs1 hglobal hend
    (by linarith only [hlo, hs, hγ]) (by linarith only [hhi, hs]) hψ hηB hDB hcB hrate0 hrate2 hB
  exact ⟨eB, ε, heB, heB4, hε, hpower⟩

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
