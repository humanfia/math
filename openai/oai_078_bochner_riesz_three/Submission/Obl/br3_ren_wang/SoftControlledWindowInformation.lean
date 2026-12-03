import Submission.Obl.br3_ren_wang.ControlledWindowInformation
import Submission.Obl.br3_ren_wang.BinaryControlledSoftGain

/-! The actual B gain, localized to a whole controlled point window. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI
open scoped Classical

/-- The actual prepared dual gain supplies the B-window improvement.
Both its gain and its chord allowance precede the selected window
length, original block length, source and chord dimension. -/
theorem uniform_soft_B_window_information {γ s lo hi : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) :
    ∃ e ε : ℝ, 0 < e ∧ 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Cfg ρ η s d₀ P m T →
          ∀ hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            ∀ (_ : Nonempty (IΩ P T)),
              (((chordSlope (gridLogProfile N P) a b + s) / 2 - γ) + e) *
                Real.log (1 / wmesh N a b) - 1 ≤
                information (incLaw P T m) (gLab N a b P T)
                  (cLab N b P T) (cLab N a P T) := by
  obtain ⟨eB, ψ, ηB, DB, cB, heB, hψ, hηB, hDB, hcB, hB⟩ :=
    SoftProfiles.uniform_binary_controlled_soft_gain hγ hbase hs hs1 hγs hlo hlohi hhi
  let e₀ := min eB (1 / 4)
  have he₀ : 0 < e₀ := lt_min heB (by norm_num)
  have he₀B : e₀ ≤ eB := min_le_left _ _
  have he₀4 : e₀ ≤ 1 / 4 := min_le_right _ _
  let rate := fun v : ℝ => (v + s) / 2 - γ + e₀
  have hrate : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2 := by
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
  obtain ⟨ε, hε, hinfo⟩ := uniform_window_information_of_controlled_bound
    (εI := e₀ / 2) rate hs.le hs1.le (by linarith only [hlo, hγ, hs])
      (by linarith only [hhi, hs]) hψ hηB hDB hcB (by positivity) hrate hB'
  refine ⟨e₀ / 2, ε, by positivity, hε, ?_⟩
  intro ℓ hℓ
  obtain ⟨η, hη, hinfo⟩ := hinfo ℓ hℓ
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hinfo⟩ := hinfo N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n R a b hab hbn hρb hwindow d₀ P m T cfg hp hchord hv hΩ
  have hh := hinfo ρ hρ hρΔ hρ1 n R a b hab hbn hρb hwindow d₀ P m T cfg hp hchord hv hΩ
  dsimp only [rate] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
