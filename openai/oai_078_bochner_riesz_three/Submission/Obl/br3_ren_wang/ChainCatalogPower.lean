import Submission.Obl.br3_ren_wang.FiniteWindowSourcePower

/-! A single actual power realization for the two S2 scheme choices. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

/-- The finite pure-cost certificate for an independently certified
full-rate middle pencil, with soft exterior costs. -/
def FullChainCostCertificate (A : Finset ℝ) (ρ η s γ t g : ℝ) (N H : ℕ)
    (P : Finset Plane) (T : Plane → Finset Plane) : Prop :=
  ∃ α ∈ A, ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
    (∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card) ∧
    (t + g) * ((N : ℝ) * Real.log 2) * H ≤
      WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
        WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) +
        WeightedChart.originalWindowProfile N P (s / 2 - γ) b (H - b)

/-- The finite pure-cost certificate for a controlled B middle window,
using its actual original chord dimension and its whole chord control. -/
def BChainCostCertificate (rate : ℝ → ℝ) (ε lo hi s γ t g : ℝ) (N H : ℕ)
    (P : Finset Plane) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ H ∧ g * H ≤ (b : ℝ) - a ∧
    ChordControlled (gridLogProfile N P) ε a b ∧
    chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi ∧
    (t + g) * ((N : ℝ) * Real.log 2) * H ≤
      WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
        rate (chordSlope (gridLogProfile N P) a b) *
          (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
        WeightedChart.originalWindowProfile N P (s / 2 - γ) b (H - b)

/-- One concrete actual power estimate realizes EITHER finite S2 scheme.
The B chord allowance precedes the finite catalog, target and gain. One
source tolerance and one pair of constants after N work for both choices
and for every source-selected catalog exponent and window. -/
theorem uniform_chain_catalog_power
    {γ s lo hi ψ ηB DB cB : ℝ} (rate : ℝ → ℝ)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 2)
    (hψ : 0 < ψ) (hηB : 0 < ηB) (hDB : 0 < DB) (hcB : 0 < cB)
    (hrate0 : ∀ v ∈ Set.Icc lo hi, 0 ≤ rate v)
    (hrate2 : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2)
    (hB : ∀ v ∈ Set.Icc lo hi, ∀ δ : ℝ, 0 < δ → δ < DB → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s v P m T → BinaryPrefixes δ ψ v P →
        cB * δ ^ (-rate v) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset ℝ, (∀ α ∈ A, 0 < α ∧ α ≤ 1) →
      ∀ t g : ℝ, 0 ≤ t → 0 < g →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          (FullChainCostCertificate A ρ η s γ t g N H P T ∨
            BChainCostCertificate rate ε lo hi s γ t g N H P) →
          c * ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨ε, hε, hBfamily⟩ := uniform_B_window_power_from_cost rate hγ hs hs1 hbase hend
    hlo hhi hψ hηB hDB hcB hrate0 hrate2 hB
  refine ⟨ε, hε, ?_⟩
  intro A hA t g ht hg
  obtain ⟨ηB₀, hηB₀, hBfamily⟩ := hBfamily t g ht hg
  obtain ⟨ηF, hηF, hFfamily⟩ := uniform_finite_full_chain_power_from_cost A hA
    hγ hs hs1 hbase hend ht hg
  let η := min ηB₀ ηF
  have hη : 0 < η := lt_min hηB₀ hηF
  have hηB₀' : η ≤ ηB₀ := min_le_left _ _
  have hηF' : η ≤ ηF := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨ΔB, cB₀, hΔB, hcB₀, hBcount⟩ := hBfamily N hN
  obtain ⟨ΔF, cF, hΔF, hcF, hFcount⟩ := hFfamily N hN
  refine ⟨min ΔB ΔF, min cB₀ cF, lt_min hΔB hΔF, lt_min hcB₀ hcF, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d₀ P m T src hcert
  rcases hcert with hfull | hcontrolled
  · obtain ⟨α, hα, a, b, hab, hbH, hprefix, hgain⟩ := hfull
    have hprefixF : ∀ x ∈ P, ∀ j ≤ b - a,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-ηF) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card := by
      intro x hx j hj
      have hpow : ρ ^ (-η) ≤ ρ ^ (-ηF) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηF'])
      exact (hprefix x hx j hj).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (mesh_pos N j).le α)) (Nat.cast_nonneg _))
    have hh := hFcount ρ hρ (hρΔ.trans_le (min_le_right _ _)) hρ1 n H hscale hHn hnH hρH
      d₀ P m T (src.mono_eta hρ hρ1.le hηF') α hα a b hab hbH hprefixF hgain
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right cB₀ cF)
      (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg _)).trans hh
  · obtain ⟨a, b, hab, hbH, hlength, hchord, hv, hgain⟩ := hcontrolled
    have hh := hBcount ρ hρ (hρΔ.trans_le (min_le_left _ _)) hρ1 n H hscale hH hHn hnH hρH
      d₀ P m T (src.mono_eta hρ hρ1.le hηB₀') a b hab hbH hlength hchord hv hgain
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left cB₀ cF)
      (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg _)).trans hh

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
