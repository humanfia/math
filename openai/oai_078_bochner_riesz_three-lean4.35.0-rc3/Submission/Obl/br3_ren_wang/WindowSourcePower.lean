import Submission.Obl.br3_ren_wang.SoftControlledWindowCount
import Submission.Obl.br3_ren_wang.FullWindowChainCount
import Submission.Obl.br3_ren_wang.WindowPowerConversion

/-! Actual power realization of the two S2 middle-window choices. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

private theorem original_union_pos {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hP : P.Nonempty) (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) :
    0 < ((P.biUnion T).card : ℝ) := by
  obtain ⟨x, hx⟩ := hP
  have hh := card_le_card (subset_biUnion_of_mem T hx)
  rw [hT x hx] at hh
  exact Nat.cast_pos.mpr (hm.trans_le hh)

/-- A resolved finite B-window scalar cost gain gives an actual power
bound on the original union. The geometry allowance is fixed before the
requested gain; its source tolerance is fixed before N. -/
theorem uniform_B_window_power_from_cost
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
    ∃ ε : ℝ, 0 < ε ∧ ∀ t g : ℝ, 0 ≤ t → 0 < g →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          ∀ a b : ℕ, a < b → b ≤ H → g * H ≤ (b : ℝ) - a →
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            (t + g) * ((N : ℝ) * Real.log 2) * H ≤
              WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
                rate (chordSlope (gridLogProfile N P) a b) *
                  (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
                WeightedChart.originalWindowProfile N P (s / 2 - γ) b (H - b) →
            c * ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨ε, hε, hfamily⟩ := uniform_controlled_B_window_count rate hγ hs hs1 hbase hend
    hlo hhi hψ hηB hDB hcB hrate0 hrate2 hB
  refine ⟨ε, hε, ?_⟩
  intro t g ht hg
  obtain ⟨η, hη, hfamily⟩ := hfamily (g / 2) (g / 4) (by positivity) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hcount⟩ := hfamily N hN
  refine ⟨Δ, Real.exp (-3 * (t + g) * ((N : ℝ) * Real.log 2)), hΔ, Real.exp_pos _, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d₀ P m T src a b hab hbH hlength hchord hv hgain
  have hscaleρ : mesh N n ≤ ρ := hscale.trans (by linarith only [hρ])
  have hlong := wmesh_le_rpow_of_reserved_length hρ hg.le hH hnH hscaleρ
    (by simpa only [Nat.cast_sub hab.le] using hlength : g * H ≤ (b - a : ℕ))
  have hlog := hcount ρ hρ hρΔ hρ1 n hscale d₀ P m T src a b H hab hbH hHn hρH hlong hchord hv
  have hm := src.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  have hbound := power_bound_of_profile_gain_and_log_error hρ (Nat.cast_pos.mpr hm)
    (original_union_pos src.cfg.1 hm hT) (show 0 ≤ g / 4 by positivity)
    (show 0 ≤ t + g - g / 4 by linarith only [ht, hg]) hscaleρ hnH hgain (by simpa only [add_assoc] using hlog)
  have heq : t + g - g / 4 = t + 3 * g / 4 := by ring
  simpa only [heq] using hbound

/-- The S2 full-rate middle also gives an actual original power gain.
The scalar input is a pure finite cost inequality, never information or
an additional incidence estimate. -/
theorem uniform_full_chain_power_from_cost {γ s α t g : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n H : ℕ, mesh N n ≤ ρ / 4 → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          ∀ a b : ℕ, a ≤ b → b ≤ H →
            (∀ x ∈ P, ∀ j ≤ b - a,
              (((T x).image (blockGrid N 0)).card : ℝ) ≤
                ρ ^ (-η) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card) →
            (t + g) * ((N : ℝ) * Real.log 2) * H ≤
              WeightedChart.fullOriginalWindowProfile N P s γ 0 a +
                WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) +
                WeightedChart.fullOriginalWindowProfile N P s γ b (H - b) →
            c * ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨η, hη, hfamily⟩ := uniform_full_window_chain_count hγ hs hs1 hα hα1 hbase hend
    (show 0 < g / 4 by positivity)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hcount⟩ := hfamily N hN
  refine ⟨Δ, Real.exp (-3 * (t + g) * ((N : ℝ) * Real.log 2)), hΔ, Real.exp_pos _, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hHn hnH hρH d₀ P m T src a b hab hbH hprefix hgain
  have hlog := hcount ρ hρ hρΔ hρ1 n hscale d₀ P m T src a b H hab hbH hHn hρH hprefix
  have hm := src.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  have hbound := power_bound_of_profile_gain_and_log_error hρ (Nat.cast_pos.mpr hm)
    (original_union_pos src.cfg.1 hm hT) (show 0 ≤ g / 4 by positivity)
    (show 0 ≤ t + g - g / 4 by linarith only [ht, hg])
    (hscale.trans (by linarith only [hρ])) hnH hgain (by simpa only [add_assoc] using hlog)
  have heq : t + g - g / 4 = t + 3 * g / 4 := by ring
  simpa only [heq] using hbound

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
