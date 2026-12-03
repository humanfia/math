-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/CertifiedTubeScheme.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformTubeSchemes

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)

/-- Pure finite numerical S1 data. The two arrays are the original
relative point and pencil profiles in block units. Ordinary head/coarse
costs are full; the fine outer cost is raw central. Coarse cuts are
absolute original point levels. No geometric or counting premise occurs. -/
def CertifiedTubeScheme (ψ : ℝ → ℝ) (e s γ t : ℝ) (H : ℕ)
    (h f : ℕ → ℝ) : Prop :=
  ∃ (g α β : ℝ) (a k : ℕ), e ≤ g ∧ g ≤ α ∧ α ≤ 1 ∧ g ≤ β ∧ β ≤ 1 ∧
    a + k ≤ H ∧ g * H ≤ (H : ℝ) - a - k ∧
    (∀ j ≤ k, α * j ≤ f j + ψ g * H) ∧
    (∀ u : ℕ, k ≤ u → a + u ≤ H → β * (u - k : ℕ) ≤ f u - f k + ψ g * H) ∧
    ∀ oP oQ u v p q r z : ℕ,
      oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
      a + u ≤ p → p ≤ q → q ≤ a + u + k →
      a + v ≤ r → r ≤ z → z ≤ a + v + k →
      (t + g) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z

/-- A certified finite S1 scheme on the literal ORIGINAL arrays gives
an actual power gain. One positive monotone allowance is chosen before
the compactness gain floor; source tolerance and output gain precede N.
Only a cutoff and positive coefficient follow N. -/
theorem uniform_certified_tube_scheme_power {γ s t : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (ht : 0 ≤ t) :
    ∃ ψ : ℝ → ℝ, (∀ g, 0 < ψ g) ∧
      (∀ e g : ℝ, 0 < e → e ≤ g → ψ e ≤ ψ g) ∧
      ∀ e : ℝ, 0 < e → ∃ η eGain : ℝ, 0 < η ∧ 0 < eGain ∧
      ∀ N : ℕ, 0 < N → ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ x₀ ∈ P,
      CertifiedTubeScheme ψ e s γ t H
        (fun j => gridLogProfile N P j - gridLogProfile N P 0)
        (fun j => gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0) →
      c * ρ ^ (-(t + eGain)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨ψ, hψ, hmono, hfamily⟩ := uniform_certified_tube_schemes hγ hs hs1 hbase hend ht
  refine ⟨ψ, hψ, hmono, ?_⟩
  intro e he
  obtain ⟨η, eGain, hη, hGain, hfamily⟩ := hfamily e he
  refine ⟨η, eGain, hη, hGain, ?_⟩
  intro N hN
  obtain ⟨Δ, c, hΔ, hc, hcount⟩ := hfamily N hN
  refine ⟨Δ, c, hΔ, hc, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src x₀ hx₀ hscheme
  obtain ⟨g, α, β, a, k, heg, hgα, hα1, hgβ, hβ1, hfit, hlength, hcoarse, htail, hgain⟩ := hscheme
  have htail' : ∀ u : ℕ, k ≤ u → a + u ≤ H →
      β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + ψ g * H := by
    intro u hku huH
    have hh := htail u hku huH
    linarith only [hh]
  exact hcount ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src
    g α β heg hgα hα1 hgβ hβ1 a k hfit hlength x₀ hx₀ hcoarse htail'
    (fun j => gridLogProfile N P j - gridLogProfile N P 0)
    (Real.log (((P.image (blockGrid N 0)).card : ℝ)))
    (fun j _ => relative_grid_profile_log_match hN P j) hgain

end Submission.Obl.br3_ren_wang.WeightedChart
