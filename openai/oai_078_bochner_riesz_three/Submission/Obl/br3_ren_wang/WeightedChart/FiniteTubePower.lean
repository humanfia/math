-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FiniteTubePower.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.IntegerTubePower

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open scoped Classical

-- Adapted from this LOT tree, o005/x0114, commit 9100ca9f,
-- FiniteWindowSourcePower.lean, private common_positive_lower_bound.
private theorem common_positive_lower_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  let S := insert 1 (univ.image f)
  have hS : S.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have hm := S.min'_mem hS
    rcases mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · obtain ⟨i, _hi, heq⟩ := mem_image.mp h
      rw [← heq]
      exact hf i
  · intro i
    exact S.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

/-- One source allowance before N and one cutoff after N work for
every pair of independently certified pencils in two fixed finite
catalogs. The source and both additive certificate defects use this
same allowance. The power coefficient is common to all pairs. -/
theorem uniform_finite_tube_power_from_integer_cost {γ s t g : ℝ}
    (A B : Finset ℝ) (hA : ∀ α ∈ A, 0 < α ∧ α ≤ 1) (hB : ∀ β ∈ B, 0 < β ∧ β ≤ 1)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ α ∈ A, ∀ β ∈ B, ∀ a k : ℕ, a + k ≤ H → g * H ≤ (H : ℝ) - a - k →
      ∀ x₀ ∈ P,
      (∀ j ≤ k, α * j ≤ gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η * H) →
      (∀ u : ℕ, k ≤ u → a + u ≤ H →
        β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η * H) →
      ∀ (h : ℕ → ℝ) (C : ℝ),
      (∀ j ≤ H, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        (t + g) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z) →
      Real.exp (-3 * (t + g) * ((N : ℝ) * Real.log 2)) *
        ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let ι := {α : ℝ // α ∈ A} × {β : ℝ // β ∈ B}
  have hchoices (i : ι) := uniform_tube_power_from_integer_cost hγ hs hs1
    (hA i.1.1 i.1.2).1 (hA i.1.1 i.1.2).2
    (hB i.2.1 i.2.2).1 (hB i.2.1 i.2.2).2 hbase hend ht hg
  choose η hη hchoices using hchoices
  obtain ⟨η₀, hη₀, hη₀le⟩ := common_positive_lower_bound η hη
  refine ⟨η₀, hη₀, ?_⟩
  intro N hN
  have hNchoices (i : ι) := hchoices i N hN
  choose Δ hΔ hNchoices using hNchoices
  obtain ⟨Δ₀, hΔ₀, hΔ₀le⟩ := common_positive_lower_bound Δ hΔ
  refine ⟨Δ₀, hΔ₀, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src
    α hα β hβ a k hfit hlength x₀ hx₀ hcoarse htail h C hmatch hgain
  let i : ι := (⟨α, hα⟩, ⟨β, hβ⟩)
  have hdefect := mul_le_mul_of_nonneg_right (hη₀le i) (Nat.cast_nonneg H)
  have hcoarsei : ∀ j ≤ k, α * j ≤
      gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η i * H := by
    intro j hj
    linarith only [hcoarse j hj, hdefect]
  have htaili : ∀ u : ℕ, k ≤ u → a + u ≤ H →
      β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η i * H := by
    intro u hku huH
    linarith only [htail u hku huH, hdefect]
  exact hNchoices i ρ hρ (hρΔ.trans_le (hΔ₀le i)) hρ1 n H hscale hH hHn hnH hρH
    d P m T hd (src.mono_eta hρ hρ1.le (hη₀le i)) a k hfit hlength x₀ hx₀
    hcoarsei htaili h C hmatch hgain

end Submission.Obl.br3_ren_wang.WeightedChart
