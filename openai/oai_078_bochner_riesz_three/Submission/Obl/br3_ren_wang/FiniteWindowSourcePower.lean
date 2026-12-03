import Submission.Obl.br3_ren_wang.WindowSourcePower

/-! Uniform actual chain realization over a fixed finite pencil catalog. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

private theorem common_positive_lower_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  classical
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

/-- A SINGLE source tolerance and SINGLE cutoff/coefficient for each N
work for every independently certified middle pencil in a fixed finite
catalog, even when that pencil and both windows follow the source.
The two outer scalar costs may remain raw soft costs. -/
theorem uniform_finite_full_chain_power_from_cost {γ s t g : ℝ}
    (A : Finset ℝ) (hA : ∀ α ∈ A, 0 < α ∧ α ≤ 1)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ c : ℝ, 0 < Δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n H : ℕ, mesh N n ≤ ρ / 4 → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          ∀ α ∈ A, ∀ a b : ℕ, a ≤ b → b ≤ H →
            (∀ x ∈ P, ∀ j ≤ b - a,
              (((T x).image (blockGrid N 0)).card : ℝ) ≤
                ρ ^ (-η) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card) →
            (t + g) * ((N : ℝ) * Real.log 2) * H ≤
              WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
                WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) +
                WeightedChart.originalWindowProfile N P (s / 2 - γ) b (H - b) →
            c * ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let ι := {α : ℝ // α ∈ A}
  have hchoices (i : ι) := uniform_full_chain_power_from_cost hγ hs hs1 (hA i.1 i.2).1
    (hA i.1 i.2).2 hbase hend ht hg
  choose η hη hchoices using hchoices
  obtain ⟨η₀, hη₀, hη₀le⟩ := common_positive_lower_bound η hη
  refine ⟨η₀, hη₀, ?_⟩
  intro N hN
  have hNchoices (i : ι) := hchoices i N hN
  choose Δ c hΔ hc hNchoices using hNchoices
  obtain ⟨Δ₀, hΔ₀, hΔ₀le⟩ := common_positive_lower_bound Δ hΔ
  obtain ⟨c₀, hc₀, hc₀le⟩ := common_positive_lower_bound c hc
  refine ⟨Δ₀, c₀, hΔ₀, hc₀, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hHn hnH hρH d₀ P m T src α hα a b hab hbH hprefix hgain
  let i : ι := ⟨α, hα⟩
  have srci := src.mono_eta hρ hρ1.le (hη₀le i)
  have hprefixi : ∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η i) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    have hpow : ρ ^ (-η₀) ≤ ρ ^ (-η i) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hη₀le i])
    exact (hprefix x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (mesh_pos N j).le α)) (Nat.cast_nonneg _))
  have hhead := WeightedChart.originalWindowProfile_le_fullOriginalWindowProfile (γ := γ) hN P hs 0 a
  have htail := WeightedChart.originalWindowProfile_le_fullOriginalWindowProfile (γ := γ) hN P hs b (H - b)
  have hfullgain : (t + g) * ((N : ℝ) * Real.log 2) * H ≤
      WeightedChart.fullOriginalWindowProfile N P s γ 0 a +
        WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) +
        WeightedChart.fullOriginalWindowProfile N P s γ b (H - b) := by
    nlinarith only [hhead, htail, hgain]
  have hbound := hNchoices i ρ hρ (hρΔ.trans_le (hΔ₀le i)) hρ1 n H hscale hHn hnH hρH
    d₀ P m T srci a b hab hbH hprefixi hfullgain
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc₀le i)
    (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg _)).trans hbound

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
