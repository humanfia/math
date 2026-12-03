import Submission.Obl.br3_ren_wang.WeightedChart.CanonicalProfileInformation

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI
open scoped Classical

/-- Exact geometric pair transport preserves information with the
NATIVE terminal point-grid prefix, on canonical ORIGINAL labels. -/
theorem chart_prefix_information_eq_of_uniform_pair_law
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) (pt ln : Ω → Plane)
    {Q : Finset Plane} {m : ℕ} {W : Plane → Finset Plane} [Nonempty (IΩ Q W)]
    (hQ : Q.Nonempty) (hm : 0 < m) (hcard : ∀ y ∈ Q, (W y).card = m)
    (hpair : ∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) (J t : ℕ) :
    mutualInformation (tableMeasure q) (lab (fun ω => blockGrid J t (pt ω))) (lab ln) =
      mutualInformation (incLaw Q W m) (lineLab Q W) (cLab J t Q W) := by
  have hbase : ∀ yl : Plane × Plane,
      fiberMass q (fun ω => (pt ω, ln ω)) yl =
        fiberMass (fun _ : IΩ Q W => unif Q m) (fun ω => (ω.1.1, ω.1.2)) yl := by
    intro yl
    rw [hpair yl.1 yl.2, incidence_pair_key_law]
  have h := mutualInformation_lab_congr_of_joint_law q (fun _ : IΩ Q W => unif Q m)
    hq (fun _ => (unif_pos hQ hm).le) hq1 (sum_unif hQ hm hcard)
    (fun ω => blockGrid J t (pt ω)) ln (fun ω => blockGrid J t ω.1.1) (fun ω => ω.1.2) (by
      intro c
      have hh := key_expectation_congr q (fun _ : IΩ Q W => unif Q m)
        (fun ω => (pt ω, ln ω)) (fun ω => (ω.1.1, ω.1.2)) hbase
        (fun yl => if (blockGrid J t yl.1, yl.2) = c then (1 : ℝ) else 0)
      unfold fiberMass
      convert hh using 1 <;> apply sum_congr rfl <;> intro ω hω <;> split_ifs <;> simp)
  change mutualInformation (tableMeasure q) (lab (fun ω => blockGrid J t (pt ω))) (lab ln) =
    mutualInformation (incLaw Q W m) (cLab J t Q W) (lineLab Q W) at h
  apply h.trans
  unfold mutualInformation
  rw [entropy_swap (incLaw Q W m) Measurable.of_discrete Measurable.of_discrete]
  ring

/-- The complete inherited fullPhi is already information of the NATIVE
terminal point prefix, rather than the full chart point. This permits
bounded original-grid recovery and appending an independent original tail. -/
theorem uniform_canonical_inherited_prefix_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (k : ℕ), k ≤ n → ρ ≤ mesh N k →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∀ (H : ℕ → ℝ) (I E : ℝ),
      (∀ j ≤ k, H j - I - E ≤ Real.log ((P.image (blockGrid N j)).card : ℝ)) →
      ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
        (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) → ∀ pt ln : Ω → Plane,
      (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
        if y ∈ P ∧ l ∈ T y then 1 / ((m : ℝ) * P.card) else 0) →
      inheritedWindowProfile N H (s / 2 - γ) 0 k - I - E - Real.log 16 -
          ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q) (lab (fun ω => blockGrid N k (pt ω))) (lab ln) := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ :=
    uniform_original_head_information hγ hs hs1 hbase hend hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ k hk hρk hprefix
    H I E hlower Ω _ _ _ _ q hq hq1 pt ln hpush
  haveI := hΩ
  have hdom : ∀ ω : IΩ P T, unif P m ≤ ρ ^ (-ζ) * unif P m := by
    intro ω
    have hp : (1 : ℝ) ≤ ρ ^ (-ζ) := by
      have hh : ρ ^ (0 : ℝ) ≤ ρ ^ (-ζ) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hζ])
      simpa only [Real.rpow_zero] using hh
    exact le_mul_of_one_le_left (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le hp
  have hcard := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  have hnative := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
    (fun _ => unif P m) (fun _ => (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le)
    (sum_unif src.cfg.1 src.cfg.2.2.2.2.1 hcard) hdom k hk hρk hprefix
  have hcost := inherited_chart_profile_le_original hN P src.cfg.1 src.cfg.2.1
    H (s / 2 - γ) I E hlower
  rw [chart_prefix_information_eq_of_uniform_pair_law q hq hq1 pt ln src.cfg.1
    src.cfg.2.2.2.2.1 hcard hpush N k]
  change originalWindowProfile N P (s / 2 - γ) 0 k - ε * Real.log (1 / ρ) ≤
    mutualInformation (incLaw P T m) (lineLab P T) (cLab N k P T) at hnative
  linarith only [hnative, hcost]

end Submission.Obl.br3_ren_wang.WeightedChart
