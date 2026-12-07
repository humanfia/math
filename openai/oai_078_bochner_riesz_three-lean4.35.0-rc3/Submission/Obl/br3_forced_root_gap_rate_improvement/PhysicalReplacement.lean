import Submission.Obl.br3_forced_root_gap_rate_improvement.ReplacementComparisons
import Submission.Obl.br3_forced_root_gap_rate_improvement.CoarseEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SmallGridEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

/-- The large literal isotropic replacement, with its observation-list
cost derived from actual packet separation on the current physical law. -/
theorem physical_coarse_lower_of_big_replacement
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) (hJ : 0 < B.J)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b η γ error : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hu : u = (S.HP - S.t) / 2)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j) (I : IsotropicMenu S u)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω)
    (hshape : ∀ ω, 0 < p.probability ω → (D (p.label ω)).b ≤ b + η ∧ (D (p.label ω)).a ≤ u)
    (hreplace : conditional (tableMeasure p.probability) p.site (fun ω => I.index (p.site ω)) -
      conditional (tableMeasure p.probability) p.site p.label +
      S.ℓ * (2 * u - p.meanWeight γ) ≤ 2 * error * S.ℓ) :
    ((1 + γ) * (u - b) - (1 + γ) * η - 2 * error - 3 * (S.t - r)) * S.ℓ -
        Real.log (bufferMultiplicity B C + 1) ≤
      conditional (tableMeasure p.probability) (fun ω => M.output (p.site ω)) p.label := by
  subst u
  have ho := p.observation_entropy_given_buffered_grid hS hJ
    (lt_of_lt_of_le zero_lt_one hC) hr hrt j M.output M.decode M.output_decode
  have h := p.coarse_lower_of_big_replacement (fun ω => M.output (p.site ω))
    hγ hγ1 (PacketSystem.logPrecision_pos hS) I hshape hreplace
  linarith

/-- The small literal isotropic replacement, with all reconstruction
costs derived from the actual buffered/base grids. Its third list is zero
because the physical coarse key is a function of the physical observation. -/
theorem physical_coarse_information_upper_of_small_replacement
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b η γ error : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hbu : b ≤ u)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b))
    (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O))) (I : IsotropicMenu S b)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω)
    (hshape : ∀ ω, 0 < p.probability ω → b ≤ (D (p.label ω)).b ∧
      (D (p.label ω)).b ≤ b + η ∧ (D (p.label ω)).a ≤ u)
    (hreplace : conditional (tableMeasure p.probability) p.site (fun ω => I.index (p.site ω)) -
      conditional (tableMeasure p.probability) p.site p.label +
      S.ℓ * (2 * b - p.meanWeight γ) ≤ 2 * error * S.ℓ) :
    information (tableMeasure p.probability) (fun ω => M.output (p.site ω)) p.label
        (fun ω => N.index (M.output (p.site ω))) ≤
      ((1 - γ) * (u - b) + (1 + γ) * η + 2 * error + 5 * (S.t - r)) * S.ℓ +
        Real.log 2 + 4 * Real.log (2048 * C + 5) + 4 * Real.log 11 := by
  have hsmall := p.small_isotropic_entropy_given_base hS hC hr hrt hbu M N Times I
  have hbase := p.base_grid_entropy_given_aperture hS hC hrt hbu M N
    (fun ω hω => (hshape ω hω).1)
  have hzero := conditional_function_of_observation (tableMeasure p.probability) p.site
    (fun ω => N.index (M.output (p.site ω))) M.output (measurable_of_finite _) (measurable_of_finite _)
  have h := p.coarse_information_upper_of_small_replacement (fun ω => M.output (p.site ω))
    (fun ω => N.index (M.output (p.site ω))) hγ hγ1 (PacketSystem.logPrecision_pos hS) I
    (fun ω hω => (hshape ω hω).2) hreplace
  rw [hzero] at h
  linarith

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
