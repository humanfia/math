/-
Adapted from: here:o063
Exact coarse-cell/time score splitting on the full current finite law.
Written in this workspace by x0237, using accepted finite entropy APIs.
-/

import Submission.Lib.BR3ApertureCoherence.CommonInformation
import Submission.Lib.BR3PacketCut.AlignmentEntropy

namespace Submission.Lib.BR3ApertureCoherence

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- The entropy of finite labels depends only on their almost-everywhere
recovery maps, allowing unused labels on a stochastic sample space. -/
theorem entropy_eq_of_ae_maps {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype X] [Fintype Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → Y)
    (hx : Measurable x) (hy : Measurable y) (f : X → Y) (g : Y → X)
    (hxy : y =ᵐ[μ] fun ω => f (x ω)) (hyx : x =ᵐ[μ] fun ω => g (y ω)) :
    entropy μ x = entropy μ y := by
  apply le_antisymm
  · rw [entropy_congr_ae μ hyx]
    exact entropy_comp_le μ hy g
  · rw [entropy_congr_ae μ hxy]
    exact entropy_comp_le μ hx f

/-- An almost-everywhere bijection of conditioning observations preserves
conditional entropy on the entire current law. -/
theorem conditional_congr_right_ae {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (f : Y → Z) (g : Z → Y)
    (hyz : z =ᵐ[μ] fun ω => f (y ω)) (hzy : y =ᵐ[μ] fun ω => g (z ω)) :
    conditional μ x y = conditional μ x z := by
  unfold conditional
  rw [entropy_eq_of_ae_maps μ (fun ω => (x ω, y ω)) (fun ω => (x ω, z ω))
    (hx.prodMk hy) (hx.prodMk hz) (fun p => (p.1, f p.2)) (fun p => (p.1, g p.2))
    (by filter_upwards [hyz] with ω hω; rw [hω])
    (by filter_upwards [hzy] with ω hω; rw [hω]),
    entropy_eq_of_ae_maps μ y z hy hz f g hyz hzy]

section Time

variable {Ω P F C J : Type*}
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace F]
  [MeasurableSpace C] [MeasurableSpace J]
  [Fintype P] [Fintype F] [Fintype C] [Fintype J]
  [MeasurableSingletonClass P] [MeasurableSingletonClass F]
  [MeasurableSingletonClass C] [MeasurableSingletonClass J]

/-- A coarse cell may contain arbitrary particle information at the coarse
time. Its exact time split only uses recovery on the current positive law. -/
theorem coarse_time_cell_entropy_split (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (fine : Ω → F) (coarse : Ω → C) (cell : Ω → J)
    (hT : Measurable T) (hfine : Measurable fine) (hcoarse : Measurable coarse) (hcell : Measurable cell)
    (coarsen : F → C) (recover : J → C) (makeCell : P × C → J)
    (hf : coarse =ᵐ[μ] fun ω => coarsen (fine ω))
    (hc : coarse =ᵐ[μ] fun ω => recover (cell ω))
    (hmake : cell =ᵐ[μ] fun ω => makeCell (T ω, coarse ω)) :
    conditional μ fine T = conditional μ coarse T +
      conditional μ fine (fun ω => (cell ω, T ω)) := by
  have hpair : conditional μ (fun ω => (fine ω, coarse ω)) T = conditional μ fine T := by
    apply le_antisymm
    · apply conditional_recover_le μ (fun ω => (fine ω, coarse ω)) fine T hfine hT
        (fun x => (x, coarsen x))
      filter_upwards [hf] with ω hω
      rw [hω]
    · exact conditional_recover_le μ fine (fun ω => (fine ω, coarse ω)) T
        (hfine.prodMk hcoarse) hT Prod.fst Filter.EventuallyEq.rfl
  have hcond := conditional_congr_right_ae μ fine
    (fun ω => (coarse ω, T ω)) (fun ω => (cell ω, T ω))
    hfine (hcoarse.prodMk hT) (hcell.prodMk hT)
    (fun p => (makeCell (p.2, p.1), p.2)) (fun p => (recover p.1, p.2))
    (by filter_upwards [hmake] with ω hω; rw [hω])
    (by filter_upwards [hc] with ω hω; rw [hω])
  have hh := conditional_chain μ hfine hcoarse hT
  rw [hpair, hcond] at hh
  exact hh

end Time

section Scores

variable {Ω P G J F C : Type*}
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace G] [MeasurableSpace J]
  [MeasurableSpace F] [MeasurableSpace C]
  [Fintype P] [Fintype G] [Fintype J] [Fintype F] [Fintype C]
  [MeasurableSingletonClass P] [MeasurableSingletonClass G] [MeasurableSingletonClass J]
  [MeasurableSingletonClass F] [MeasurableSingletonClass C]

omit [MeasurableSpace F] [MeasurableSpace C] [Fintype F] [Fintype C]
  [MeasurableSingletonClass F] [MeasurableSingletonClass C] in
/-- The two orders of revealing a coarse cell and endpoint observation
have exactly the same total particle information. -/
theorem mutual_information_two_orders (μ : Measure Ω) (T : Ω → P) (obs : Ω → G) (cell : Ω → J)
    (hT : Measurable T) (hobs : Measurable obs) (hcell : Measurable cell) :
    mutualInformation μ T obs + information μ T cell obs =
      mutualInformation μ T cell + information μ T obs cell := by
  have hp := entropy_swap μ hcell hobs
  have ht := entropy_comp_injective μ (hT.prodMk (hobs.prodMk hcell))
    (fun p : P × G × J => (p.1, p.2.2, p.2.1)) (by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
  simp only [Function.comp_def] at ht
  unfold mutualInformation information
  rw [hp, ht]
  ring

omit [Fintype F] [Fintype C] [MeasurableSingletonClass F] [MeasurableSingletonClass C] in
/-- The localization score split is independent of the chosen cap shape.
The final term is exactly the information needed to recover the coarse cell. -/
theorem coarse_localization_score_identity (μ : Measure Ω)
    (T : Ω → P) (obs : Ω → G) (cell : Ω → J) (fine : Ω → F) (coarse : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (hcell : Measurable cell)
    (htime : conditional μ fine T = conditional μ coarse T +
      conditional μ fine (fun ω => (cell ω, T ω))) (ell w₀ w₁ : ℝ) :
    w₁ - mutualInformation μ T obs / ell + 2 * conditional μ fine T / ell =
      (w₀ - mutualInformation μ T cell / ell + 2 * conditional μ coarse T / ell) +
      ((w₁ - w₀) - information μ T obs cell / ell +
        2 * conditional μ fine (fun ω => (cell ω, T ω)) / ell) +
      information μ T cell obs / ell := by
  have hh := mutual_information_two_orders μ T obs cell hT hobs hcell
  rw [htime]
  linear_combination -(1 / ell) * hh

omit [Fintype F] [Fintype C] [MeasurableSingletonClass F] [MeasurableSingletonClass C] in
/-- Any fixed decoding list error gives the same endpoint/local score
comparison for isotropic and anisotropic coarse cells. -/
theorem coarse_localization_score_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (obs : Ω → G) (cell : Ω → J) (fine : Ω → F) (coarse : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (hcell : Measurable cell)
    (htime : conditional μ fine T = conditional μ coarse T +
      conditional μ fine (fun ω => (cell ω, T ω)))
    (ell w₀ w₁ η : ℝ) (hell : 0 < ell) (hdecode : conditional μ cell obs ≤ η) :
    w₁ - mutualInformation μ T obs / ell + 2 * conditional μ fine T / ell ≤
      (w₀ - mutualInformation μ T cell / ell + 2 * conditional μ coarse T / ell) +
      ((w₁ - w₀) - information μ T obs cell / ell +
        2 * conditional μ fine (fun ω => (cell ω, T ω)) / ell) + η / ell := by
  rw [coarse_localization_score_identity μ T obs cell fine coarse hT hobs hcell htime ell w₀ w₁]
  have hi := Submission.Lib.BR3PacketCut.information_le_first_conditional μ cell T obs hcell hT hobs
  rw [information_symm μ hcell hT hobs] at hi
  have hh := div_le_div_of_nonneg_right (hi.trans hdecode) hell.le
  exact add_le_add_right hh _

end Scores

end Submission.Lib.BR3ApertureCoherence
