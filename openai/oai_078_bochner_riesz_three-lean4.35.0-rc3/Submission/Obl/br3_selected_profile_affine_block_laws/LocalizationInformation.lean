/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LocalizationInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LocalizationInformation.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/LocalizationInformation.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω I G J C D R : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Adding a coarse label to particle information costs only its recovery
entropy from the fine observation. Every quantity uses the current law. -/
lemma coarse_information_chain_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (fine : Ω → G) (coarse : Ω → J) :
    mutualInformation μ particle coarse + information μ particle fine coarse ≤
      mutualInformation μ particle fine + conditional μ coarse fine := by
  have hswap := entropy_swap μ (Measurable.of_discrete : Measurable fine)
    (Measurable.of_discrete : Measurable coarse)
  have htriple : entropy μ (fun ω => (particle ω, fine ω, coarse ω)) =
      entropy μ (fun ω => (particle ω, coarse ω, fine ω)) := by
    symm
    apply entropy_comp_injective μ (Measurable.of_discrete :
      Measurable (fun ω => (particle ω, fine ω, coarse ω)))
      (fun p : I × G × J => (p.1, p.2.2, p.2.1))
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  have hn := conditional_nonneg μ (Measurable.of_discrete : Measurable coarse)
    (Measurable.of_discrete : Measurable (fun ω => (particle ω, fine ω)))
  have hi := information_symm μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable coarse) (Measurable.of_discrete : Measurable fine)
  rw [information_eq_conditional] at hi
  unfold mutualInformation information conditional at *
  linarith only [hswap, htriple, hi, hn]

/-- If the coarse observation is recovered from the particle, coarse time
and orientation with error `err`, only the orientation entropy remains. -/
lemma coarse_label_entropy_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (coarse : Ω → J) (coarseTime : Ω → C) (normal : Ω → R)
    {err : ℝ} (hrecover : conditional μ coarse
      (fun ω => (normal ω, coarseTime ω, particle ω)) ≤ err) :
    conditional μ coarse particle ≤ conditional μ coarseTime particle +
      conditional μ normal (fun ω => (coarseTime ω, particle ω)) + err := by
  have hh := conditional_triangle μ (Measurable.of_discrete : Measurable coarse)
    (Measurable.of_discrete : Measurable (fun ω => (normal ω, coarseTime ω)))
    (Measurable.of_discrete : Measurable particle)
  rw [conditional_chain μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete] at hh
  have ha := conditional_comp_injective μ (Measurable.of_discrete : Measurable coarse)
    (Measurable.of_discrete : Measurable (fun ω => ((normal ω, coarseTime ω), particle ω)))
    (Equiv.prodAssoc R C I) (Equiv.prodAssoc R C I).injective
  change conditional μ coarse (fun ω => (normal ω, coarseTime ω, particle ω)) =
    conditional μ coarse (fun ω => ((normal ω, coarseTime ω), particle ω)) at ha
  rw [← ha] at hh
  exact hh.trans (add_le_add le_rfl hrecover)

/-- The first localization score inequality before applying the local
geometric estimate. The coefficient two on orientation uncertainty is
exact; recovery costs remain separate from the conditional time term. -/
theorem transport_localization_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (fine : Ω → G) (coarse : Ω → J)
    (fineTime : Ω → C) (coarseTime : Ω → D) {ell ζ : ℝ} (hell : 0 < ell)
    (hcoarse : conditional μ coarse particle ≤ conditional μ coarseTime particle + ζ)
    (wFine wCoarse : ℝ) :
    wFine - mutualInformation μ particle fine / ell + 2 * conditional μ fineTime particle / ell ≤
      (wCoarse - mutualInformation μ particle coarse / ell + 2 * conditional μ coarseTime particle / ell) +
      (wFine - wCoarse - information μ particle fine coarse / ell +
        2 * conditional μ fineTime (fun ω => (coarse ω, particle ω)) / ell) +
      (conditional μ coarse fine + 2 * ζ) / ell := by
  have hi := coarse_information_chain_le μ particle fine coarse
  have ht := conditional_triangle μ (Measurable.of_discrete : Measurable fineTime)
    (Measurable.of_discrete : Measurable coarse) (Measurable.of_discrete : Measurable particle)
  have ht' : conditional μ fineTime particle ≤ conditional μ coarseTime particle + ζ +
      conditional μ fineTime (fun ω => (coarse ω, particle ω)) :=
    ht.trans (add_le_add hcoarse le_rfl)
  have hn : -mutualInformation μ particle fine + 2 * conditional μ fineTime particle ≤
      -mutualInformation μ particle coarse - information μ particle fine coarse +
        2 * conditional μ coarseTime particle +
        2 * conditional μ fineTime (fun ω => (coarse ω, particle ω)) +
        conditional μ coarse fine + 2 * ζ := by linarith only [hi, ht']
  calc
    _ = wFine + (-mutualInformation μ particle fine + 2 * conditional μ fineTime particle) / ell := by ring
    _ ≤ wFine + (-mutualInformation μ particle coarse - information μ particle fine coarse +
        2 * conditional μ coarseTime particle +
        2 * conditional μ fineTime (fun ω => (coarse ω, particle ω)) +
        conditional μ coarse fine + 2 * ζ) / ell :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hn hell.le)
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
