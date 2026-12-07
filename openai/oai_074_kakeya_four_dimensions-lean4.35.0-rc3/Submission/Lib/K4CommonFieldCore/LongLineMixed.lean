/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/LongLineMixed.lean. -/
import Submission.Lib.K4CommonFieldCore.MixedMenu
import Submission.Lib.K4ScalarCoreTools.Finalization.FinitePaletteFreeze

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- Domination by the original trajectory prior produces the long third
line needed to remove a mixed coefficient. A finite local affine menu
costs its cardinality only in the duration estimate. -/
theorem mixed_coefficient_bound_of_original_mass {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (G : Set (α × ℝ)) (hG : MeasurableSet G)
    (β : Fin 4 → ℝ) (x₀ y₀ a₁ a₂ : α → ℝ)
    (menu : α → Finset (ℝ × ℝ)) {C m E sep L : ℝ}
    (hC : 0 < C) (hm : 0 < m) (hE : 0 ≤ E) (hsep : 0 < sep) (hL : 1 ≤ L)
    (hdom : μ ≤ ENNReal.ofReal C • (ν.prod volume))
    (hmass : ENNReal.ofReal m ≤ μ G)
    (htime : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (ha₁ : ∀ p ∈ G, sep ≤ |a₁ p.1|) (ha₂ : ∀ p ∈ G, sep ≤ |a₂ p.1|)
    (hcard : ∀ l, ((menu l).card : ℝ) ≤ L)
    (hfit : ∀ p ∈ G, ∃ a ∈ menu p.1,
      |bilinearValue β (x₀ p.1+p.2*a₁ p.1) (y₀ p.1+p.2*a₂ p.1) -
        (a.1+a.2*p.2)| ≤ E) :
    |β 3| ≤ 8 * ((24 / (m/(C*L))) ^ 2 * E) / sep ^ 2 := by
  have hsub : G ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨mem_univ _, htime p hp⟩
  have hdom' : μ.restrict G ≤
      ENNReal.ofReal C • (ν.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have h := Measure.restrict_mono hsub hdom
    rw [Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  have hmass' : ENNReal.ofReal m ≤ (μ.restrict G) G := by
    simpa only [Measure.restrict_apply_self] using hmass
  obtain ⟨l, _, _, hrow, _⟩ :=
    Submission.Lib.K4ScalarCoreTools.Finalization.exists_finite_original_palette_section
      ν (volume.restrict (Icc (0 : ℝ) 1)) (μ.restrict G) G univ C m hC hm hG
      hdom' hmass' (fun _ _ => mem_univ _)
  let S : Set ℝ := Prod.mk l ⁻¹' G
  have hS : S ⊆ Icc (0 : ℝ) 1 := fun t ht => htime (l,t) ht
  have hη : 0 < m/C := div_pos hm hC
  have hSmass : ENNReal.ofReal (m/C) ≤ volume S :=
    hrow.trans (Measure.restrict_le_self S)
  have hη1 : m/C ≤ 1 := ENNReal.ofReal_le_one.mp (hSmass.trans (by
    simpa only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] using
      measure_mono (μ := (volume : Measure ℝ)) hS))
  obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero
    (ne_of_gt ((ENNReal.ofReal_pos.mpr hη).trans_le hSmass))
  have hb := mixed_coefficient_bound_of_menu β (x₀ := x₀ l) (y₀ := y₀ l)
    S (menu l) hη hη1 hE hsep
    (ha₁ (l,t) ht) (ha₂ (l,t) ht) hS hSmass hL (hcard l)
    (fun s hs => hfit (l,s) hs)
  simpa only [div_div] using hb

end Submission.Lib.K4CommonFieldCore
