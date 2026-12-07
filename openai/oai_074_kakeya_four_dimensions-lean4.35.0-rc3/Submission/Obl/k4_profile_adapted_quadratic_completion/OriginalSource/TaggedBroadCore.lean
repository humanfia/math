/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/TaggedBroadCore.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/TaggedBroadCore.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.TaggedEntryCells
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.TwoSidedCore

/-! Simultaneous long rows and original tagged-state breadth. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Start with the genuine broad-state part of a product-restriction
source. Alternating duration and state pruning preserves its OWN strip
breadth, at an explicit original-prior loss. -/
theorem exists_tagged_broad_long_core {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (prior : Measure X) [IsFiniteMeasure prior]
    (E : Set (X × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0:ℝ) 1)
    (state : X × ℝ → I) (hs : Measurable state)
    (V : X × ℝ → Plane) (hV : Measurable V) (δ : ℝ)
    (fraction r θ : ENNReal) (hθ0 : θ ≠ 0) (hθT : θ ≠ ⊤) :
    let μ := (prior.prod volume).restrict E
    let T := E ∩ entryStateBroadSet μ state V δ fraction
    ∃ G ⊆ T, MeasurableSet G ∧
      (∀ l, Prod.mk l ⁻¹' G = ∅ ∨ r ≤ volume (Prod.mk l ⁻¹' G)) ∧
      (prior.prod volume) T ≤ (prior.prod volume) G+
        (r*prior univ+θ*(prior.prod volume) T) ∧
      ∀ (i : I) (n : Plane), ‖n‖ = 1 → ∀ c : ℝ,
        entryStateLaw ((prior.prod volume).restrict G) state i
          (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
          (fraction/θ)*entryStateLaw ((prior.prod volume).restrict G) state i univ := by
  classical
  dsimp only
  let μ := (prior.prod volume).restrict E
  let T := E ∩ entryStateBroadSet μ state V δ fraction
  have hB := measurableSet_entryStateBroadSet μ hs V δ fraction
  have hT : MeasurableSet T := hE.inter hB
  have hTunit : T ⊆ univ ×ˢ Icc (0:ℝ) 1 := inter_subset_left.trans hunit
  have hfinite : (prior.prod volume) T ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := prior univ) (measure_ne_top prior univ)
    simpa only [Measure.prod_prod,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
      using measure_mono hTunit (μ := prior.prod volume)
  have hsfinite (l : X) : volume (Prod.mk l ⁻¹' T) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (1:ENNReal)) (by simp)
    calc
      _ ≤ volume (Icc (0:ℝ) 1) := measure_mono (fun t ht => (hTunit ht).2)
      _ = _ := by simp [Real.volume_Icc]
  obtain ⟨G,hGT,hG,hlong,hstate,hloss⟩ := Filling.two_sided_core prior state T r θ hs hT
    hfinite hsfinite MeasurableSet.univ (fun _ _ => mem_univ _)
  refine ⟨G,hGT,hG,hlong,?_,?_⟩
  · exact (measure_le_inter_add_sdiff (prior.prod volume) T G).trans
      (add_le_add (measure_mono inter_subset_right) hloss)
  · intro i n hn c
    let strip := V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ
    have hstrip : MeasurableSet strip :=
      (Submission.Lib.K4VelocityStrips.measurableSet_affineStrip n c δ).preimage hV
    have hsi : MeasurableSet (state ⁻¹' {i}) := hs (measurableSet_singleton i)
    rcases hstate i with hempty | hmass
    · have hzero : entryStateLaw ((prior.prod volume).restrict G) state i = 0 := by
        rw [entryStateLaw,Measure.restrict_restrict hsi,inter_comm,hempty,Measure.restrict_empty]
      simp [hzero]
    · have hμT : (prior.prod volume).restrict T =
          μ.restrict (entryStateBroadSet μ state V δ fraction) := by
        dsimp only [μ]
        rw [Measure.restrict_restrict hB]
        congr 1
        exact inter_comm _ _
      have hcap := entryStateBroad_restrict_strip_cap μ hs V hV δ fraction i n hn c
      rw [← hμT] at hcap
      have hstatefloor : θ*entryStateLaw ((prior.prod volume).restrict T) state i univ ≤
          entryStateLaw ((prior.prod volume).restrict G) state i univ := by
        simpa only [entryStateLaw,Measure.restrict_apply_univ,Measure.restrict_apply hsi,inter_comm]
          using hmass
      have hidentity (t : ENNReal) : (fraction/θ)*(θ*t) = fraction*t := by
        calc
          _ = (fraction*(θ⁻¹*θ))*t := by rw [div_eq_mul_inv]; ac_rfl
          _ = _ := by rw [ENNReal.inv_mul_cancel hθ0 hθT,mul_one]
      calc
        _ ≤ entryStateLaw ((prior.prod volume).restrict T) state i strip :=
          (Measure.restrict_mono_measure (Measure.restrict_mono_set _ hGT) _) strip
        _ ≤ fraction*entryStateLaw ((prior.prod volume).restrict T) state i univ := hcap
        _ = (fraction/θ)*(θ*entryStateLaw ((prior.prod volume).restrict T) state i univ) :=
          (hidentity _).symm
        _ ≤ _ := mul_le_mul' le_rfl hstatefloor

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
