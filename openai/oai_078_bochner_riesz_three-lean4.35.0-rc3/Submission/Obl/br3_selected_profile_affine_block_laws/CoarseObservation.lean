/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseObservation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CoarseObservation.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseCells
import Submission.Obl.br3_selected_profile_affine_block_laws.NestedTime
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_fixed_shape_cap_standardization

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def coarseTimeCells (n : ℕ) (c : J → ℝ) : Finset ℤ :=
  univ.image (fun j => dyadicTimeCell n (c j))

abbrev CoarseTimeCell (n : ℕ) (c : J → ℝ) := ↥(coarseTimeCells n c)

noncomputable def coarseTimeValue (n : ℕ) (c : J → ℝ) (j : J) :
    CoarseTimeCell n c :=
  ⟨dyadicTimeCell n (c j), mem_image_of_mem _ (mem_univ j)⟩

noncomputable def coarseTimeTag (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (ω : I × J) : ℤ × CoarseCell :=
  (dyadicTimeCell n (c ω.2),
    coarseCell s (dyadicTimeWidth n) (dyadicTimeRep n (c ω.2)) (V ω.1) (A ω.1))

noncomputable def coarseObservationAlphabet (n : ℕ) (s : ℝ)
    (V A : I → ℂ) (c : J → ℝ) : Finset (ℤ × CoarseCell) :=
  univ.image (coarseTimeTag n s V A c)

abbrev CoarseObservation (n : ℕ) (s : ℝ) (V A : I → ℂ) (c : J → ℝ) :=
  ↥(coarseObservationAlphabet n s V A c)

/-- The finite alphabet contains actual coarse cells only. No choice of
representatives can introduce a new sample or change its time. -/
noncomputable def coarseObservationDecode (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (q : I × CoarseTimeCell n c) : CoarseObservation n s V A c :=
  ⟨(q.2.val, coarseCell s (dyadicTimeWidth n)
      ((q.2.val : ℝ) / (2 : ℝ) ^ n) (V q.1) (A q.1)), by
    obtain ⟨j, _, hj⟩ := mem_image.mp q.2.property
    apply mem_image.mpr
    refine ⟨(q.1, j), mem_univ _, ?_⟩
    simp only [coarseTimeTag, dyadicTimeRep, hj]⟩

noncomputable def coarseObservation (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (ω : I × J) : CoarseObservation n s V A c :=
  coarseObservationDecode n s V A c (ω.1, coarseTimeValue n c ω.2)

theorem coarseObservation_val (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (ω : I × J) :
    (coarseObservation n s V A c ω).val = coarseTimeTag n s V A c ω := rfl

section Information

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Given the particle and the original coarse time, the new observation
is deterministic. In particular it adds no conditional orientation entropy. -/
theorem coarseObservation_conditional_zero (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (μ : Measure (I × J)) :
    conditional μ (coarseObservation n s V A c)
      (fun ω => (ω.1, coarseTimeValue n c ω.2)) = 0 := by
  let Y : I × J → I × CoarseTimeCell n c :=
    fun ω => (ω.1, coarseTimeValue n c ω.2)
  have hh := entropy_comp_injective μ (X := Y) Measurable.of_discrete
    (fun q => (coarseObservationDecode n s V A c q, q))
    (fun _ _ h => congrArg Prod.snd h)
  exact sub_eq_zero.mpr hh

/-- The earlier observation has only an absolute list of possible spatial
cells for each fixed endpoint label, even if the original labels repeat times. -/
noncomputable def coarseObservationList (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (z w : J → ℂ) (j : J) : Finset (CoarseObservation n s V A c) :=
  univ.filter fun q => q.val.1 = dyadicTimeCell n (c j) ∧
    q.val.2 ∈ coarseCellMenu s (dyadicTimeWidth n) (c j) (dyadicTimeRep n (c j)) (z j) (w j)

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem coarseObservationList_card (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (z w : J → ℂ) (j : J) :
    (coarseObservationList n s V A c z w j).card ≤ 14641 := by
  classical
  have hcard := card_le_card_of_injOn
    (s := coarseObservationList n s V A c z w j)
    (t := coarseCellMenu s (dyadicTimeWidth n) (c j) (dyadicTimeRep n (c j)) (z j) (w j))
    (fun q : CoarseObservation n s V A c => q.val.2)
    (fun q hq => (mem_filter.mp hq).2.2) (by
      intro q hq q' hq' heq
      apply Subtype.ext
      apply Prod.ext
      · exact (mem_filter.mp hq).2.1.trans (mem_filter.mp hq').2.1.symm
      · exact heq)
  exact hcard.trans_eq (coarseCellMenu_card _ _ _ _ _ _)

/-- The canonical d=0 coarse observation has bounded ambiguity conditional
on the endpoint and exact zero entropy conditional on particle/coarse time. -/
theorem coarseObservation_conditional_le {s F Q : ℝ} (hs : 0 < s)
    (n : ℕ) (V A : I → ℂ) (c : J → ℝ) (r z w : J → ℂ)
    (μ : Measure (I × J)) [IsProbabilityMeasure μ]
    (hFs : F ≤ s) (hQP : Q ≤ dyadicTimeWidth n) (hr : ∀ j, ‖r j‖ = 1)
    (hcompat : ∀ᵐ ω ∂μ,
      InRectangle (V ω.1) (z ω.2) (r ω.2) s F ∧
      InRectangle (A ω.1 + c ω.2 • V ω.1) (w ω.2) (r ω.2) (s * Q) (F * Q)) :
    conditional μ (coarseObservation n s V A c) Prod.snd ≤ Real.log 14641 := by
  classical
  have : Nonempty (CoarseObservation n s V A c) := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact ⟨coarseObservation n s V A c ω⟩
  apply conditional_le_log_of_ae_lists μ _ _ (coarseObservationList n s V A c z w)
    (by norm_num)
  · filter_upwards [hcompat] with ω hω
    apply mem_filter.mpr
    refine ⟨mem_univ _, rfl, ?_⟩
    have hb := dyadicTimeRep_bounds n (c ω.2)
    have hshift : |dyadicTimeRep n (c ω.2) - c ω.2| ≤ dyadicTimeWidth n :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact coarseCell_mem_menu hs (dyadicTimeWidth_pos n) hFs hQP
      (hr ω.2) hshift hω.1 hω.2
  · exact coarseObservationList_card n s V A c z w

end Information

end Submission.Obl.br3_selected_profile_affine_block_laws
