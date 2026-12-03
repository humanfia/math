/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/HeavySourceGroup.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/HeavySourceGroup.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/HeavySourceGroup.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.AffineBase
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.HeavyGroupCount
import Submission.Lib.K4OriginalGeometricReference.PotentialInterceptLists

/-!
# A heavy intercept group inside a long-time source

Inside a source of long-time incidences (each trajectory spends time `0` or at least `r` in it)
group the incidences by the intercept bin `⌊intercept l / width⌋` of their trajectory. The
affine base `a l + t (1, V l)` is coded on a lattice of side `mesh`, the signal at the joint
mesh `width`. If the own-intercept fit and the potential's variation per base cell are bounded
(lists, accepted lib `potential_intercept_lists_from_joint_cells`), the occupied joint codes are
covered by a finite family of size at most `V / mesh³` (joint support), and every (group, cell)
velocity law charges no strip of width `δ` by more than half (breadth), then MK3 base filling
(`group_filling`) and the counting lemma (`heavy_group_of_codes`) give one group with a fixed
power of the source mass, with no floor on any selected group.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section

open MeasureTheory Set Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling
open scoped ENNReal NNReal Classical

/-- **A heavy intercept group inside a long-time source.** -/
theorem heavy_group_in_source {C : ℝ} (hC : 0 ≤ C)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 C)
    (ν : Measure Line) [IsFiniteMeasure ν] (S : Set Event) (hS : MeasurableSet S)
    (hSfin : (ν.prod volume) S ≠ ∞)
    {r : ℝ≥0} (hr : 0 < r)
    (hslice : ∀ l, Prod.mk l ⁻¹' S = ∅ ∨ (r : ℝ≥0∞) ≤ volume (Prod.mk l ⁻¹' S))
    (a : Line → Base) (ha : Measurable a) (hatime : ∀ l, a l 0 = 0) {Ba : ℝ}
    (hBa : ∀ l, ‖a l‖ ≤ Ba)
    (V : Line → EuclideanSpace ℝ (Fin 2)) (hVm : Measurable V) {B : ℝ} (hB : 1 ≤ B)
    (hspeed : ∀ l, ‖V l‖ ≤ B) (mesh : ℝ≥0) (hmesh : 0 < mesh)
    (signal : Event → ℝ) (intercept : Line → ℝ) (hint : Measurable intercept)
    (P : (Fin 3 → ℝ) → ℝ) {width ε Sv : ℝ} (hwidth : 0 < width) (hε : 0 ≤ ε) (hSv : 0 ≤ Sv)
    (hfit : ∀ p ∈ S, |signal p - P (affineBase a V p) - intercept p.1| ≤ ε * width)
    (hpot : ∀ p ∈ S, ∀ q ∈ S, baseCode mesh (affineBase a V p) = baseCode mesh (affineBase a V q) →
      |P (affineBase a V p) - P (affineBase a V q)| ≤ Sv * width)
    (Sj : Finset (Fin 4 → ℤ))
    (hSj : ∀ p ∈ S, jointCode mesh width (affineBase a V p) (signal p) ∈ Sj)
    {Vol : ℝ} (hVol : 0 < Vol) (hjoint : (Sj.card : ℝ) * (mesh : ℝ) ^ 3 ≤ Vol)
    (I₀ : Finset ℤ) (hI₀ : ∀ p ∈ S, ⌊intercept p.1 / width⌋ ∈ I₀)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hstrip : ∀ i ∈ I₀, ∀ k : Fin 3 → ℤ, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      (ν.prod volume) (S ∩ (fun p : Event => ⌊intercept p.1 / width⌋) ⁻¹' {i} ∩
          affineCode a V mesh ⁻¹' {k} ∩
          (fun p : Event => V p.1) ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        (ν.prod volume) (S ∩ (fun p : Event => ⌊intercept p.1 / width⌋) ⁻¹' {i} ∩
          affineCode a V mesh ⁻¹' {k}) / 2)
    {sourceMass : ℝ} (hsrc : 0 < sourceMass) (hsum : sourceMass ≤ (ν.prod volume).real S) :
    ∃ i ∈ I₀, 0 < (ν.prod volume).real (S ∩ (fun p : Event => ⌊intercept p.1 / width⌋) ⁻¹' {i}) ∧
      sourceMass * ((δ / (120 * B ^ 2)) ^ 3 / 2) /
          (((8 * C * (4 : ℝ) ^ 3) ^ 2 * (((r⁻¹ : ℝ≥0) : ℝ)) ^ 3) *
            (2 * (2 * ε + Sv + 1) + 2) * Vol) ≤
        (ν.prod volume).real (S ∩ (fun p : Event => ⌊intercept p.1 / width⌋) ⁻¹' {i}) := by
  set μ : Measure Event := ν.prod volume with hμ
  set grp : Event → ℤ := fun p => ⌊intercept p.1 / width⌋ with hgrp
  set code : Event → Fin 4 → ℤ := fun p => jointCode mesh width (affineBase a V p) (signal p)
    with hcode
  have hgrpm : Measurable grp :=
    Int.measurable_floor.comp ((hint.comp measurable_fst).div_const width)
  -- lists
  obtain ⟨lists, hlcard, hlmem⟩ := potential_intercept_lists_from_joint_cells
    (fun p : Event => affineBase a V p) signal (fun p : Event => intercept p.1) P S
    hwidth hε hSv hfit hpot
  have hlists : ∀ J ∈ Sj, ((I₀.filter (fun i => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) ≤
      2 * (2 * ε + Sv + 1) + 2 := by
    intro J _
    refine le_trans ?_ (hlcard J)
    have hsub : I₀.filter (fun i => ∃ p ∈ S, grp p = i ∧ code p = J) ⊆ lists J := by
      intro i hi
      obtain ⟨p, hp, hgi, hcJ⟩ := (Finset.mem_filter.mp hi).2
      have := hlmem p hp
      rw [← hgi, ← hcJ]
      exact this
    exact_mod_cast Finset.card_le_card hsub
  -- filling of each group of positive mass
  have hD0 : 0 < 2 * (2 * ε + Sv + 1) + 2 := by positivity
  set θ := (δ / (120 * B ^ 2)) ^ 3 / 2 with hθdef
  have hθ : 0 < θ := by
    have : 0 < δ / (120 * B ^ 2) := by have := zero_lt_one.trans_le hB; positivity
    positivity
  set Kfill := (8 * C * (4 : ℝ) ^ 3) ^ 2 * (((r⁻¹ : ℝ≥0) : ℝ)) ^ 3 with hKfill
  have hfill : ∀ i ∈ I₀, 0 < (μ (S ∩ grp ⁻¹' {i})).toReal →
      θ ≤ ((Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) * Kfill *
        (mesh : ℝ) ^ 3 := by
    intro i hi hpos
    set G := S ∩ grp ⁻¹' {i} with hG
    have hGm : MeasurableSet G := hS.inter (hgrpm (measurableSet_singleton i))
    have hGfin : μ G ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
    have hGslice : ∀ l, Prod.mk l ⁻¹' G = ∅ ∨ (r : ℝ≥0∞) ≤ volume (Prod.mk l ⁻¹' G) := by
      intro l
      by_cases hl : grp (l, 0) = i
      · have : Prod.mk l ⁻¹' G = Prod.mk l ⁻¹' S := by
          ext t
          simp only [hG, mem_preimage, mem_inter_iff, mem_singleton_iff, hgrp]
          constructor
          · exact fun h => h.1
          · intro h; exact ⟨h, by simpa [hgrp] using hl⟩
        rw [this]; exact hslice l
      · left
        ext t
        simp only [hG, mem_preimage, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro _ h
        exact hl (by simpa [hgrp] using h)
    set Sb := (Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).image Fin.init with hSb
    have hcells : ∀ p ∈ G, affineCode a V mesh p ∈ Sb := by
      intro p hp
      refine Finset.mem_image.mpr ⟨code p, Finset.mem_filter.mpr ⟨hSj p hp.1, p, hp.1, hp.2, rfl⟩,
        ?_⟩
      simp only [hcode, jointCode, Fin.init_snoc, baseCode_affineBase]
    have hpos' : 0 < μ.real G := hpos
    have hstripG : ∀ k ∈ Sb, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
        μ (G ∩ affineCode a V mesh ⁻¹' {k} ∩
          (fun p : Event => V p.1) ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
        μ (G ∩ affineCode a V mesh ⁻¹' {k}) / 2 :=
      fun k _ n hn c => hstrip i hi k n hn c
    have hfil := group_filling hC hMK ν G hGm hr hGslice hGfin hpos' a ha hatime hBa V hVm hB
      hspeed mesh hmesh Sb hcells hδ hδ1 hstripG
    have hcardSb : (Sb.card : ℝ) ≤
        ((Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    calc θ ≤ (Sb.card : ℝ) * (8 * C * (4 : ℝ) ^ 3) ^ 2 *
          (((r⁻¹ : ℝ≥0) : ℝ) * (mesh : ℝ)) ^ 3 := hfil
      _ ≤ ((Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) *
          (8 * C * (4 : ℝ) ^ 3) ^ 2 * (((r⁻¹ : ℝ≥0) : ℝ) * (mesh : ℝ)) ^ 3 := by
          gcongr
      _ = _ := by rw [hKfill]; ring
  have hKpos : 0 < Kfill := by
    have hr' : (0 : ℝ) < ((r⁻¹ : ℝ≥0) : ℝ) := by
      have := inv_pos.mpr hr
      exact_mod_cast this
    have hC' : 0 < 8 * C * (4 : ℝ) ^ 3 ∨ C = 0 := by
      rcases eq_or_lt_of_le hC with h | h
      · exact Or.inr h.symm
      · exact Or.inl (by positivity)
    rcases hC' with h | h
    · positivity
    · -- with C = 0 the filling bound would force θ ≤ 0, contradiction unless no group has mass;
      -- avoid the degenerate case by monotonicity of the hypothesis: C > 0 is harmless
      exfalso
      have hsum' : 0 < μ.real S := hsrc.trans_le hsum
      -- some group has positive mass
      have hexists : ∃ i ∈ I₀, 0 < (μ (S ∩ grp ⁻¹' {i})).toReal := by
        by_contra hnone
        push Not at hnone
        have hzero : μ.real S ≤ 0 := by
          have hcover : S ⊆ ⋃ i ∈ I₀, S ∩ grp ⁻¹' {i} := by
            intro p hp
            exact mem_iUnion₂.mpr ⟨grp p, hI₀ p hp, hp, rfl⟩
          have hle : μ S ≤ ∑ i ∈ I₀, μ (S ∩ grp ⁻¹' {i}) :=
            (measure_mono hcover).trans (measure_biUnion_finset_le I₀ _)
          have hfinsum : ∀ i ∈ I₀, μ (S ∩ grp ⁻¹' {i}) = 0 := by
            intro i hi
            have h1 := hnone i hi
            have hfin : μ (S ∩ grp ⁻¹' {i}) ≠ ∞ :=
              ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
            have h2 : (μ (S ∩ grp ⁻¹' {i})).toReal = 0 := le_antisymm h1 ENNReal.toReal_nonneg
            rcases (ENNReal.toReal_eq_zero_iff _).mp h2 with h3 | h3
            · exact h3
            · exact absurd h3 hfin
          rw [Finset.sum_congr rfl hfinsum, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
          simp [Measure.real, hle]
        linarith
      obtain ⟨i, hi, hpos⟩ := hexists
      have := hfill i hi hpos
      rw [hKfill, h] at this
      simp at this
      linarith
  have hsum' : sourceMass ≤ ∑ i ∈ I₀, (μ (S ∩ grp ⁻¹' {i})).toReal := by
    refine hsum.trans ?_
    have hcover : S ⊆ ⋃ i ∈ I₀, S ∩ grp ⁻¹' {i} := by
      intro p hp
      exact mem_iUnion₂.mpr ⟨grp p, hI₀ p hp, hp, rfl⟩
    have hle : μ S ≤ ∑ i ∈ I₀, μ (S ∩ grp ⁻¹' {i}) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le I₀ _)
    have hfin : ∀ i ∈ I₀, μ (S ∩ grp ⁻¹' {i}) ≠ ∞ := fun i _ =>
      ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
    rw [Measure.real, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hle
  obtain ⟨i, hi, hpos, hbound⟩ := heavy_group_of_codes μ S grp I₀ hI₀ code Sj hSj hD0 hθ hKpos
    hmesh hVol hlists hfill hjoint hsrc hsum'
  exact ⟨i, hi, hpos, hbound⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
