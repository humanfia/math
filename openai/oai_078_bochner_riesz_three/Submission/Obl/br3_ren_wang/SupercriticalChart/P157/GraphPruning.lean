-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/GraphPruning.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.FullyRawEstimate
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.DenseSubfibers
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection
import Submission.Lib.BR3SparseDegrees.Layers

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/GraphPruning.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated)

/-- R bounds apply to a sufficiently large power fraction of the original
incidence graph. The retained rows need not have normalized Frostman laws:
selecting common subfibres explicitly charges their loss to the R input. -/
theorem RwEstimate.on_retained_graph {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ a η D c : ℝ, 0 < a ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T W : Plane → Finset Plane),
        FullyRawConfiguration ρ η s d P m T →
        (P.card : ℝ) ≤ ρ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ ρ ^ (-B) →
        (∀ x ∈ P, W x ⊆ T x) →
        ρ ^ a * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) →
        c * ρ ^ (-b + α) * m ≤ ((P.biUnion W).card : ℝ) := by
  classical
  obtain ⟨ηR, DR, c, hηR, hDR, hc, hbound⟩ :=
    hR.on_fully_raw hs hs2 hd hd2 A B (half_pos hα)
  let a := min ηR α / 8
  let η := a / 2
  have ha : 0 < a := div_pos (lt_min hηR hα) (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have haR : a ≤ ηR / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have haα : a ≤ α / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hmargin : 0 < ηR - η - a := by dsimp [η]; linarith
  obtain ⟨D₀, hD₀, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    hmargin (show (0 : ℝ) < 2 by norm_num)
  refine ⟨a, η, min DR D₀, c / 2, ha, hη, lt_min hDR hD₀, by positivity, ?_⟩
  intro ρ hρ hρD hρ1 P m T W cfg hPcap hUcap hW hmass
  have hfactor : 2 * ρ ^ (-η - a) ≤ ρ ^ (-ηR) := by
    calc _ = (2 * ρ ^ (ηR - η - a)) * ρ ^ (-ηR) := by
            rw [mul_assoc, ← Real.rpow_add hρ]
            congr 1
            congr 1
            ring
      _ ≤ 1 * ρ ^ (-ηR) := mul_le_mul_of_nonneg_right
        (hsmall ρ hρ (hρD.trans_le (min_le_right _ _))) (by positivity)
      _ = _ := one_mul _
  have htransfer {u v : ℝ} (hv : 0 ≤ v) (huv : (ρ ^ a / 2) * u ≤ v) :
      ρ ^ (-η) * u ≤ ρ ^ (-ηR) * v := by
    have hcancel : (2 * ρ ^ (-a)) * ((ρ ^ a / 2) * u) = u := by
      calc _ = (ρ ^ (-a) * ρ ^ a) * u := by ring
        _ = u := by rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, one_mul]
    have hu : u ≤ (2 * ρ ^ (-a)) * v := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left huv (by positivity)
    calc _ ≤ ρ ^ (-η) * ((2 * ρ ^ (-a)) * v) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (2 * ρ ^ (-η - a)) * v := by
            rw [show -η - a = -η + (-a) by ring, Real.rpow_add hρ]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hv
  obtain ⟨Q, n, V, hQP, hQ, hQmass, hn, hnm, hnmass, hV, hVW⟩ :=
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.dense_common_subfibers
      P P T W m (Real.rpow_pos_of_pos hρ a) cfg.mass_pos (Subset.refl _) cfg.nonempty
        (fun x hx => (cfg.fiber x hx).1) hW hmass
  have hQcfg : FullyRawConfiguration ρ ηR s d Q n V := by
    refine ⟨hQ, fun x hx => cfg.point_box x (hQP hx), ?_, hn, ?_⟩
    · apply Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.nonconcentrated_subset_card
        cfg.point_nc hρ hQP
      exact htransfer (Nat.cast_nonneg _) hQmass
    · intro x hx
      obtain ⟨hcard, hbox, hnc, hinc⟩ := cfg.fiber x (hQP hx)
      obtain ⟨hVT, hVcard⟩ := hV x (hQP hx)
      refine ⟨hVcard, fun l hl => hbox l (hVT hl), ?_, fun l hl => hinc l (hVT hl)⟩
      apply Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.nonconcentrated_subset_card
        hnc hρ hVT
      rw [hcard, hVcard]
      exact htransfer (Nat.cast_nonneg _) hnmass
  have hVU : Q.biUnion V ⊆ P.biUnion W := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hQP hx, hVW x hx hl⟩
  have hWT : P.biUnion W ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hx, hW x hx hl⟩
  have hest := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 Q n V hQcfg
    ((Nat.cast_le.mpr (card_le_card hQP)).trans hPcap)
    ((Nat.cast_le.mpr (card_le_card (hVU.trans hWT))).trans hUcap)
  have hpow : ρ ^ (-b + α) ≤ ρ ^ (-b + α / 2 + a) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  calc (c / 2) * ρ ^ (-b + α) * m ≤ (c / 2) * ρ ^ (-b + α / 2 + a) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (Nat.cast_nonneg _)
    _ = (c * ρ ^ (-b + α / 2)) * ((ρ ^ a / 2) * m) := by
        rw [Real.rpow_add hρ]
        ring
    _ ≤ c * ρ ^ (-b + α / 2) * n :=
        mul_le_mul_of_nonneg_left hnmass (by positivity)
    _ ≤ ((Q.biUnion V).card : ℝ) := hest
    _ ≤ ((P.biUnion W).card : ℝ) := Nat.cast_le.mpr (card_le_card hVU)

/-- R controls popular line degrees after discarding at most half of the
original incidences. The original source population remains fixed and
the retained pencil rows may have different cardinalities. -/
theorem RwEstimate.prune_degrees_raw_with_loss {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a η D : ℝ, 0 < a ∧ 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        FullyRawConfiguration ρ η s d P m T →
        (P.card : ℝ) ≤ ρ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ ρ ^ (-B) →
        ∃ W : Plane → Finset Plane,
          (∀ x ∈ P, W x ⊆ T x) ∧
          (1 - ρ ^ a) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
          ((P.card : ℝ) * m) / 2 ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
          ∀ l ∈ P.biUnion T, ((P.filter (fun x => l ∈ W x)).card : ℝ) ≤
            ρ ^ (b - ε) * P.card := by
  classical
  obtain ⟨a, η, D, c, ha, hη, hD, hc, hgraph⟩ :=
    hR.on_retained_graph hs hs2 hd hd2 A B (half_pos hε)
  obtain ⟨D₁, hD₁, hsmall₁⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (half_pos hε) (show 0 < 2 / c by positivity)
  obtain ⟨D₂, hD₂, hsmall₂⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    ha (show (0 : ℝ) < 2 by norm_num)
  refine ⟨a, η, min D (min D₁ D₂), ha, hη, lt_min hD (lt_min hD₁ hD₂), ?_⟩
  intro ρ hρ hρD hρ1 P m T cfg hPcap hUcap
  let L := P.biUnion T
  let H : ℝ := ρ ^ (b - ε) * P.card
  let Bad := L.filter (fun l => H < Submission.Lib.BR3SparseDegrees.attachedDegree P T l)
  have hP : (0 : ℝ) < P.card := Nat.cast_pos.mpr cfg.nonempty.card_pos
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr cfg.mass_pos
  have hH : 0 < H := mul_pos (Real.rpow_pos_of_pos hρ _) hP
  have hBadcap : (Bad.card : ℝ) ≤ ρ ^ (-b + ε) * m := by
    have hcount : H * Bad.card ≤ (P.card : ℝ) * m := by
      calc H * Bad.card = ∑ _l ∈ Bad, H := by simp [mul_comm]
        _ ≤ ∑ l ∈ Bad, Submission.Lib.BR3SparseDegrees.attachedDegree P T l :=
          sum_le_sum (fun l hl => (mem_filter.mp hl).2.le)
        _ = ∑ x ∈ P, ((T x ∩ Bad).card : ℝ) :=
          Submission.Lib.BR3SparseDegrees.attachedDegree_mass P T Bad
        _ ≤ ∑ _x ∈ P, (m : ℝ) := by
          apply sum_le_sum
          intro x hx
          exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans_eq
            (congrArg Nat.cast (cfg.fiber x hx).1)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    apply le_of_mul_le_mul_left (a := H) _ hH
    calc H * Bad.card ≤ P.card * m := hcount
      _ = H * (ρ ^ (-b + ε) * m) := by
        dsimp [H]
        have hcancel : ρ ^ (b - ε) * ρ ^ (-b + ε) = 1 := by
          rw [← Real.rpow_add hρ, show b - ε + (-b + ε) = 0 by ring, Real.rpow_zero]
        calc _ = (ρ ^ (b - ε) * ρ ^ (-b + ε)) * (P.card * m) := by rw [hcancel, one_mul]
          _ = _ := by ring
  have hbadmass : (∑ x ∈ P, ((T x ∩ Bad).card : ℝ)) <
      ρ ^ a * (P.card : ℝ) * m := by
    by_contra hn
    have hmass : ρ ^ a * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((T x ∩ Bad).card : ℝ) :=
      le_of_not_gt hn
    have hest := hgraph ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T
      (fun x => T x ∩ Bad) cfg hPcap hUcap (fun _ _ => inter_subset_left) hmass
    have hsub : P.biUnion (fun x => T x ∩ Bad) ⊆ Bad := by
      intro l hl
      obtain ⟨x, _, hl⟩ := mem_biUnion.mp hl
      exact (mem_inter.mp hl).2
    have hh := hest.trans ((Nat.cast_le.mpr (card_le_card hsub)).trans hBadcap)
    have hpow : ρ ^ (-b + ε) = ρ ^ (-b + ε / 2) * ρ ^ (ε / 2) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    rw [hpow] at hh
    have hcsmall : c ≤ ρ ^ (ε / 2) := by
      apply (mul_le_mul_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos hρ _) hm)).mp
      convert hh using 1 <;> ring
    have hsmall := hsmall₁ ρ hρ (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have : ρ ^ (ε / 2) ≤ c / 2 := by
      have hh : (2 * ρ ^ (ε / 2)) / c ≤ 1 := by
        convert hsmall using 1
        ring
      have hh' : 2 * ρ ^ (ε / 2) ≤ c := (div_le_one hc).mp hh
      linarith
    linarith
  let W := fun x => T x \ Bad
  have hpartition : (∑ x ∈ P, ((W x).card : ℝ)) +
      (∑ x ∈ P, ((T x ∩ Bad).card : ℝ)) = (P.card : ℝ) * m := by
    rw [← sum_add_distrib]
    calc _ = ∑ x ∈ P, ((T x).card : ℝ) := by
            apply sum_congr rfl
            intro x _
            exact_mod_cast card_sdiff_add_card_inter (T x) Bad
      _ = ∑ _x ∈ P, (m : ℝ) := sum_congr rfl
        (fun x hx => congrArg (fun n : ℕ => (n : ℝ)) (cfg.fiber x hx).1)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  refine ⟨W, fun _ _ => sdiff_subset, ?_, ?_, ?_⟩
  · calc (1 - ρ ^ a) * (P.card : ℝ) * m =
        (P.card : ℝ) * m - ρ ^ a * P.card * m := by ring
      _ ≤ _ := by linarith only [hpartition, hbadmass]
  · have hsmall := hsmall₂ ρ hρ (hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : ρ ^ a ≤ 1 / 2 := by linarith
    have hI : 0 ≤ (P.card : ℝ) * m := by positivity
    have hbad : (∑ x ∈ P, ((T x ∩ Bad).card : ℝ)) ≤ ((P.card : ℝ) * m) / 2 := by
      calc _ ≤ ρ ^ a * P.card * m := hbadmass.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpow hI]
    linarith
  · intro l hl
    by_cases hlBad : l ∈ Bad
    · have hempty : P.filter (fun x => l ∈ W x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (mem_sdiff.mp (mem_filter.mp hx).2).2 hlBad
      rw [hempty, card_empty, Nat.cast_zero]
      exact hH.le
    · have hdegree : Submission.Lib.BR3SparseDegrees.attachedDegree P T l ≤ H := by
        apply le_of_not_gt
        intro hh
        exact hlBad (mem_filter.mpr ⟨hl, hh⟩)
      have hsub : P.filter (fun x => l ∈ W x) ⊆ P.filter (fun x => l ∈ T x) := by
        intro x hx
        obtain ⟨hxP, hlW⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxP, (mem_sdiff.mp hlW).1⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hdegree

/-- The fixed half-mass version of degree pruning. -/
theorem RwEstimate.prune_degrees_raw {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        FullyRawConfiguration ρ η s d P m T →
        (P.card : ℝ) ≤ ρ ^ (-A) → ((P.biUnion T).card : ℝ) ≤ ρ ^ (-B) →
        ∃ W : Plane → Finset Plane,
          (∀ x ∈ P, W x ⊆ T x) ∧
          ((P.card : ℝ) * m) / 2 ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
          ∀ l ∈ P.biUnion T, ((P.filter (fun x => l ∈ W x)).card : ℝ) ≤
            ρ ^ (b - ε) * P.card := by
  obtain ⟨a, η, D, _, hη, hD, hprune⟩ :=
    hR.prune_degrees_raw_with_loss hs hs2 hd hd2 A B hε
  refine ⟨η, D, hη, hD, ?_⟩
  intro ρ hρ hρD hρ1 P m T cfg hPcap hUcap
  obtain ⟨W, hW, _, hmass, hdegree⟩ := hprune ρ hρ hρD hρ1 P m T cfg hPcap hUcap
  exact ⟨W, hW, hmass, hdegree⟩

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
