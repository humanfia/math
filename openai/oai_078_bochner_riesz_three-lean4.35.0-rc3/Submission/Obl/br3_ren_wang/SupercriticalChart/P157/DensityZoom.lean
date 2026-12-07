-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/DensityZoom.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Model
import Submission.Lib.BR3ABCTools.WeightedZoomScale

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/DensityZoom.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- Maximal-density selection in a finite metric population, with its actual
radius and its whole mass loss recorded. Balls retain the same exponent. -/
theorem exists_metric_density_zoom {E : Type*} [MetricSpace E]
    (Q : Finset E) (hQ : Q.Nonempty) {δ β : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
    (hdiam : Metric.diam (Q : Set E) ≤ 1) :
    ∃ (A : Finset E) (a : E) (R : ℝ), A ⊆ Q ∧ a ∈ A ∧ δ ≤ R ∧ R ≤ 1 ∧
      (Q.card : ℝ) * R ^ β ≤ (A.card : ℝ) ∧
      (∀ x ∈ A, dist x a ≤ R) ∧
      ∀ (z : E) (r : ℝ), δ ≤ r →
        ((A.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          (2 * r / R) ^ β * A.card := by
  classical
  let rad (S : Finset E) := max δ (Metric.diam (S : Set E))
  let density (S : Finset E) := (S.card : ℝ) / (rad S) ^ β
  have hrad (S : Finset E) : 0 < rad S := hδ.trans_le (le_max_left _ _)
  have hrad1 (S : Finset E) (hSQ : S ⊆ Q) : rad S ≤ 1 := by
    refine max_le hδ1 (Metric.diam_le_of_forall_dist_le zero_le_one ?_)
    intro x hx y hy
    exact (Metric.dist_le_diam_of_mem Q.finite_toSet.isBounded (hSQ hx) (hSQ hy)).trans hdiam
  obtain ⟨A, hA, hmax⟩ := Q.powerset.exists_max_image density ⟨∅, by simp⟩
  have hAQ : A ⊆ Q := Finset.mem_powerset.mp hA
  have hmax' (S : Finset E) (hSQ : S ⊆ Q) : density S ≤ density A :=
    hmax S (Finset.mem_powerset.mpr hSQ)
  have hQbase : (Q.card : ℝ) ≤ density Q := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hrad Q) _)).mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Real.rpow_le_one (hrad Q).le (hrad1 Q (Finset.Subset.refl _)) hβ)
  have hretain : (Q.card : ℝ) * (rad A) ^ β ≤ A.card :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (hrad A) _)).mp
      (hQbase.trans (hmax' Q (Finset.Subset.refl _)))
  have hAne : A.Nonempty := Finset.card_pos.mp (by
    have hQpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
    have hApos : (0 : ℝ) < A.card :=
      (mul_pos hQpos (Real.rpow_pos_of_pos (hrad A) _)).trans_le hretain
    exact_mod_cast hApos)
  obtain ⟨a, ha⟩ := hAne
  refine ⟨A, a, rad A, hAQ, ha, le_max_left _ _, hrad1 A hAQ, hretain, ?_, ?_⟩
  · intro x hx
    exact (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx ha).trans (le_max_right _ _)
  · intro z r hδr
    have hr : 0 < r := hδ.trans_le hδr
    let S := A.filter (fun x => dist x z ≤ r)
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hradS : rad S ≤ 2 * r := by
      apply max_le (by linarith)
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      calc dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
        _ ≤ 2 * r := by
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          linarith
    have hh : (S.card : ℝ) ≤ density A * (rad S) ^ β :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (hrad S) _)).mp (hmax' S (hSA.trans hAQ))
    calc
      _ ≤ density A * (rad S) ^ β := hh
      _ ≤ density A * (2 * r) ^ β := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hrad S).le hradS hβ) (by dsimp [density]; positivity)
      _ = (2 * r / rad A) ^ β * A.card := by
        rw [Real.div_rpow (by positivity) (hrad A).le]
        dsimp [density]
        ring

/-- A rich subpopulation admits a metric density zoom below the original
Frostman exponent. Its retained resolution pays for both input tolerance and
the original mass of the subpopulation. -/
theorem exists_rich_metric_density_zoom {δ η d β t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β) (hgap : β < d)
    (P Q : Finset Plane) (hP : P.Nonempty) (hQP : Q ⊆ P)
    (hdiam : Metric.diam (Q : Set Plane) ≤ 1)
    (hNC : Submission.Lib.BR3Incidence.Nonconcentrated δ d (δ ^ (-η)) P)
    (hrich : δ ^ t * P.card ≤ (Q.card : ℝ)) :
    ∃ (A : Finset Plane) (a : Plane) (R : ℝ), A ⊆ Q ∧ a ∈ A ∧ δ ≤ R ∧ R ≤ 1 ∧
      δ ^ t * R ^ β * P.card ≤ (A.card : ℝ) ∧
      δ / R ≤ δ ^ (1 - (η + t) / (d - β)) ∧
      (∀ x ∈ A, dist x a ≤ R) ∧
      ∀ (z : Plane) (r : ℝ), δ ≤ r →
        ((A.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          (2 * r / R) ^ β * A.card := by
  classical
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hQpos : (0 : ℝ) < Q.card := (mul_pos (Real.rpow_pos_of_pos hδ _) hPpos).trans_le hrich
  have hQne : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQpos)
  obtain ⟨A, a, R, hAQ, ha, hδR, hR1, hretain, hrad, hcounts⟩ :=
    exists_metric_density_zoom Q hQne hδ hδ1 hβ hdiam
  have hR : 0 < R := hδ.trans_le hδR
  have hmass : δ ^ t * R ^ β * P.card ≤ (A.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hrich (Real.rpow_nonneg hR.le β)
    exact (by nlinarith : δ ^ t * R ^ β * P.card ≤ (Q.card : ℝ) * R ^ β).trans hretain
  have hupper : (A.card : ℝ) ≤ δ ^ (-η) * R ^ d * P.card := by
    have hsub : A ⊆ P.filter (fun x => dist x a ≤ R) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hQP (hAQ hx), hrad x hx⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hNC a R hδR hR1)
  have hscale := Submission.Lib.BR3ABCTools.mesh_bound_of_weighted_density hδ hR hgap
    (M := (A.card : ℝ) / P.card)
    ((le_div_iff₀ hPpos).mpr (by nlinarith [hmass]))
    ((div_le_iff₀ hPpos).mpr hupper)
  exact ⟨A, a, R, hAQ, ha, hδR, hR1, hmass, hscale, hrad, hcounts⟩

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
