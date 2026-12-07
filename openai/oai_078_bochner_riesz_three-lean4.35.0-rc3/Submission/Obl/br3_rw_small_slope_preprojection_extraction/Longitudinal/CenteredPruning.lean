/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CenteredPruning.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CenteredCells
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalDegreePruning

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- Lower centered-ball populations suffice for simultaneous local line
degree control. Cells are constructed from separated centers; no lower
population is required for the original floor bins. -/
theorem IncidenceBound.prune_centered_cell_degrees {J : Type*}
    {s d b κ α : ℝ} (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η D A : ℝ, 0 < η ∧ 0 < D ∧ 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T →
        (∀ x ∈ P, ∀ u : ℝ, δ ≤ u → u ≤ 1 →
          δ ^ η * u ^ d * P.card ≤
            ((P.filter (fun y => dist y x ≤ u)).card : ℝ)) →
      ∀ (K : Finset J) (r : J → ℝ), (∀ k, 0 < r k) →
        (∀ k ∈ K, 3 * δ ≤ r k ∧ r k ≤ 1 ∧ δ / r k ≤ δ ^ κ) →
      ∃ (S : J → Finset Plane) (cell : J → Plane → Plane)
          (W : Plane → Finset Plane),
        (∀ k, S k ⊆ P ∧ (S k).Nonempty ∧
          (∀ q ∈ S k, ∀ q' ∈ S k, q ≠ q' → r k ≤ dist q q') ∧
          (∀ x, cell k x ∈ S k) ∧
          (∀ x ∈ P, dist x (cell k x) ≤ r k) ∧
          (∀ q ∈ S k, ∀ x ∈ P, dist x q ≤ r k / 3 → cell k x = q) ∧
          P.image (cell k) = S k) ∧
        (∀ x ∈ P, W x ⊆ T x) ∧
        (1 - (K.card : ℝ) * δ ^ η) * (P.card : ℝ) * m ≤
          ∑ x ∈ P, ((W x).card : ℝ) ∧
        ∀ k ∈ K, ∀ q ∈ S k, ∀ l : Plane,
          (((P.filter (fun x => cell k x = q)).filter
            (fun x => l ∈ W x)).card : ℝ) ≤
              A * (P.filter (fun x => cell k x = q)).card *
                (δ / r k) ^ (b - α) := by
  classical
  obtain ⟨η₀, D₀, A, hη₀, hD₀, hA, hprune⟩ :=
    hG.prune_local_cell_degrees (J := J) (B := Plane) hκ hα hs hs1 hd hd2
  let η := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  obtain ⟨D₁, hD₁, hnine⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg
      (K := 9) hη
  refine ⟨η, min D₀ (min D₁ 1), A, hη, by positivity, hA, ?_⟩
  intro δ hδ hδD P T m hm hcfg hlower K r hr hscale
  have hδD₀ : δ < D₀ := hδD.trans_le (min_le_left _ _)
  have hδD₁ : δ < D₁ := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 :=
    (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hthree : (3 : ℝ) ^ d ≤ 9 := by
    calc
      _ ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 9 := by norm_num
  have hbudget : (δ ^ η)⁻¹ * (3 : ℝ) ^ d ≤ δ ^ (-η₀) := by
    calc
      _ ≤ δ ^ (-η) * δ ^ (-η) := by
        rw [← Real.rpow_neg hδ.le η]
        exact mul_le_mul_of_nonneg_left
          (hthree.trans (hnine δ hδ hδD₁)) (by positivity)
      _ = δ ^ (-η₀) := by
        rw [← Real.rpow_add hδ]
        congr 1
        dsimp [η]
        ring
  have hpart := fun k => exists_centered_partition P hcfg.nonempty (hr k)
  choose S cell hSP hS hsep hcell houter hinner himage using hpart
  have hpopulation : ∀ k ∈ K, ∀ q ∈ P.image (cell k),
      (P.card : ℝ) ≤ δ ^ (-η₀) * (r k) ^ (-d) *
        (P.filter (fun x => cell k x = q)).card := by
    intro k hk q hq
    have hqS : q ∈ S k := by simpa only [himage k] using hq
    apply population_comparison_of_inner_ball (hr k)
      (Real.rpow_pos_of_pos hδ η) (hinner k q hqS)
      (hlower q (hSP k hqS) (r k / 3)
        (by have := (hscale k hk).1; linarith)
        (by have := (hscale k hk).2.1; linarith)) hbudget
  have hbox : ∀ k ∈ K, ∀ q ∈ P.image (cell k), |q 0| ≤ 1 ∧
      ∀ x ∈ P, cell k x = q →
        |x 0 - q 0| ≤ r k ∧ |x 1 - q 1| ≤ r k := by
    intro k hk q hq
    have hqS : q ∈ S k := by simpa only [himage k] using hq
    refine ⟨(hcfg.point_bound q (hSP k hqS)).1, ?_⟩
    intro x hx hxq
    have hdist : dist x q ≤ r k := by simpa only [hxq] using houter k x hx
    constructor
    · exact (show |x 0 - q 0| ≤ dist x q by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x q (0 : Fin 2)).trans hdist
    · exact (show |x 1 - q 1| ≤ dist x q by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x q (1 : Fin 2)).trans hdist
  obtain ⟨W, hWT, hmass, hdegree⟩ :=
    hprune δ hδ hδD₀ P T m hm
      (hcfg.weaken hδ hδ1 (by dsimp [η]; linarith) le_rfl le_rfl)
      K (fun k => δ / r k) r cell (fun _ q => q) (by
        intro k hk
        refine ⟨div_pos hδ (hr k), ?_, hr k, (hscale k hk).2.1, ?_, (hscale k hk).2.2⟩
        · exact (div_le_one₀ (hr k)).mpr (by have := (hscale k hk).1; linarith)
        · exact div_mul_cancel₀ δ (hr k).ne') hbox hpopulation
  refine ⟨S, cell, W, (fun k => ⟨hSP k, hS k, hsep k, hcell k,
    houter k, hinner k, himage k⟩), hWT, ?_, ?_⟩
  · apply le_trans _ hmass
    have hp : δ ^ η₀ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [η]; linarith)
    gcongr
  · intro k hk q hq l
    exact hdegree k hk q (by simpa only [himage k] using hq) l

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
