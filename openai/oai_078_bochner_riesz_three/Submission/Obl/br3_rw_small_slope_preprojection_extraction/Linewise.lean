import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Interface
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LongitudinalPruning
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.RichRightPruning

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction

open Finset

theorem IncidenceData.to_longitudinal {ρ η s d : ℝ} {P : Finset Plane}
    {m : ℕ} {T : Plane → Finset Plane} (H : IncidenceData ρ η s d P m T) :
    Longitudinal.Configuration ρ η s d m P T :=
  Longitudinal.Configuration.of_frozen H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2

theorem IncidenceBound.to_longitudinal {s d t : ℝ} (H : IncidenceBound s d t) :
    Longitudinal.IncidenceBound s d t := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, Hbound⟩ := H α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T hm hcfg
  apply Hbound ρ hρ hρD P m T
  refine ⟨hcfg.nonempty, hcfg.point_bound, hcfg.point_sep, hcfg.point_nc, hm, ?_⟩
  intro x hx
  exact ⟨hcfg.card_eq x hx, hcfg.line_bound x hx, hcfg.line_sep x hx,
    hcfg.line_nc x hx, hcfg.incident x hx⟩

/-- The local incidence pruning is compatible with an arbitrarily small
positive excess in the original union count. Every used line is measured
against its actual retained pin set. -/
theorem linewise_relation {s d t h : ℝ} (H : IncidenceBound s d t)
    (hh : 0 < h) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (htd : t ≤ d) :
    ∃ η ξ D : ℝ, 0 < η ∧ 0 < ξ ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        IncidenceData δ η s d P m T → LowerPopulation δ η d P →
        ((P.biUnion T).card : ℝ) ≤ δ ^ (-(t + ξ)) * m →
      ∃ V : Plane → Finset Plane,
        (∀ x ∈ P, V x ⊆ T x) ∧
        (1 / 2 : ℝ) * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((V x).card : ℝ) ∧
        ∀ l ∈ P.biUnion V, ∀ z u : ℝ, Real.sqrt δ ≤ u → u ≤ 1 →
          ((P.filter (fun x => l ∈ V x ∧ |x 0 - z| ≤ u)).card : ℝ) ≤
            δ ^ (-h) * u ^ (d - t) * (P.filter (fun x => l ∈ V x)).card := by
  classical
  obtain ⟨η, τ, D₀, hη, hτ, hD₀, hprune⟩ :=
    H.to_longitudinal.prune_longitudinal_ball_counts_robust hh hs hs1 hd hd2 ht htd
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      (half_pos hτ) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨η, τ / 2, min D₀ D₁, hη, half_pos hτ, lt_min hD₀ hD₁, ?_⟩
  intro δ hδ hδD P m T hcfg hlower hU
  obtain ⟨W, hWT, hmass, hcounts⟩ := hprune δ hδ
    (hδD.trans_le (min_le_left _ _)) P T m hcfg.2.2.2.2.1 hcfg.to_longitudinal hlower
  have hWU : ∀ x ∈ P, W x ⊆ P.biUnion T := by
    intro x hx l hl
    exact mem_biUnion.mpr ⟨x, hx, hWT x hx hl⟩
  obtain ⟨J, hJU, hretained, hrich, hfull⟩ :=
    Longitudinal.prune_low_right_degrees P W (P.biUnion T)
      (show 0 ≤ δ ^ (t + τ) * P.card by positivity) hWU
  let V : Plane → Finset Plane := fun x => W x ∩ J
  have hVW : ∀ x ∈ P, V x ⊆ W x := fun _ _ => inter_subset_left
  have hcost : (δ ^ (t + τ) * P.card) * (P.biUnion T).card ≤
      (1 / 4 : ℝ) * (P.card : ℝ) * m := by
    have heq : δ ^ (t + τ) * δ ^ (-(t + τ / 2)) = δ ^ (τ / 2) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ ≤ (δ ^ (t + τ) * P.card) * (δ ^ (-(t + τ / 2)) * m) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = (δ ^ (t + τ) * δ ^ (-(t + τ / 2))) * P.card * m := by ring
      _ = δ ^ (τ / 2) * P.card * m := by rw [heq]
      _ ≤ _ := by
        have hh' := hsmall δ hδ (hδD.trans_le (min_le_right _ _))
        gcongr
  refine ⟨V, fun x hx => (hVW x hx).trans (hWT x hx), ?_, ?_⟩
  · change _ ≤ ∑ x ∈ P, ((W x ∩ J).card : ℝ)
    linarith
  · intro l hl z u hδu hu1
    obtain ⟨x, hx, hlV⟩ := mem_biUnion.mp hl
    have hlJ : l ∈ J := (mem_inter.mp hlV).2
    have hlT : l ∈ T x := hWT x hx (mem_inter.mp hlV).1
    apply hcounts V hVW l ((hcfg.2.2.2.2.2 x hx).2.1 l hlT).1
      ?_ z u hδu hu1
    change δ ^ (t + τ) * P.card ≤ ((P.filter (fun x => l ∈ W x ∩ J)).card : ℝ)
    rw [hfull l hlJ]
    exact hrich l hlJ

end Submission.Obl.br3_rw_small_slope_preprojection_extraction
