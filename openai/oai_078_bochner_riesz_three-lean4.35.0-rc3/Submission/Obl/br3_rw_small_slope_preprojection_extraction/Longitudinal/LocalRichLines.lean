/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LocalRichLines.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.DenseLocalEstimate
import Submission.Obl.br3_bourgain_subset_projection.SumProduct02

/-!
# Local line richness from an incidence exponent

Lines with more than the predicted number of visits to one cell carry
only a small fraction of its incidences. The proof uses the incidence
bound on a dense subrelation, rather than assuming that all local line
degrees are already comparable.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- A local estimate at every dense subrelation excludes a large
incidence mass on lines whose local degrees are too high. The population
and suffix hypotheses are exactly those of the local estimate. -/
theorem IncidenceBound.few_rich_local_edges {s d b κ α : ℝ}
    (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η D K : ℝ, 0 < η ∧ 0 < D ∧ 0 < K ∧
      ∀ δ R r : ℝ, 0 < δ → δ < D → 0 < R → R ≤ 1 →
        0 < r → r ≤ 1 → R * r = δ → R ≤ δ ^ κ →
      ∀ (P Q : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T → Q ⊆ P → Q.Nonempty →
        ∀ q : Plane, |q 0| ≤ 1 →
        (∀ x ∈ Q, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
        (P.card : ℝ) ≤ δ ^ (-η) * r ^ (-d) * Q.card →
        ∀ H : Finset Plane,
        (∀ l ∈ H, K * Q.card * R ^ (b - α) ≤
          ((Q.filter (fun x => l ∈ T x)).card : ℝ)) →
        (∑ x ∈ Q, ((T x ∩ H).card : ℝ)) < δ ^ η * (Q.card : ℝ) * m := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hdense⟩ :=
    hG.dense_local_estimate hκ hα hs hs1 hd hd2
  refine ⟨η, D, 2 / c, hη, hD, by positivity, ?_⟩
  intro δ R r hδ hδD hR hR1 hr hr1 hscale hRδ P Q T m hm hcfg hQP hQ
    q hq hbox hpopulation H hheavy
  by_contra hnot
  have hmass : δ ^ η * (Q.card : ℝ) * m ≤ ∑ x ∈ Q, ((T x ∩ H).card : ℝ) :=
    le_of_not_gt hnot
  have hbound := hdense δ R r hδ hδD hR hR1 hr hr1 hscale hRδ
    P Q T (fun x => T x ∩ H) m hm hcfg hQP hQ q hq hbox hpopulation
      (fun _ _ => Finset.inter_subset_left) hmass
  have hsub : Q.biUnion (fun x => T x ∩ H) ⊆ H := by
    intro l hl
    obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_inter.mp hlx).2
  have hHlower : c * R ^ (-b + α) * m ≤ (H.card : ℝ) :=
    hbound.trans (by exact_mod_cast Finset.card_le_card hsub)
  let L := (2 / c) * Q.card * R ^ (b - α)
  have hL : 0 < L := by dsimp [L]; exact mul_pos (mul_pos (by positivity)
    (Nat.cast_pos.mpr hQ.card_pos)) (Real.rpow_pos_of_pos hR _)
  have hcount : L * H.card ≤ (Q.card : ℝ) * m := by
    calc
      _ = ∑ _l ∈ H, L := by simp [mul_comm]
      _ ≤ ∑ l ∈ H, ((Q.filter (fun x => l ∈ T x)).card : ℝ) :=
        Finset.sum_le_sum hheavy
      _ = ∑ x ∈ Q, ((T x ∩ H).card : ℝ) := by
        have hh := Submission.Obl.br3_bourgain_subset_projection.SP.sum_finite_relation_card
          Q H (fun x l => l ∈ T x)
        convert hh.symm using 1 <;>
          (apply Finset.sum_congr rfl; intro x hx; congr 2; ext l;
            simp only [Finset.mem_filter, Finset.mem_inter, and_comm])
      _ ≤ ∑ _x ∈ Q, (m : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left (s₂ := H))).trans_eq
          (hcfg.card_eq x (hQP hx))
      _ = _ := by simp
  have hmul := mul_le_mul_of_nonneg_left hHlower hL.le
  have hcancel : L * (c * R ^ (-b + α) * m) = 2 * ((Q.card : ℝ) * m) := by
    have hpow : R ^ (b - α) * R ^ (-b + α) = 1 := by
      rw [← Real.rpow_add hR]
      ring_nf
      exact Real.rpow_zero _
    dsimp [L]
    calc
      _ = (2 * (Q.card : ℝ) * m) * (R ^ (b - α) * R ^ (-b + α)) := by
        field_simp [hc.ne']
      _ = _ := by rw [hpow, mul_one]; ring
  rw [hcancel] at hmul
  have hpositive : (0 : ℝ) < (Q.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr hQ.card_pos) (Nat.cast_pos.mpr hm)
  linarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
