/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/DenseLocalEstimate.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.ArbitraryLocalEstimate
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.DenseSubfibers

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Equal-size subfibers preserve a configuration with exactly the
normalization cost of their cardinality ratio. -/
theorem Configuration.subfibers {δ η η' s d : ℝ} {m n : ℕ}
    {P : Finset Plane} {T V : Plane → Finset Plane}
    (hcfg : Configuration δ η s d m P T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : η ≤ η') (hV : ∀ x ∈ P, V x ⊆ T x ∧ (V x).card = n)
    (hloss : δ ^ (-η) * m ≤ δ ^ (-η') * n) :
    Configuration δ η' s d n P V := by
  classical
  have hweak := hcfg.weaken hδ hδ1 hη le_rfl le_rfl
  apply Configuration.of_frozen hcfg.nonempty hcfg.point_bound hcfg.point_sep hweak.point_nc
  intro x hx
  obtain ⟨hVT, hVcard⟩ := hV x hx
  refine ⟨hVcard, (fun l hl => hcfg.line_bound x hx l (hVT hl)),
    (fun l hl l' hl' hne => hcfg.line_sep x hx l (hVT hl) l' (hVT hl') hne), ?_,
    (fun l hl => hcfg.incident x hx l (hVT hl))⟩
  apply nonconcentrated_subset_card (hcfg.line_nc x hx) hδ hVT
  simpa only [hcfg.card_eq x hx, hVcard] using hloss

/-- Cardinality transfer for retaining a small positive power of a
population. The factor two is kept for the degree selection. -/
theorem power_density_transfer {δ ε A B : ℝ} (hδ : 0 < δ)
    (h : (δ ^ ε / 2) * A ≤ B) :
    δ ^ (-ε) * A ≤ (2 * δ ^ (-(2 * ε))) * B := by
  have heq : δ ^ (-(2 * ε)) * δ ^ ε = δ ^ (-ε) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 2 * δ ^ (-(2 * ε)))
  nlinarith only [hh, congrArg (fun z : ℝ => z * A) heq]

/-- A local incidence bound survives an arbitrary dense subrelation of
the original fibers. This is the form needed when deleting lines with
too many visits to a spatial cell. -/
theorem IncidenceBound.dense_local_estimate {s d b κ α : ℝ}
    (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ δ R r : ℝ, 0 < δ → δ < D → 0 < R → R ≤ 1 →
        0 < r → r ≤ 1 → R * r = δ → R ≤ δ ^ κ →
      ∀ (P Q : Finset Plane) (T W : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T → Q ⊆ P → Q.Nonempty →
        ∀ q : Plane, |q 0| ≤ 1 →
        (∀ x ∈ Q, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
        (P.card : ℝ) ≤ δ ^ (-η) * r ^ (-d) * Q.card →
        (∀ x ∈ Q, W x ⊆ T x) →
        δ ^ η * (Q.card : ℝ) * m ≤ ∑ x ∈ Q, ((W x).card : ℝ) →
        c * R ^ (-b + α) * m ≤ ((Q.biUnion W).card : ℝ) := by
  classical
  obtain ⟨η₁, ε₁, D₁, c₁, hη₁, hε₁, hD₁, hc₁, hlocal⟩ :=
    hG.arbitrary_local_estimate hκ (half_pos hα) hs hs1 hd hd2
  let η := min (η₁ / 4) (min (ε₁ / 4) (κ * α / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηη : η ≤ η₁ / 4 := min_le_left _ _
  have hηε : η ≤ ε₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηα : η ≤ κ * α / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D₂, hD₂, htwo⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg
      (K := 2) hη
  refine ⟨η, min D₁ (min D₂ 1), c₁ / 2, hη, by positivity, half_pos hc₁, ?_⟩
  intro δ R r hδ hδD hR hR1 hr hr1 hscale hRδ P Q T W m hm hcfg hQP hQ
    q hq hbox hpopulation hW hdense
  have hδD₁ : δ < D₁ := hδD.trans_le (min_le_left _ _)
  have hδD₂ : δ < D₂ := hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 :=
    (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have htwo' := htwo δ hδ hδD₂
  have hloss : ∀ p : ℝ, 3 * η ≤ p → 2 * δ ^ (-(2 * η)) ≤ δ ^ (-p) := by
    intro p hp
    calc
      _ ≤ δ ^ (-η) * δ ^ (-(2 * η)) :=
        mul_le_mul_of_nonneg_right htwo' (by positivity)
      _ = δ ^ (-(3 * η)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (-p) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  obtain ⟨S, n, V, hSQ, hS, hScard, hn, hnm, hdegree, hVT, hVW⟩ :=
    dense_common_subfibers P Q T W m (Real.rpow_pos_of_pos hδ η) hm hQP hQ hcfg.card_eq hW hdense
  have hfiberLoss : δ ^ (-η) * m ≤ δ ^ (-η₁) * n :=
    (power_density_transfer hδ hdegree).trans
      (mul_le_mul_of_nonneg_right (hloss η₁ (by linarith)) (Nat.cast_nonneg n))
  have hcfgV := hcfg.subfibers hδ hδ1 (by linarith : η ≤ η₁) hVT hfiberLoss
  have hStransfer : δ ^ (-η) * Q.card ≤ δ ^ (-ε₁) * S.card :=
    (power_density_transfer hδ hScard).trans
      (mul_le_mul_of_nonneg_right (hloss ε₁ (by linarith)) (Nat.cast_nonneg _))
  have hSpop : (P.card : ℝ) ≤ δ ^ (-ε₁) * r ^ (-d) * S.card := by
    calc
      _ ≤ r ^ (-d) * (δ ^ (-η) * Q.card) := by nlinarith only [hpopulation]
      _ ≤ r ^ (-d) * (δ ^ (-ε₁) * S.card) :=
        mul_le_mul_of_nonneg_left hStransfer (by positivity)
      _ = _ := by ring
  have hmain := hlocal δ R r hδ hδD₁ hR hR1 hr hr1 hscale hRδ
    P S V n hn hcfgV (hSQ.trans hQP) hS q hq (fun x hx => hbox x (hSQ hx)) hSpop
  have hsubset : S.biUnion V ⊆ Q.biUnion W := by
    intro l hl
    obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hSQ hx, hVW x hx hlx⟩
  have hRa : R ^ (α / 2) ≤ δ ^ η := by
    calc
      _ ≤ (δ ^ κ) ^ (α / 2) := Real.rpow_le_rpow hR.le hRδ (by positivity)
      _ = δ ^ (κ * (α / 2)) := (Real.rpow_mul hδ.le _ _).symm
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hpower : R ^ (-b + α) = R ^ (-b + α / 2) * R ^ (α / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc
    c₁ / 2 * R ^ (-b + α) * m =
        (c₁ / 2 * R ^ (-b + α / 2) * m) * R ^ (α / 2) := by rw [hpower]; ring
    _ ≤ (c₁ / 2 * R ^ (-b + α / 2) * m) * δ ^ η :=
      mul_le_mul_of_nonneg_left hRa (by positivity)
    _ = (c₁ * R ^ (-b + α / 2)) * (δ ^ η / 2 * m) := by ring
    _ ≤ (c₁ * R ^ (-b + α / 2)) * n :=
      mul_le_mul_of_nonneg_left hdegree (by positivity)
    _ ≤ ((S.biUnion V).card : ℝ) := hmain
    _ ≤ ((Q.biUnion W).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
