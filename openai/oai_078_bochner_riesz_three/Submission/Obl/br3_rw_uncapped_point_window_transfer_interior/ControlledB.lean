/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ControlledB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.RegularB
import Submission.Lib.BR3AffineGain.SamplingCore.Sparse

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane Configuration)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The controlled-point input needs neither exact regularity nor sparse
cardinalities. Simultaneous sampling preserves the union-to-pencil ratio,
and both samplings preserve point-prefix control by inclusion. -/
theorem B.controlled_estimate_real {s d b : ℝ} (h : B s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ψ η D c : ℝ, 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Configuration ρ η s d M P T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ψ, ηB, DB, c, hψ, hηB, hDB, hc, hB⟩ :=
    h.remove_regularity (show 0 < ζ / 2 by positivity)
  obtain ⟨η, DS, hη, hDS, hsample⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.sparse_normalization_real
      s d ηB (ζ / 2) hs hs2 hd hd2 hηB (by positivity)
  refine ⟨ψ, η, min DB DS, c, hψ, hη, lt_min hDB hDS, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM hcfg hprefix
  obtain ⟨Q, U, m', hQP, hQ, hm', hU, hQsize, hmsize, hQnc, hUnc, hratio⟩ :=
    hsample ρ hρ (hρD.trans_le (min_le_right _ _))
      P hcfg.nonempty hcfg.point_bound hcfg.point_sep hcfg.point_nc M T hM
      (fun x hx => ⟨hcfg.card_lower x hx, hcfg.card_upper x hx,
        hcfg.line_bound x hx, hcfg.line_sep x hx, hcfg.line_nc x hx⟩)
  have hcfg' : Cfg ρ ηB s d Q m' U := by
    refine ⟨hQ, fun x hx => hcfg.point_bound x (hQP hx),
      fun x hx y hy hxy => hcfg.point_sep x (hQP hx) y (hQP hy) hxy,
      hQnc, hm', ?_⟩
    intro x hx
    exact ⟨(hU x hx).2,
      fun l hl => hcfg.line_bound x (hQP hx) l ((hU x hx).1 hl),
      fun l hl l' hl' hll' => hcfg.line_sep x (hQP hx) l ((hU x hx).1 hl)
        l' ((hU x hx).1 hl') hll',
      hUnc x hx, fun l hl => hcfg.incident x (hQP hx) l ((hU x hx).1 hl)⟩
  have hprefix' : BinaryPrefixes ρ ψ d Q := by
    intro k
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.image_subset_image (f := blockGrid 1 k) hQP))).trans (hprefix k)
  have hgain := hB ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    Q m' U hcfg' hQsize hmsize hprefix'
  have hp : 0 < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hpower : ρ ^ (-b + ζ / 2) * ρ ^ (ζ / 2) = ρ ^ (-b + ζ) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hinverse : ρ ^ (ζ / 2) * ρ ^ (-(ζ / 2)) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    c * ρ ^ (-b + ζ) * M * m' =
        (ρ ^ (ζ / 2) * M) * (c * ρ ^ (-b + ζ / 2) * m') := by
      rw [← hpower]
      ring
    _ ≤ (ρ ^ (ζ / 2) * M) * ((Q.biUnion U).card : ℝ) :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    _ = ρ ^ (ζ / 2) * (((Q.biUnion U).card : ℝ) * M) := by ring
    _ ≤ ρ ^ (ζ / 2) *
        (ρ ^ (-(ζ / 2)) * ((P.biUnion T).card : ℝ) * m') :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ((P.biUnion T).card : ℝ) * m' := by
      calc
        _ = (ρ ^ (ζ / 2) * ρ ^ (-(ζ / 2))) *
            (((P.biUnion T).card : ℝ) * m') := by ring
        _ = _ := by rw [hinverse, one_mul]

/-- Equal integer pencils are a special case of controlled-point transfer. -/
theorem B.controlled_estimate {s d b : ℝ} (h : B s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ψ η D c : ℝ, 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨ψ, η, D, c, hψ, hη, hD, hc, hbound⟩ :=
    h.controlled_estimate_real hs hs2 hd hd2 hζ
  refine ⟨ψ, η, D, c, hψ, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hprefix
  exact hbound ρ hρ hρD hρ1 P m T (Nat.cast_pos.mpr hcfg.2.2.2.2.1)
    hcfg.configuration hprefix

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
