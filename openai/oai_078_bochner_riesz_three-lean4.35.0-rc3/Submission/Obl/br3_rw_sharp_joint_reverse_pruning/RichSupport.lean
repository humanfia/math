/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/RichSupport.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarseDense
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CoarseBudget
import Submission.Obl.br3_weighted_graph_separation.Scales

/-!
# Coarse cells with unusually many supporting points

The original-pair R estimate controls their actual retained incidence mass.
The point set after row selection is measured with its original cell masses.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

/-- A dense retained graph contradicts the degree bound for a family of
coarse cells, when the displayed scalar threshold is strict. -/
theorem rich_coarse_mass_lt {ρ h η s d ηc c b q Λ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρh : ρ ≤ h) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hq : 0 < q) (hΛ : 0 < Λ)
    (hloss : 256 * ρ ^ (-η) / q ≤ (3 * h) ^ (-ηc))
    (hthreshold : 32 < c * (3 * h) ^ b * q * Λ)
    (hB : ∀ (Pc : Finset Plane) (mc : ℕ) (Tc : Plane → Finset Plane),
      Cfg (3 * h) ηc s d Pc mc Tc →
        c * (3 * h) ^ b * mc ≤ ((Pc.biUnion Tc).card : ℝ))
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hcfg : Cfg ρ η s d P m T)
    (hregP : ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => grid h z = grid h x)).card =
        (P.filter (fun z => grid h z = grid h y)).card)
    (hregT : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => grid h z = grid h l)).card =
        ((T y).filter (fun z => grid h z = grid h l')).card)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) (H : Finset (ℤ × ℤ))
    (hH : H ⊆ (P.biUnion T).image (grid h))
    (hheavy : ∀ v ∈ H, Λ * P.card ≤ ((tubeSupport P T (grid h) v).card : ℝ)) :
    (∑ x ∈ P, ((((T x).image (grid h)) ∩ H).card : ℝ)) <
      q * (P.card : ℝ) * ((T x₀).image (grid h)).card := by
  classical
  have hm := hcfg.2.2.2.2.1
  have hT := hcfg.2.2.2.2.2
  have hcount x (hx : x ∈ P) : ((T x).image (grid h)).card =
      ((T x₀).image (grid h)).card :=
    fibre_image_card_eq hm (fun y hy => (hT y hy).1) hregT hx hx₀
  let F := ((T x₀).image (grid h)).card
  have hF : 0 < F := by
    apply card_pos.mpr
    apply Nonempty.image
    apply card_pos.mp
    rw [(hT x₀ hx₀).1]
    exact hm
  have hcard := coarse_heavy_card_bound P T (grid h) hcfg.1 F hcount H hH Λ hheavy
  by_contra hnot
  have hmass : q * (P.card : ℝ) * ((T x₀).image (grid h)).card ≤
      ∑ x ∈ P, ((((T x).image (grid h)) ∩ H).card : ℝ) := le_of_not_gt hnot
  have hdense := coarse_dense_cfg_bound hρ hρ1 hρh hη hs hs2 hd hd2 hc hq hloss
    hB P m T hcfg hregP hregT hx₀ H hmass
  have hprod : (c * (3 * h) ^ b * q * Λ) * ((F : ℝ) / 32) ≤ F := by
    calc
      _ = (c * (3 * h) ^ b * (q * F / 32)) * Λ := by ring
      _ ≤ (H.card : ℝ) * Λ := mul_le_mul_of_nonneg_right hdense hΛ.le
      _ ≤ F := hcard
  have hstrict := mul_lt_mul_of_pos_right hthreshold
    (by positivity : (0 : ℝ) < (F : ℝ) / 32)
  have hFlt : (F : ℝ) < (c * (3 * h) ^ b * q * Λ) * ((F : ℝ) / 32) := by
    convert hstrict using 1; ring
  exact (not_lt_of_ge hprod) hFlt

/-- The actual coarse cells whose supporting point populations exceed the
chosen `h^t` allowance. -/
noncomputable def richCoarseCells (P : Finset Plane) (T : Plane → Finset Plane)
    (ρ h eps t : ℝ) : Finset (ℤ × ℤ) :=
  ((P.biUnion T).image (grid h)).filter (fun v =>
    ρ ^ (-eps) * h ^ t * P.card < ((tubeSupport P T (grid h) v).card : ℝ))

/-- Any fixed power allowance in coarse support richness discards only a
smaller fixed power of the actual coarse incidence mass. All choices precede
the mesh and block length. -/
theorem rich_coarse_support_mass {s d t eps ζ : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (heps : 0 < eps) (hζ : 0 < ζ) (hR : RWBound s d t) :
    ∃ τ η D : ℝ, 0 < τ ∧ 0 < η ∧ 0 < D ∧
      ∀ ρ h : ℝ, 0 < ρ → ρ < D → ρ < 1 → ρ ≤ h → h ≤ ρ ^ ζ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid h z = grid h x)).card =
            (P.filter (fun z => grid h z = grid h y)).card) →
        (∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid h z = grid h l)).card =
            ((T y).filter (fun z => grid h z = grid h l')).card) →
        ∀ x₀ ∈ P,
          (∑ x ∈ P, ((((T x).image (grid h)) ∩ richCoarseCells P T ρ h eps t).card : ℝ)) <
            ρ ^ τ * (P.card : ℝ) * ((T x₀).image (grid h)).card := by
  classical
  let α := eps / 4
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ηc, Dr, c, hηc, hDr, hc, hbound⟩ := hR α hα
  let τ := min (eps / 8) (ζ * ηc / 8)
  let η := τ
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hη : 0 < η := hτ
  have hτeps : τ ≤ eps / 8 := min_le_left _ _
  have hτζ : τ ≤ ζ * ηc / 8 := min_le_right _ _
  have hreserve : 0 < ζ * ηc - (η + τ) := by dsimp [η]; nlinarith
  have hgain : 0 < eps - τ - α := by dsimp [α]; linarith
  let a := c * (3 : ℝ) ^ (-t + α)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hreserve
      (show 0 < 256 * (3 : ℝ) ^ ηc by positivity)
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζ
      (show 0 < 6 / Dr by positivity)
  obtain ⟨D₃, hD₃, hsmall₃⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hgain
      (show 0 < 64 / a by positivity)
  refine ⟨τ, η, min D₁ (min D₂ D₃), hτ, hη, by positivity, ?_⟩
  intro ρ h hρ hρD hρ1 hρh hhζ P m T hcfg hregP hregT x₀ hx₀
  have hh : 0 < h := hρ.trans_le hρh
  have hsmall1 := hsmall₁ ρ hρ (hρD.trans_le (min_le_left _ _))
  have hsmall2 := hsmall₂ ρ hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall3 := hsmall₃ ρ hρ
    (hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hscale : 3 * h < Dr := by
    have h6 : 6 * ρ ^ ζ ≤ Dr := by
      apply (div_le_one hDr).mp
      convert hsmall2 using 1; ring
    nlinarith
  have hloss : 256 * ρ ^ (-η) / ρ ^ τ ≤ (3 * h) ^ (-ηc) := by
    have hbudget := coarse_power_tolerance hρ hh hηc.le hhζ hsmall1
    calc
      _ = 256 * ρ ^ (-(η + τ)) := by
        rw [show -(η + τ) = -η - τ by ring, Real.rpow_sub hρ]
        ring
      _ ≤ _ := hbudget
  have hthreshold : 32 < c * (3 * h) ^ (-t + α) * ρ ^ τ * (ρ ^ (-eps) * h ^ t) := by
    have h64 : 64 ≤ a * ρ ^ (-(eps - τ - α)) := by
      have hp := mul_le_mul_of_nonneg_right hsmall3
        (Real.rpow_nonneg hρ.le (-(eps - τ - α)))
      have hcancel : ρ ^ (eps - τ - α) * ρ ^ (-(eps - τ - α)) = 1 := by
        rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
      have hquot : 64 / a ≤ ρ ^ (-(eps - τ - α)) := by
        simpa only [mul_assoc, hcancel, mul_one, one_mul] using hp
      simpa only [mul_comm] using (div_le_iff₀ ha).mp hquot
    have hpower : ρ ^ α ≤ h ^ α := Real.rpow_le_rpow hρ.le hρh hα.le
    have hfactor : c * (3 * h) ^ (-t + α) * ρ ^ τ * (ρ ^ (-eps) * h ^ t) =
        a * h ^ α * ρ ^ (τ - eps) := by
      rw [Real.mul_rpow (by norm_num) hh.le]
      calc
        _ = a * (h ^ (-t + α) * h ^ t) * (ρ ^ τ * ρ ^ (-eps)) := by dsimp [a]; ring
        _ = _ := by
          rw [← Real.rpow_add hh, ← Real.rpow_add hρ]
          rw [show -t + α + t = α by ring, show τ + -eps = τ - eps by ring]
    rw [hfactor]
    have hmon : a * ρ ^ (-(eps - τ - α)) ≤ a * h ^ α * ρ ^ (τ - eps) := by
      calc
        _ = a * ρ ^ α * ρ ^ (τ - eps) := by
          calc
            _ = a * (ρ ^ α * ρ ^ (τ - eps)) := by
              congr 1
              rw [← Real.rpow_add hρ]
              congr 1
              ring
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpower ha.le) (Real.rpow_nonneg hρ.le _)
    exact (by norm_num : (32 : ℝ) < 64).trans_le (h64.trans hmon)
  exact rich_coarse_mass_lt hρ hρ1.le hρh hη.le hs hs2 hd hd2 hc.le
    (Real.rpow_pos_of_pos hρ τ) (by positivity : 0 < ρ ^ (-eps) * h ^ t)
    hloss hthreshold (hbound (3 * h) (by positivity) hscale) P m T hcfg hregP hregT hx₀
    (richCoarseCells P T ρ h eps t) (filter_subset _ _)
    (fun v hv => (mem_filter.mp hv).2.le)

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
