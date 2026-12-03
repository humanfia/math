/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/Bound.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.CoarseGen
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.Rescale

/-!
# The R bound inside a rescaled point cell

Points `S` of a configuration lying in the square of side `w` centred at `z`, with
`#S ≥ λ w^d #P` (no point excess at this cell), and arbitrary sub-pencils `L x ⊆ T x`
of size at least `μ`, are rescaled by `ptMap z w` and `lnMap z w`. The rescaled data
satisfy the hypotheses of `coarse_bound_gen` at width `ρ/(2w)`, so the `R` bound gives a
lower bound for the number of occupied `h`-cells of the rescaled lines.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- The `R` bound applied to a rescaled point cell. -/
theorem localized_bound {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η w h A lam μ m : ℝ} {J : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hρw : ρ ≤ w) (hw4 : w ≤ 1 / 4)
    (hδh : ρ / (2 * w) ≤ h) (h3 : 3 * h < ρa)
    (hJ : 1 ≤ J) (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (hlam : 0 < lam) (hμ : 0 < μ)
    (hAP : 4 * ρ ^ (-η) / lam ≤ A) (hAL : 13 * ρ ^ (-η) * m / μ ≤ A) (hA1 : 1 ≤ A)
    (z : Plane) (hz : |z 0| ≤ 2)
    (P : Finset Plane)
    (hPfrost : ∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (S : Finset Plane) (hSP : S ⊆ P) (hSne : S.Nonempty)
    (hScell : ∀ x ∈ S, |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2)
    (hSmass : lam * w ^ d * P.card ≤ S.card)
    (hScard : S.card < 2 ^ J)
    (L : Plane → Finset Plane)
    (hL : ∀ x ∈ S, (L x).card < 2 ^ J ∧ μ ≤ (L x).card ∧ ((L x).card : ℝ) ≤ m ∧
      (∀ l ∈ L x, |l 0| ≤ 1) ∧
      (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((L x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
      (∀ l ∈ L x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) :
    ca * (3 * h) ^ (-b + α) / (128 * J * A * h ^ s) ≤
      ((((S.biUnion L).image (lnMap z w)).image (cell h)).card : ℝ) := by
  classical
  have hw : 0 < w := hρ.trans_le hρw
  have hw2 : 0 < 2 * w := by positivity
  have hδ : 0 < ρ / (2 * w) := by positivity
  have hρη : 1 ≤ ρ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  -- the rescaled data
  let P' := S.image (ptMap z w)
  let L' : Plane → Finset Plane := fun p => (L (ptInv z w p)).image (lnMap z w)
  let V := (S.biUnion L).image (lnMap z w)
  have hL'x : ∀ x ∈ S, L' (ptMap z w x) = (L x).image (lnMap z w) := by
    intro x _
    simp only [L', ptInv_ptMap hw]
  have hP'card : P'.card = S.card := Finset.card_image_of_injective _ (ptMap_injective hw)
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  -- point counts of the rescaled cell
  have hP'frost : ∀ (c : Plane) (r : ℝ), ρ / (2 * w) ≤ r →
      ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤ A * r ^ d * P'.card := by
    intro c r hr
    have hr0 : 0 < r := hδ.trans_le hr
    rw [hP'card]
    have hcount : ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤
        ((S.filter (fun x => dist x (ptInv z w c) ≤ 2 * w * r)).card : ℝ) := by
      have hsub : P'.filter (fun p => dist p c ≤ r) ⊆
          (S.filter (fun x => dist x (ptInv z w c) ≤ 2 * w * r)).image (ptMap z w) := by
        intro p hp
        obtain ⟨hpP', hpc⟩ := Finset.mem_filter.mp hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpP'
        apply Finset.mem_image_of_mem
        refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        calc dist x (ptInv z w c) ≤ 2 * w * dist (ptMap z w x) c := dist_ptInv_le hw x c
          _ ≤ 2 * w * r := mul_le_mul_of_nonneg_left hpc hw2.le
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    by_cases hbig : 2 * w * r ≤ 1
    · have hρr : ρ ≤ 2 * w * r := by
        rw [div_le_iff₀ hw2] at hr
        linarith
      have hPf := hPfrost (ptInv z w c) (2 * w * r) hρr hbig
      have hsubP : ((S.filter (fun x => dist x (ptInv z w c) ≤ 2 * w * r)).card : ℝ) ≤
          ((P.filter (fun x => dist x (ptInv z w c) ≤ 2 * w * r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSP)
      have h2d : (2 * w * r) ^ d ≤ 4 * (w ^ d * r ^ d) := by
        rw [Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow (by norm_num) hw.le]
        have h2 : (2 : ℝ) ^ d ≤ 4 := Submission.Obl.br3_rw_critical_endpoint.Boot.two_rpow_le hd2
        have hwd : 0 ≤ w ^ d := Real.rpow_nonneg hw.le _
        have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr0.le _
        nlinarith [mul_nonneg hwd hrd]
      have hPcard : (P.card : ℝ) ≤ S.card / (lam * w ^ d) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw _
      calc ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤
          ρ ^ (-η) * (2 * w * r) ^ d * P.card := hcount.trans (hsubP.trans hPf)
        _ ≤ ρ ^ (-η) * (4 * (w ^ d * r ^ d)) * (S.card / (lam * w ^ d)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2d (by positivity)) hPcard
            (Nat.cast_nonneg _) (by positivity)
        _ = (4 * ρ ^ (-η) / lam) * r ^ d * S.card := by
          field_simp
        _ ≤ A * r ^ d * S.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hAP (Real.rpow_nonneg hr0.le _)
    · push Not at hbig
      have hr1 : 1 ≤ r := by
        have : 1 < 2 * w * r := hbig
        nlinarith
      have hrd : 1 ≤ r ^ d := Real.one_le_rpow hr1 hd
      calc ((P'.filter (fun p => dist p c ≤ r)).card : ℝ) ≤ (P'.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = S.card := by rw [hP'card]
        _ ≤ A * r ^ d * S.card := by
          have : (1 : ℝ) ≤ A * r ^ d := by nlinarith
          nlinarith
  -- line counts of the rescaled pencils
  have hL'frost : ∀ x ∈ S, ∀ (c : Plane) (r : ℝ), ρ / (2 * w) ≤ r →
      ((((L x).image (lnMap z w)).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ A * r ^ s * μ := by
    intro x hx c r hr
    obtain ⟨-, hμL, hLm, hLbox, hLfrost, hLinc⟩ := hL x hx
    have hr0 : 0 < r := hδ.trans_le hr
    have hcount : ((((L x).image (lnMap z w)).filter (fun l => dist l c ≤ r)).card : ℝ) =
        (((L x).filter (fun l => dist (lnMap z w l) c ≤ r)).card : ℝ) := by
      rw [Finset.filter_image]
      exact_mod_cast Finset.card_image_of_injective _ (lnMap_injective hw)
    rw [hcount]
    by_cases hne : ((L x).filter (fun l => dist (lnMap z w l) c ≤ r)).Nonempty
    · obtain ⟨l₀, hl₀⟩ := hne
      have hl₀c := (Finset.mem_filter.mp hl₀).2
      have hsub : (L x).filter (fun l => dist (lnMap z w l) c ≤ r) ⊆
          (L x).filter (fun l => dist l l₀ ≤ 13 * r) := by
        intro l hl
        obtain ⟨hlL, hlc⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hlL, dist_le_of_lnMap hw hw4 hz hlc hl₀c⟩
      have hsubc := Finset.card_le_card hsub
      have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hLm
      by_cases hsmall : 13 * r ≤ 1
      · have h9 : ρ ≤ 13 * r := by
          have : ρ / (2 * w) ≥ 2 * ρ := by
            rw [ge_iff_le, le_div_iff₀ hw2]; nlinarith
          linarith
        have hf := hLfrost l₀ (13 * r) h9 hsmall
        have h9s : (13 * r) ^ s ≤ 13 * r ^ s := by
          rw [Real.mul_rpow (by norm_num) hr0.le]
          have : (13 : ℝ) ^ s ≤ 13 := by
            calc (13 : ℝ) ^ s ≤ (13 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 13 := by norm_num
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hr0.le _)
        calc (((L x).filter (fun l => dist (lnMap z w l) c ≤ r)).card : ℝ) ≤
            (((L x).filter (fun l => dist l l₀ ≤ 13 * r)).card : ℝ) := by exact_mod_cast hsubc
          _ ≤ ρ ^ (-η) * (13 * r) ^ s * m := hf
          _ ≤ ρ ^ (-η) * (13 * r ^ s) * m := by
            apply mul_le_mul_of_nonneg_right _ hm0
            exact mul_le_mul_of_nonneg_left h9s (by positivity)
          _ = (13 * ρ ^ (-η) * m / μ) * r ^ s * μ := by field_simp
          _ ≤ A * r ^ s * μ := by
            apply mul_le_mul_of_nonneg_right _ hμ.le
            exact mul_le_mul_of_nonneg_right hAL (Real.rpow_nonneg hr0.le _)
      · push Not at hsmall
        have hrs : (1 / 13 : ℝ) ≤ r ^ s := by
          have h19 : (1 / 13 : ℝ) ≤ r := by linarith
          by_cases hr1 : 1 ≤ r
          · have := Real.one_le_rpow hr1 hs
            linarith
          · push Not at hr1
            calc (1 / 13 : ℝ) ≤ r := h19
              _ ≤ r ^ s := Real.self_le_rpow_of_le_one hr0.le hr1.le hs1
        calc (((L x).filter (fun l => dist (lnMap z w l) c ≤ r)).card : ℝ) ≤ ((L x).card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
          _ ≤ m := hLm
          _ ≤ ρ ^ (-η) * m := by nlinarith
          _ = (13 * ρ ^ (-η) * m / μ) * (1 / 13) * μ := by field_simp
          _ ≤ A * r ^ s * μ := by
            apply mul_le_mul_of_nonneg_right _ hμ.le
            exact mul_le_mul hAL hrs (by norm_num) (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le _
      positivity
  -- apply the general coarse bound
  have hmain := coarse_bound_gen (s := s) (d := d) (b := b) (α := α) hs1 hd2 hB hca
    (δ := ρ / (2 * w)) (h := h) (A := A) (μ := μ) (J := J) hδ hδh h3 hA1 hμ hJ hloss P'
    (hSne.image _)
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact ptMap_box hw (hScell x hx))
    (by rw [hP'card]; exact hScard)
    hP'frost L' V
    (by
      intro l hl
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨x, hx, hl₀x⟩ := Finset.mem_biUnion.mp hl₀
      obtain ⟨-, -, -, hLbox, -, hLinc⟩ := hL x hx
      exact lnMap_box hw hρw (hScell x hx) (hLbox l₀ hl₀x) (hLinc l₀ hl₀x))
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hLJ, hμL, hLm, hLbox, hLfrost, hLinc⟩ := hL x hx
      rw [hL'x x hx]
      have hcardimg : ((L x).image (lnMap z w)).card = (L x).card :=
        Finset.card_image_of_injective _ (lnMap_injective hw)
      refine ⟨?_, ?_, ?_, hL'frost x hx, ?_⟩
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hl₀⟩)
      · rw [hcardimg]; exact hLJ
      · rw [hcardimg]; exact hμL
      · intro l hl
        obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
        exact abs_residual_map hw (hLinc l₀ hl₀))
  exact hmain

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
