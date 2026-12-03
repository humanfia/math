/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/Localization.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.CellBound
import Submission.Obl.br3_fixed_shape_cap_standardization.RowPartition

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization (row_partition_information_le)

noncomputable def localizationError : ℝ := 8 * Real.log 16 + Real.log 3543122

/-- A particle-predictable coarse projective frame allows exact reduction of
the aspect, with an absolute information error independent of the alphabets. -/
theorem localize_excess_le {γ ρ a d B : ℝ}
    (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hda : d ≤ a)
    (hB : ∀ F' : FiniteCapData γ ρ (a - d), F'.excess ≤ B)
    (F : FiniteCapData γ ρ a) (θ : Fin F.n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hcoh : ∀ i j, 0 < F.p i j → |(F.r j * star (θ i)).im| ≤ 16 * ρ ^ d) :
    F.excess ≤ B + localizationError / Real.log (1 / ρ) := by
  classical
  let tag := rowCell (ρ ^ d) θ F.V F.A₀
  let mass := fun x => ∑ i, ∑ j, if tag i = x then F.p i j else 0
  let info := fun x => logTransport (fun i j => if tag i = x then F.p i j else 0)
    (fun i => if tag i = x then F.μ i else 0)
    (fun j => ∑ i, if tag i = x then F.p i j else 0) F.c
  have hmasspos : ∀ x, 0 ≤ mass x := fun x =>
    sum_nonneg fun i _ => sum_nonneg fun j _ => ite_nonneg (F.nonneg i j) le_rfl
  have hcell (x : RowCell) :
      mass x * Real.log (1 / ρ) * ((1 - γ) * a - F.h - B) ≤
        info x + mass x * (8 * Real.log 16) := by
    by_cases hx : 0 < mass x
    · exact localize_cell_bound hγ hρ hρ1 hd hda hB F θ hθ hcoh x hx
    · have hm : mass x = 0 := le_antisymm (le_of_not_gt hx) (hmasspos x)
      have hzero (i : Fin F.n) (j : Fin F.m) :
          (if tag i = x then F.p i j else 0) = 0 := by
        apply le_antisymm _ (ite_nonneg (F.nonneg i j) le_rfl)
        calc
          _ ≤ ∑ k, if tag i = x then F.p i k else 0 :=
            single_le_sum (fun k _ => ite_nonneg (F.nonneg i k) le_rfl) (mem_univ j)
          _ ≤ mass x := single_le_sum
            (s := univ) (f := fun k : Fin F.n =>
              ∑ l : Fin F.m, if tag k = x then F.p k l else 0)
            (fun k _ => sum_nonneg fun l _ => ite_nonneg (F.nonneg k l) le_rfl) (mem_univ i)
          _ = 0 := hm
      simp only [hm, zero_mul, info, logTransport, hzero, sum_const_zero, add_zero, le_refl]
  have hmasspoint (x : RowCell) :
      mass x = fiberMass (fun i => ∑ j, F.p i j) tag x := by
    simp [mass, fiberMass, sum_ite_irrel]
  have hmass : (∑ x ∈ univ.image tag, mass x) = 1 := by
    simp_rw [hmasspoint]
    exact (sum_fiberMass (fun i => ∑ j, F.p i j) tag).trans F.prob
  have hsum := sum_le_sum (s := univ.image tag) (fun x _ => hcell x)
  simp only [sum_add_distrib, ← sum_mul, hmass, one_mul] at hsum
  let menu := fun j => rowMenu (ρ ^ d) θ (F.r j) (F.z j) (F.w j - F.c j • F.z j)
  have hmenu : ∀ j, (menu j).Nonempty ∧ (menu j).card ≤ 3543122 := fun j =>
    ⟨rowMenu_nonempty _ _ _ _ _, rowMenu_card _ _ _ _ _⟩
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  have has : ρ ^ a ≤ ρ ^ d := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hda
  have hsupport : ∀ i j, 0 < F.p i j → tag i ∈ menu j := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := F.compat i j hij
    exact rowCell_mem_menu θ F.V F.A₀ hρ hρ1.le hs hs1 hθ (F.time j).2
      (F.time j).1 has i (hcoh i j hij) ⟨h1, h2⟩ ⟨h3, h4⟩
  have hinfo := row_partition_information_le F.p F.μ F.ν F.c tag F.nonneg F.row F.col
    menu 3543122 hmenu hsupport
  rw [F.prob, one_mul] at hinfo
  change (∑ x ∈ univ.image tag, info x) ≤
    logTransport F.p F.μ F.ν F.c + Real.log 3543122 at hinfo
  have hcombined := hsum.trans (add_le_add hinfo (le_refl (8 * Real.log 16)))
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hdiv : (1 - γ) * a - F.h - B ≤
      (logTransport F.p F.μ F.ν F.c + Real.log 3543122 + 8 * Real.log 16) /
        Real.log (1 / ρ) := by
    apply (le_div_iff₀ hell).mpr
    nlinarith only [hcombined]
  dsimp only [FiniteCapData.excess, localizationError]
  rw [add_div, add_div] at hdiv
  rw [add_div]
  linarith only [hdiv]

/-- A bound on the residual compact range controls every predictable-angle
test, with a threshold uniform in its original aspect. -/
theorem predictable_localization_of_finiteBound {γ b K : ℝ}
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (H : FiniteBound γ b (K + 1)) :
    ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → ∀ F : FiniteCapData γ ρ a,
      ∀ θ : Fin F.n → ℂ, (∀ i, ‖θ i‖ = 1) →
        (∀ i j, 0 < F.p i j →
          |(F.r j * star (θ i)).im| ≤ 16 * ρ ^ max (a - K) 0) →
        F.excess ≤ b + κ := by
  intro κ hκ
  obtain ⟨ρ₁, hρ₁, Hρ⟩ := H (κ / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, He⟩ := exists_precision_threshold (C := localizationError)
    (κ := κ / 2) (by positivity)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro ρ hρ hsmall a ha F θ hθ hcoh
  obtain ⟨hsmall', hρ1⟩ := lt_min_iff.mp hsmall
  obtain ⟨hsmall₁, hsmall₂⟩ := lt_min_iff.mp hsmall'
  have hd : 0 ≤ max (a - K) 0 := le_max_right _ _
  have hda : max (a - K) 0 ≤ a := max_le (by linarith only [hK]) ha
  have haK : a - max (a - K) 0 ≤ K + 1 := by
    have hh := le_max_left (a - K) 0
    linarith only [hh]
  have hB (G : FiniteCapData γ ρ (a - max (a - K) 0)) : G.excess ≤ b + κ / 2 :=
    Hρ ρ hρ (lt_min hsmall₁ hρ1) _ (sub_nonneg.mpr hda) haK G
  have hh := localize_excess_le hγ hρ hρ1 hd hda hB F θ hθ hcoh
  have herr := He ρ hρ (lt_min hsmall₂ hρ1)
  linarith only [hh, herr]

end Submission.Obl.br3_particle_predictable_angle_localization
