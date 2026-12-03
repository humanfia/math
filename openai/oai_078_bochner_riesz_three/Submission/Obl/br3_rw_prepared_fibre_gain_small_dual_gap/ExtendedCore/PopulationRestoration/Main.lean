-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Main.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Main.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.RestoredPoints
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Budget
import Submission.Lib.BR3AffineGain.SamplingCore.Packing

/-!
# Point population restoration with uniform quantitative parameters

A source with an arbitrary normalized constant `A` is replaced by at most
`4 δ^(-ν) A` bounded translates. Separation is restored by deleting only actual
cross collisions. The new normalized constant is independent of `A`.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3AffineGain.SamplingCore (plane_card_le)

/-- Uniform translated point restoration below planar dimension two. The
threshold precedes the source normalized constant and the source population. -/
theorem exists_restored_points {d ε ν τ : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hε : 0 < ε) (hν : 0 < ν) (hgap : 0 < 2 - d - τ - ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ A : ℝ, 0 < δ → δ < D → δ < 1 → 1 ≤ A →
      ∀ S : Finset Plane, S.Nonempty →
        (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) →
        Nonconcentrated δ d A S → A * S.card ≤ δ ^ (-d - τ) →
        ∃ (W Q : Finset Plane) (tag : Plane → Plane × Plane),
          (∀ v ∈ W, ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1) ∧
          (W.card : ℝ) ≤ 4 * δ ^ (-ν) * A ∧ Q.Nonempty ∧
          δ ^ (-ν) * A * S.card / 8 ≤ (Q.card : ℝ) ∧
          (∀ x ∈ Q, (tag x).1 ∈ W ∧ (tag x).2 ∈ S ∧ x = (tag x).2 + (tag x).1) ∧
          (∀ x ∈ Q, |x 0| ≤ 2 ∧ |x 1| ≤ 2) ∧
          Nonconcentrated δ d (51200 * δ ^ (-ε)) Q ∧
          ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y := by
  obtain ⟨D, hD, hbudget⟩ := exists_restoration_budget hε hν hgap
  refine ⟨D, hD, ?_⟩
  intro δ A hδ hδD hδ1 hA S hS hSbox hSsep hSNC hApop
  let N := ⌈1 / δ⌉₊
  have hNlow : 1 / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : (0 : ℝ) < N := (by positivity : 0 < 1 / δ).trans_le hNlow
  have hNnat : 0 < N := by exact_mod_cast hNp
  haveI : NeZero N := ⟨hNnat.ne'⟩
  have hNhigh : (N : ℝ) ≤ 2 / δ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ by positivity)
    have hinv : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1.le)
    dsimp only [N]
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring]
    linarith
  obtain ⟨V, hVcard, hVbox, hVball⟩ := exists_translation_grid N
  have hgrid : 1 / (N : ℝ) ≤ δ := by
    apply (div_le_iff₀ hNp).mpr
    have h := (div_le_iff₀ hδ).mp hNlow
    nlinarith
  have hVball' : ∀ z : Plane, ∀ r : ℝ, δ ≤ r →
      ((V.filter (fun v => dist v z ≤ r)).card : ℝ) ≤ 100 * r ^ 2 * V.card := by
    intro z r hr
    exact hVball z r (hgrid.trans hr)
  have hVlow : δ ^ (-2 : ℝ) ≤ (V.card : ℝ) := by
    calc
      _ = (1 / δ) ^ 2 := by norm_num [Real.rpow_neg, Real.rpow_natCast]
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hNlow 2
      _ = _ := hVcard.symm
  have hVhigh : (V.card : ℝ) ≤ 4 * δ ^ (-2 : ℝ) := by
    calc
      _ = (N : ℝ) ^ 2 := hVcard
      _ ≤ (2 / δ) ^ 2 := pow_le_pow_left₀ hNp.le hNhigh 2
      _ = _ := by norm_num [Real.rpow_neg, Real.rpow_natCast]; ring
  have hVpos : (0 : ℝ) < V.card := (Real.rpow_pos_of_pos hδ (-2)).trans_le hVlow
  have hVne : V.Nonempty := card_pos.mp (by exact_mod_cast hVpos)
  have hSp : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hScard : (S.card : ℝ) ≤ 64 * δ ^ (-2 : ℝ) := by
    have h := plane_card_le hδ hδ1.le S hSbox hSsep
    convert h using 1
    norm_num [Real.rpow_neg, Real.rpow_natCast]
    ring
  have hSone : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  obtain ⟨hp, hp1, hH, hbud⟩ := hbudget δ A V.card S.card hδ hδD hδ1 hA hSone
    hVlow hVhigh hScard hApop
  let p := δ ^ (-ν) * A / V.card
  let H := 1600 * δ ^ (-ε) * p * V.card * S.card
  have hpv : p * V.card = δ ^ (-ν) * A := by dsimp [p]; field_simp
  obtain ⟨W, Q, tag, hWV, hWcard, hQ, hQcard, htag, hQNC, hQsep⟩ :=
    exists_restored_points_with_budget V S hδ hd hd2 hA hVne hS hp hp1
      hSNC hSsep hVball' hH hbud
  refine ⟨W, Q, tag, fun v hv i => hVbox v (hWV hv) i, ?_, hQ, ?_, htag, ?_, ?_, hQsep⟩
  · calc
      _ ≤ 4 * p * V.card := hWcard
      _ = _ := by rw [mul_assoc, hpv]; ring
  · change p * (V.card : ℝ) * S.card / 8 ≤ (Q.card : ℝ) at hQcard
    rw [hpv] at hQcard
    exact hQcard
  · intro x hx
    obtain ⟨hv, hs, hsum⟩ := htag x hx
    have hvbox := hVbox (tag x).1 (hWV hv)
    have hsbox := hSbox (tag x).2 hs
    have hcoord (i : Fin 2) (hsi : |(tag x).2 i| ≤ 1) : |x i| ≤ 2 := by
      rw [hsum, PiLp.add_apply]
      calc
        _ ≤ |(tag x).2 i| + |(tag x).1 i| := abs_add_le _ _
        _ ≤ 2 := by rw [abs_of_nonneg (hvbox i).1]; linarith [(hvbox i).2]
    exact ⟨hcoord 0 hsbox.1, hcoord 1 hsbox.2⟩
  · have hcoef : 32 * (1600 * δ ^ (-ε) * p * V.card * S.card) /
        (p * V.card * S.card) = 51200 * δ ^ (-ε) := by
      have hpp : 0 < p := hp
      field_simp
      ring
    change Nonconcentrated δ d (32 * (1600 * δ ^ (-ε) * p * V.card * S.card) /
      (p * V.card * S.card)) Q at hQNC
    rw [hcoef] at hQNC
    exact hQNC

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
