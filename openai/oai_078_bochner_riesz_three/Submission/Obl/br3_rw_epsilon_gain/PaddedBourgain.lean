-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/PaddedBourgain.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.TorusProjection
import Submission.Obl.br3_bourgain_subset_projection

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence

/-- The accepted robust Bourgain projection theorem after finite torus padding.
The point population may be below the theorem's cardinality threshold; the
explicit padding factor records the resulting projection loss. -/
theorem bourgain_with_torus_padding (t k : ℝ)
    (ht : 0 < t) (ht2 : t < 2) (hk : 0 < k) (hkt : k ≤ min 1 t) :
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
      e ≤ (2 - t) / 8 ∧ h ≤ (2 - t) / 8 ∧
      ∀ (N : ℕ), 0 < N →
      let δ := 1 / (N : ℝ)
      δ < D → ∀ (P : Finset (Grid N)) (n : ℕ) (C : ℝ),
      0 ≤ C → 2 * δ ^ e ≤ 1 →
      δ ^ (-t) ≤ ((n : ℝ) / 2) * P.card →
      (n : ℝ) * P.card ≤ δ ^ (-t - h) →
      (n : ℝ) * P.card ≤ δ ^ e * (N : ℝ) ^ 2 →
      8 * C ≤ δ ^ (-h) →
      Nonconcentrated δ k C (cloud P) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |a - b|) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((S.filter (fun a => |a - z| ≤ r)).card : ℝ) ≤
          δ ^ (-h) * r ^ k * S.card) →
      ∃ a ∈ S, ∀ Q : Finset (Grid N), Q ⊆ P →
        2 * δ ^ e * P.card ≤ (Q.card : ℝ) →
        δ ^ (-t / 2 - e) ≤ (8 * (n : ℝ)) * (projectBins δ a Q).card := by
  classical
  obtain ⟨e₀, h₀, D₀, he₀, hh₀, hD₀, hproj⟩ :=
    Submission.br3_bourgain_subset_projection t k ht ht2 hk hkt
  let e := min e₀ ((2 - t) / 8)
  let h := min h₀ ((2 - t) / 8)
  let D := min D₀ 1
  have he : 0 < e := lt_min he₀ (by linarith)
  have hh : 0 < h := lt_min hh₀ (by linarith)
  have hD : 0 < D := lt_min hD₀ zero_lt_one
  have hee : e ≤ e₀ := min_le_left _ _
  have hhh : h ≤ h₀ := min_le_left _ _
  refine ⟨e, h, D, he, hh, hD, min_le_right _ _, min_le_right _ _, ?_⟩
  intro N hN
  dsimp only
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  intro hδD P n C hC hq hlow hupp hsmall hCupper hNC S hS hSbox hSsep hSNC
  have hδ1 : δ ≤ 1 := hδD.le.trans (min_le_right D₀ 1)
  have hδD₀ : δ < D₀ := hδD.trans_le (min_le_left D₀ 1)
  have hpowh : δ ^ (-h) ≤ δ ^ (-h₀) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  obtain ⟨f, hmass, hupper, hNC', hretain⟩ :=
    exists_frostman_padding P n (2 * δ ^ e) k C hC hq (by
      simpa [Grid, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two, δ] using hsmall) hNC
  let R := cloud (FinitePadding.copies f P)
  have hRbox : ∀ x ∈ R, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨(point_in_unit p 0).1, (point_in_unit p 0).2.le⟩,
      ⟨(point_in_unit p 1).1, (point_in_unit p 1).2.le⟩⟩
  have hRsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → δ ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact point_separated (fun hpq => hxy (congrArg (point N) hpq))
  have hcard₀ : (R.card : ℝ) ≤ δ ^ (-t - h₀) :=
    (hupper.trans hupp).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hSNC₀ : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.filter (fun a => |a - z| ≤ r)).card : ℝ) ≤
        δ ^ (-h₀) * r ^ k * S.card := by
    intro z r hr hr1
    exact (hSNC z r hr hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpowh
        (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  obtain ⟨a, ha, hlarge⟩ := hproj δ hδ hδD₀ R hRbox hRsep
    (hlow.trans hmass) hcard₀
    (hNC'.mono_constant hδ (hCupper.trans hpowh)) S hS hSbox hSsep hSNC₀
  refine ⟨a, ha, ?_⟩
  intro Q hQP hQmass
  have hsub : cloud (FinitePadding.copies f Q) ⊆ R := by
    apply Finset.image_subset_image
    exact Finset.biUnion_mono (fun i _ => FinitePadding.translate_mono (f i) hQP)
  have hdense : δ ^ e * R.card ≤ ((cloud (FinitePadding.copies f Q)).card : ℝ) := by
    calc
      _ ≤ δ ^ e * ((n : ℝ) * P.card) :=
        mul_le_mul_of_nonneg_left hupper (Real.rpow_nonneg hδ.le _)
      _ ≤ ((n : ℝ) / 2) * Q.card := by
        have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hQmass hn]
      _ ≤ _ := hretain Q hQP hQmass
  have hdense₀ : δ ^ e₀ * R.card ≤ ((cloud (FinitePadding.copies f Q)).card : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hee) (Nat.cast_nonneg _)).trans hdense
  have hbin := hlarge (cloud (FinitePadding.copies f Q)) hsub hdense₀
  have hbound : ((projectBins δ a (FinitePadding.copies f Q)).card : ℝ) ≤
      (8 * (n : ℝ)) * (projectBins δ a Q).card := by
    exact_mod_cast copies_projectBins_card_le δ a f Q
  exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    (show -t / 2 - e₀ ≤ -t / 2 - e by linarith)).trans (hbin.trans hbound)

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
