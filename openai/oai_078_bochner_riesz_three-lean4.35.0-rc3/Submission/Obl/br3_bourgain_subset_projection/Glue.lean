import Mathlib
import ChallengeDeps
import Submission.Obl.br3_bourgain_subset_projection.Marginal
import Submission.Obl.br3_heavy_transverse_projection_grid
import Submission.Obl.br3_cartesian_projection_chart

namespace Submission.Obl.br3_bourgain_subset_projection

/-- The finite Cartesian input used to contradict the extracted configuration. -/
def BalancedExpansion : Prop :=
  ∀ t k : ℝ, 0 < t → t < 2 → 0 < k →
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ A B C : Finset ℝ,
        C.Nonempty → (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) →
        (∀ U ∈ ({A, B} : Finset (Finset ℝ)), U.Nonempty ∧
          (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ ≤ |x-y|) ∧
          ρ ^ (η-t/2) ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ ρ ^ (-t/2-η)) →
        (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), ∀ y r : ℝ,
          ρ ≤ r → r ≤ 1 →
          ((U.filter (fun x => |x-y| ≤ r)).card : ℝ) ≤
            ρ ^ (-η) * r ^ (k/64) * U.card) →
        ∃ c ∈ C, ∀ G : Finset (ℝ × ℝ), G ⊆ A.product B →
          ρ ^ η * A.card * B.card ≤ (G.card : ℝ) →
          ρ ^ (-η) * A.card ≤
            ((G.image (fun x => ⌊(x.1+c*x.2)/ρ⌋)).card : ℝ)

/-- The large-radius portion of a normalized interval bound is automatic. -/
theorem all_radius_bound {ρ η κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) (U : Finset ℝ)
    (hU : ∀ y r : ℝ, ρ ≤ r → r ≤ 1 →
      ((U.filter (fun x => |x-y| ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ κ * U.card) :
    ∀ y r : ℝ, ρ ≤ r →
      ((U.filter (fun x => dist x y ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ κ * U.card := by
  intro y r hr
  by_cases hr1 : r ≤ 1
  · simpa only [Real.dist_eq] using hU y r hr hr1
  have hscale : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hη)
  have hrpow : 1 ≤ r ^ κ := Real.one_le_rpow (lt_of_not_ge hr1).le hκ
  have hprod : 1 ≤ ρ ^ (-η) * r ^ κ := one_le_mul_of_one_le_of_one_le hscale hrpow
  calc
    ((U.filter (fun x => dist x y ≤ r)).card : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le U (fun x => dist x y ≤ r)
    _ = 1 * U.card := by ring
    _ ≤ ρ ^ (-η) * r ^ κ * U.card :=
      mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)

private theorem small_rpow (p : ℝ) (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ p < 1/2 := by
  refine ⟨(1/2 : ℝ) ^ (1/p), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro δ hδ hsmall
  have h := Real.rpow_lt_rpow hδ.le hsmall hp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2),
    one_div_mul_cancel hp.ne', Real.rpow_one] at h
  exact h

private theorem loss_mono {δ h H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : h ≤ H) : δ ^ (-h) ≤ δ ^ (-H) :=
  Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hh)

private theorem weaken_count {δ h H r k n a : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hh : h ≤ H) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (ha : a ≤ δ ^ (-h) * r ^ k * n) :
    a ≤ δ ^ (-H) * r ^ k * n := by
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (loss_mono hδ hδ1 hh) (Real.rpow_nonneg hr _)) hn)

private theorem absorb_two {δ h H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : h ≤ H/2) (hsmall : δ ^ (H/2) ≤ 1/2) :
    2 * δ ^ (-h) ≤ δ ^ (-H) := by
  have hid : δ ^ (H/2) * δ ^ (-(H/2)) = 1 := by
    rw [← Real.rpow_add hδ]
    simp
  have htwo : 2 ≤ δ ^ (-(H/2)) := by
    have hmul := mul_le_mul_of_nonneg_right hsmall
      (Real.rpow_nonneg hδ.le (-(H/2)))
    nlinarith
  calc
    2 * δ ^ (-h) ≤ δ ^ (-(H/2)) * δ ^ (-h) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (-(H/2) + -h) := (Real.rpow_add hδ _ _).symm
    _ ≤ δ ^ (-H) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

private theorem good_slopes_card {S T : Finset ℝ}
    (hT : T ⊆ S) (hbad : ((S \ T).card : ℝ) ≤ (S.card : ℝ)/2) :
    (S.card : ℝ) ≤ 2 * T.card := by
  have hcard : ((S \ T).card : ℝ) + T.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hT
  linarith

/-- Only exponent weakening and removal of exceptional slopes remain after the children. -/
theorem of_balanced_expansion (input : BalancedExpansion) : ∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ min 1 t → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) → δ ^ (-t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ δ ^ (-t-h) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), δ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * P.card) → ∀ S : Finset ℝ, S.Nonempty → (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y|) → (∀ x r : ℝ, δ ≤ r → r ≤ 1 → ((S.filter (fun y => |y-x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card) → ∃ a ∈ S, ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P → δ ^ e * P.card ≤ (Q.card : ℝ) → δ ^ (-t/2-e) ≤ ((Q.image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) := by
  classical
  intro t k ht ht2 hk hkt
  have hk1 : k ≤ 1 := le_trans hkt (min_le_left _ _)
  obtain ⟨η, D, hη, hD, hgain⟩ := input t k ht ht2 hk
  obtain ⟨σ, dc, hσ, hdc, hchart⟩ :=
    Submission.br3_cartesian_projection_chart t k ht ht2 hk hk1 η D hη hD
  obtain ⟨e, H, d, he, hH, hd, hheavy⟩ :=
    Submission.br3_heavy_transverse_projection_grid t k ht ht2 hk hk1 σ hσ
  obtain ⟨hm, dm, hhm, hdm, hmarg⟩ := marginal_subset k (H/2) hk hk1 (by positivity)
  obtain ⟨ds, hds, hsmall⟩ := small_rpow (H/2) (by positivity)
  let h : ℝ := min hm (H/2)
  let d0 : ℝ := min 1 (min d (min dc (min dm ds)))
  have hh : 0 < h := lt_min hhm (by positivity)
  have hd0 : 0 < d0 := lt_min zero_lt_one (lt_min hd (lt_min hdc (lt_min hdm hds)))
  refine ⟨e, h, d0, he, hh, hd0, ?_⟩
  intro δ hδ hδd P hPbox hPsep hPlo hPhi hPnc S hS hSbox hSsep hSnc
  have hδbounds : δ < 1 ∧ δ < d ∧ δ < dc ∧ δ < dm ∧ δ < ds := by
    simpa only [d0, lt_min_iff] using hδd
  obtain ⟨hδ1', hδd', hδdc, hδdm, hδds⟩ := hδbounds
  have hδ1 : δ ≤ 1 := hδ1'.le
  have hhm' : h ≤ hm := min_le_left _ _
  have hhhalf : h ≤ H/2 := min_le_right _ _
  have hhH : h ≤ H := le_trans hhhalf (by linarith)
  have hδsmall : δ ^ (H/2) ≤ 1/2 := (hsmall δ hδ hδds).le
  obtain ⟨T, hTsub, hTbad, hTproj⟩ := hmarg δ hδ hδdm P hPbox
    (fun z r hr hr1 => weaken_count hδ hδ1 hhm' (hδ.le.trans hr) (Nat.cast_nonneg _)
      (hPnc z r hr hr1)) S hS hSbox
    (fun y r hr hr1 => weaken_count hδ hδ1 hhm' (hδ.le.trans hr) (Nat.cast_nonneg _)
      (hSnc y r hr hr1))
  have hST : (S.card : ℝ) ≤ 2 * T.card := good_slopes_card hTsub hTbad
  have hT : T.Nonempty := by
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hTpos : (0 : ℝ) < T.card := by linarith
    exact Finset.card_pos.mp (by exact_mod_cast hTpos)
  have hP : P.Nonempty := by
    have hPpos : (0 : ℝ) < P.card := (Real.rpow_pos_of_pos hδ (-t)).trans_le hPlo
    exact Finset.card_pos.mp (by exact_mod_cast hPpos)
  have hTnc : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((T.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤ δ ^ (-H) * r ^ k * T.card := by
    intro y r hr hr1
    have hr0 : 0 ≤ r := hδ.le.trans hr
    calc
      ((T.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤
          ((S.filter (fun a => |a-y| ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTsub)
      _ ≤ δ ^ (-h) * r ^ k * S.card := hSnc y r hr hr1
      _ ≤ δ ^ (-h) * r ^ k * (2 * T.card) :=
        mul_le_mul_of_nonneg_left hST (by positivity)
      _ = (2 * δ ^ (-h)) * r ^ k * T.card := by ring
      _ ≤ δ ^ (-H) * r ^ k * T.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (absorb_two hδ hδ1 hhhalf hδsmall)
            (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _)
  by_contra hfail
  push Not at hfail
  have hfailT : ∀ a : ℝ, ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      a ∈ T → Q ⊆ P ∧ δ ^ e * P.card ≤ (Q.card : ℝ) ∧
        ((Q.image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) < δ ^ (-t/2-e) := by
    intro a
    by_cases ha : a ∈ T
    · obtain ⟨Q, hQsub, hQsize, hQbad⟩ := hfail a (hTsub ha)
      exact ⟨Q, fun _ => ⟨hQsub, hQsize, hQbad⟩⟩
    · exact ⟨∅, fun ha' => False.elim (ha ha')⟩
  choose Q hQ using hfailT
  obtain ⟨a0, ha0, a1, ha1, hsep, R, hRP, hcoord, U, hUsub, hU, hUnc, F, hF⟩ :=
    hheavy δ hδ hδd' P hP T hT (fun a ha => hSbox a (hTsub ha)) hTnc
      (fun a ha y r hr hr1 => weaken_count hδ hδ1 (by linarith : H/2 ≤ H)
        (hδ.le.trans hr) (Nat.cast_nonneg _) (hTproj a ha y r hr hr1)) Q hQ
  obtain ⟨ρ, hρ, hρD, A, B, C, hC, hCbox, hAB, hABC, G, hG⟩ :=
    hchart δ hδ hδdc P hPsep hPlo a0 a1
      (hSbox a0 (hTsub ha0)) (hSbox a1 (hTsub ha1)) hsep R hRP hcoord
      U hU (fun a ha => hSbox a (hTsub (hUsub ha))) hUnc F hF
  obtain ⟨c, hc, hcgain⟩ := hgain ρ hρ hρD A B C hC hCbox hAB hABC
  exact (not_lt_of_ge (hcgain (G c) (hG c hc).1 (hG c hc).2.1)) (hG c hc).2.2

end Submission.Obl.br3_bourgain_subset_projection
