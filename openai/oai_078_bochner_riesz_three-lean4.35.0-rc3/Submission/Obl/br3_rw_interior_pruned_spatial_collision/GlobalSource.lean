import Submission.Obl.br3_rw_interior_pruned_spatial_collision.SourceCounts

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower FixedGain)

/-- Assemble the one-scale pruning estimate over all complementary dyadic splits.
The one-scale estimate is the geometric input; no collision is measured here. -/
theorem dyadic_source_of_pruning {s d t eCap eNear η ε u v Dp : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (heNear : 0 < eNear) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 2)
    (he : eNear / 4 + 2 * ε ≤ eNear) (hη : 4 * ε ≤ η)
    (hv : 0 < v) (hgap : 0 < u - 3 * v) (hDp : 0 < Dp)
    (hG : ¬ FixedGain s d t)
    (hprune : ∀ ρ : ℝ, 0 < ρ → ρ < Dp → ρ < 1 →
      ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ ρ ^ (-v) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      P.card * m < 2 ^ J → Configuration ρ ε s d P m T → Lower ρ ε d P →
      (∀ x ∈ P, Lower ρ ε s (T x)) →
      ∀ a : ℝ, ρ ≤ a → a ≤ ρ ^ (1 / 2 : ℝ) →
      ∃ V : Plane → Finset Plane, (∀ x ∈ P, V x ⊆ T x) ∧
        (∑ x ∈ P, (((T x).card : ℝ) - (V x).card)) ≤
          ((J : ℝ) * ρ ^ u + J * J * ρ ^ u +
            J * (2 * ρ ^ u + 1 / ρ ^ (-u))) * P.card * m ∧
        DegreeCap ρ eCap a d t P V)
    {D : ℝ} (hD : 0 < D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
      Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
      (∀ x ∈ P, Lower ρ η s (T x)) ∧
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + eNear)) * m ∧
      DyadicDegreeCap ρ eCap d t P T := by
  classical
  obtain ⟨Dloss, hDloss, htotal⟩ := exists_total_pruning_budget hgap
  obtain ⟨Dreg, hDreg, hreg⟩ :=
    prune_many_scales (s := s) (d := d) (t := t) (eCap := eCap) hs hs2 hd hd2 hε he hη
  obtain ⟨Dcut, hDcut, hDcut2, hcut⟩ := exists_dyadic_pruning_cutoff hv
  let Dall := min D (min Dp (min Dloss (min Dreg (min Dcut (1 / 100)))))
  have hDall : 0 < Dall := lt_min hD (lt_min hDp
    (lt_min hDloss (lt_min hDreg (lt_min hDcut (by norm_num)))))
  obtain ⟨ρ, hρ, hρall, hρ1, P, m, T, hC, hLP, hLT, hbudget⟩ :=
    Submission.Lib.BR3TwoSided.exists_bad_configuration hG
      (ξ := eNear / 4) (η := ε) (D := Dall) (by positivity) hε hDall
  change ρ < min D (min Dp (min Dloss (min Dreg (min Dcut (1 / 100))))) at hρall
  obtain ⟨hρD, hρrest⟩ := lt_min_iff.mp hρall
  obtain ⟨hρDp, hρrest⟩ := lt_min_iff.mp hρrest
  obtain ⟨hρDloss, hρrest⟩ := lt_min_iff.mp hρrest
  obtain ⟨hρDreg, hρrest⟩ := lt_min_iff.mp hρrest
  obtain ⟨hρDcut, hρ100⟩ := lt_min_iff.mp hρrest
  obtain ⟨J, hJ, hpowJ, hJsmall, hlevelsJ⟩ := hcut ρ hρ hρDcut
  have hPcard : P.card * m < 2 ^ J := by
    have hp := (incidence_card_lt_power hρ hρ100 hs2 hd2 hεsmall hC hLP hLT).trans_le hpowJ
    exact_mod_cast hp
  let levels := (Finset.range J).filter
    (fun j => (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ 1)
  let a : ℕ → ℝ := fun j => ρ ^ (1 / 2 : ℝ) / 2 ^ j
  let B : ℝ := (J : ℝ) * ρ ^ u + J * J * ρ ^ u +
    J * (2 * ρ ^ u + 1 / ρ ^ (-u))
  have hexists : ∀ j ∈ levels, ∃ V : Plane → Finset Plane,
      (∀ x ∈ P, V x ⊆ T x) ∧
      (∑ x ∈ P, (((T x).card : ℝ) - (V x).card)) ≤ B * P.card * m ∧
      DegreeCap ρ eCap (a j) d t P V := by
    intro j hj
    have hjscale := (Finset.mem_filter.mp hj).2
    have habounds := dyadic_scale_bounds hρ j hjscale
    exact hprune ρ hρ hρDp hρ1 J hJ hJsmall P m T hPcard hC hLP hLT (a j)
      habounds.1 habounds.2
  choose! V hV hVloss hVcap using hexists
  have hlevels : levels.card ≤ J := by
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
  have hloss : (∑ _j ∈ levels, B * P.card * m) ≤ P.card * m / 2 := by
    have htotal' : (J : ℝ) * B ≤ 1 / 2 := htotal ρ hρ hρDloss J hJ hJsmall
    calc
      _ = (levels.card : ℝ) * B * P.card * m := by simp [mul_assoc]
      _ ≤ (J : ℝ) * B * P.card * m := by
        have hB : 0 ≤ B := by dsimp [B]; positivity
        gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right htotal'
          (show 0 ≤ (P.card : ℝ) * m by positivity)
        nlinarith
  obtain ⟨Q, n, U, hQP, hU, hC', hLP', hLT', hbudget', hcap⟩ :=
    hreg ρ hρ hρDreg hρ1.le P m T hC hLP hLT hbudget ℕ levels a
      (fun _j => B * P.card * m) V hV hVloss hloss hVcap
  refine ⟨ρ, hρ, hρD, hρ1, Q, n, U, hC', hLP', hLT', hbudget', ?_⟩
  intro j hj
  exact hcap j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlevelsJ j hj), hj⟩)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
