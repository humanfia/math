-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/DenseRegularization.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.Monotonicity
import Submission.Obl.br3_rw_regularize
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GraphPruning
import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3PrefixMass

/-!
# Regularizing an actual retained graph

The original regular pencils control how much occupied-cell mass an
arbitrary retained row can lose. The accepted simultaneous regularizer is
applied after choosing dense rows. All returned pairs belong to the given
retained graph, so any reverse-support cap remains available afterwards.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Half of the original assigned mass contains an exact-degree subsystem
with one quarter of each population. This is a finite statement, before
any spatial regularization or incidence estimate. -/
theorem exact_dense_rows (P : Finset Plane) (T G : Plane → Finset Plane)
    (m : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hmass : (P.card : ℝ) * m / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ)) :
    ∃ (Q : Finset Plane) (V : Plane → Finset Plane) (m₀ : ℕ),
      Q ⊆ P ∧ Q.Nonempty ∧ (P.card : ℝ) / 4 ≤ Q.card ∧
      0 < m₀ ∧ (m : ℝ) / 4 ≤ m₀ ∧
      ∀ x ∈ Q, V x ⊆ G x ∧ (V x).card = m₀ := by
  classical
  obtain ⟨Q, hQP, hQ, hQcard, hrow⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.exists_many_large_rows
      P (fun x => ((G x).card : ℝ)) (q := 1 / 2) (M := m) hP
      (by norm_num) (Nat.cast_pos.mpr hm) (by
        intro x hx
        exact_mod_cast (card_le_card (hGT x hx)).trans_eq (hcard x hx))
      (by convert hmass using 1 <;> ring)
  let m₀ := ⌈(m : ℝ) / 4⌉₊
  have hm₀ : 0 < m₀ := Nat.ceil_pos.mpr (by positivity)
  have hlow : (m : ℝ) / 4 ≤ m₀ := Nat.le_ceil _
  have hchoose (x : Plane) : ∃ V : Finset Plane,
      x ∈ Q → V ⊆ G x ∧ V.card = m₀ := by
    by_cases hx : x ∈ Q
    · have hbound : m₀ ≤ (G x).card := by
        apply Nat.ceil_le.mpr
        convert hrow x hx using 1 <;> ring
      obtain ⟨V, hVG, hVcard⟩ := exists_subset_card_eq hbound
      exact ⟨V, fun _ => ⟨hVG, hVcard⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose V hV using hchoose
  refine ⟨Q, V, m₀, hQP, hQ, ?_, hm₀, hlow, hV⟩
  convert hQcard using 1 <;> ring

/-- Spatial regularization of a half-dense assigned graph retains a
prescribed small power of both ORIGINAL populations. The new block length
is independent of any source grid. -/
theorem regularize_dense {χ : ℝ} (hχ : 0 < χ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∃ n : ℕ,
        1 / (2 : ℝ) ^ (J * n) ≤ ρ / 4 ∧
        ρ / 4 < 1 / (2 : ℝ) ^ (J * (n - 1)) ∧
        ∀ (η s d : ℝ) (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane),
          Cfg ρ η s d P m T → (∀ x ∈ P, G x ⊆ T x) →
          (P.card : ℝ) * m / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) →
          ∃ (Q : Finset Plane) (W : Plane → Finset Plane) (m' : ℕ),
            Q ⊆ P ∧ (∀ x ∈ Q, W x ⊆ G x) ∧
            ρ ^ (2 * χ) * P.card ≤ (Q.card : ℝ) ∧
            ρ ^ (2 * χ) * m ≤ (m' : ℝ) ∧
            Cfg ρ (η + 2 * χ) s d Q m' W ∧
            (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
              (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
                (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
            (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
              ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
                ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  obtain ⟨J, hJ, D₀, hD₀, hreg⟩ := Submission.br3_rw_regularize χ hχ
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power hχ (by norm_num : (0 : ℝ) < 4)
  refine ⟨J, hJ, min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1
  obtain ⟨n, hscale, hprev, hregn⟩ := hreg ρ hρ (hρD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro η s d P m T G hcfg hGT hmass
  have hcard := fun x hx => (hcfg.2.2.2.2.2 x hx).1
  obtain ⟨A, V, m₀, hAP, hA, hAsize, hm₀, hm₀size, hV⟩ :=
    exact_dense_rows P T G m hcfg.1 hcfg.2.2.2.2.1 hcard hGT hmass
  have hVT x (hx : x ∈ A) : V x ⊆ T x := (hV x hx).1.trans (hGT x (hAP hx))
  obtain ⟨Q, W, m', hQA, hQ, hQsize, hm', hW, hregQ, hregW⟩ :=
    hregn (blockGrid J) (fun _ _ _ => rfl) A V hA
      (fun x hx => hcfg.2.1 x (hAP hx))
      (fun x hx y hy hxy => hcfg.2.2.1 x (hAP hx) y (hAP hy) hxy) (by
        intro x hx
        have hc := hcfg.2.2.2.2.2 x (hAP hx)
        refine ⟨card_pos.mp ?_, ?_, ?_, ?_⟩
        · rw [(hV x hx).2]
          exact hm₀
        · intro y hy
          rw [(hV x hx).2, (hV y hy).2]
          omega
        · exact fun l hl => hc.2.1 l (hVT x hx hl)
        · exact fun l hl l' hl' hll' => hc.2.2.1 l (hVT x hx hl) l' (hVT x hx hl') hll')
  have hQP : Q ⊆ P := hQA.trans hAP
  have hWG x (hx : x ∈ Q) : W x ⊆ G x := (hW x hx).1.trans (hV x (hQA hx)).1
  have hWT x (hx : x ∈ Q) : W x ⊆ T x := (hWG x hx).trans (hGT x (hQP hx))
  have hcost : 4 * ρ ^ χ ≤ 1 := hsmall ρ hρ (hρD.trans_le (min_le_right _ _))
  have hpower : ρ ^ (2 * χ) = ρ ^ χ * ρ ^ χ := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hret (a b z : ℝ) (ha : 0 ≤ a) (hab : a / 4 ≤ b)
      (hbz : ρ ^ χ * b ≤ z) : ρ ^ (2 * χ) * a ≤ z := by
    rw [hpower]
    have hscale : ρ ^ χ * a ≤ a / 4 := by nlinarith
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (hscale.trans hab) (by positivity)).trans hbz
  have hPret := hret _ _ _ (Nat.cast_nonneg P.card) hAsize hQsize
  obtain ⟨x₀, hx₀⟩ := hQ
  have hmret : ρ ^ (2 * χ) * m ≤ (m' : ℝ) := by
    apply hret _ _ _ (Nat.cast_nonneg m) hm₀size
    simpa only [(hV x₀ (hQA hx₀)).2] using (hW x₀ hx₀).2.2
  have hcfg' : Submission.Lib.BR3TwoSided.Configuration ρ (η + 2 * χ) s d Q m' W := by
    refine ⟨⟨x₀, hx₀⟩, (fun x hx => hcfg.2.1 x (hQP hx)),
      (fun x hx y hy hxy => hcfg.2.2.1 x (hQP hx) y (hQP hy) hxy),
      Submission.Lib.BR3TwoSided.Upper.restrict hcfg.2.2.2.1 hρ hQP hPret, hm', ?_⟩
    intro x hx
    have hc := hcfg.2.2.2.2.2 x (hQP hx)
    refine ⟨(hW x hx).2.1, (fun l hl => hc.2.1 l (hWT x hx hl)),
      (fun l hl l' hl' hll' => hc.2.2.1 l (hWT x hx hl) l' (hWT x hx hl') hll'),
      Submission.Lib.BR3TwoSided.Upper.restrict hc.2.2.2.1 hρ (hWT x hx) ?_,
      (fun l hl => hc.2.2.2.2 l (hWT x hx hl))⟩
    simpa only [hc.1, (hW x hx).2.1] using hmret
  exact ⟨Q, W, m', hQP, hWG, hPret, hmret, hcfg', hregQ, hregW⟩

/-- The original occupied-cell profile survives regularization of a
retained graph. This uses original common cell populations only; the new
regularizer's grid may be unrelated to the original grid. -/
theorem original_prefix_retention {B : Type*} [DecidableEq B]
    (P Q : Finset Plane) (T W : Plane → Finset Plane) (f : Plane → B)
    {m : ℕ} {τ : ℝ} (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => f z = f l)).card =
        ((T y).filter (fun z => f z = f l')).card)
    (hQP : Q ⊆ P) (hWT : ∀ x ∈ Q, W x ⊆ T x)
    (hret : ∀ x ∈ Q, τ * m ≤ ((W x).card : ℝ)) :
    ∀ x ∈ Q, τ * (((T x).image f).card : ℝ) ≤ ((W x).image f).card := by
  obtain ⟨F, μ, _hF, hμ, _hprod, _hcount, hpop⟩ :=
    Submission.Lib.BR3PrefixMass.common_population P T f m hP hm hcard hreg
  intro x hx
  apply Submission.Obl.br3_rw_sharp_joint_reverse_pruning.occupied_cells_retained
    (T x) (W x) f hμ (hWT x hx) (hpop x (hQP hx))
  simpa only [hcard x (hQP hx)] using hret x hx

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization
