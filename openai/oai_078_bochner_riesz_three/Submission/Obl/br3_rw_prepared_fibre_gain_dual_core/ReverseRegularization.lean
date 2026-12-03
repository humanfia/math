/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ReverseRegularization.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularReverseGain
import Submission.Obl.br3_rw_regularize
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Pruning
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalRounding

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (IncidenceBound)

/-- The reverse gain needs no regularity of its input graph and no point
Frostman hypothesis. Apply the accepted simultaneous regularization to an
actual nearly equal-degree graph, charging its losses to the cardinality
surplus and the original source population. The loss is fixed before the
new block length. -/
theorem reverse_data_impossible {σ β u t b : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hβu : β < u) (hu2 : u ≤ 2)
    (ht : 0 ≤ t) (htb : t < b) (hG : IncidenceBound σ β b) :
    ∃ w : ℝ, 0 < w ∧ ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (S : Finset Plane) (T : Plane → Finset Plane) (M P₀ : ℝ),
      0 < P₀ → 0 < M → S.Nonempty →
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) →
      ρ ^ (-u) ≤ (S.card : ℝ) →
      (∀ x ∈ S, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M) →
      (∀ x ∈ S, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
      (∀ x ∈ S, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') →
      (∀ x ∈ S, Nonconcentrated ρ σ (ρ ^ (-w)) (T x)) →
      (∀ x ∈ S, ∀ l ∈ T x, |residual x l| ≤ ρ) →
      ρ ^ (t + w) * P₀ ≤ M →
      (∀ a : ℕ, ρ ≤ mesh J a → ∀ x ∈ S,
        (((cell S (blockGrid J a) x).biUnion T).card : ℝ) ≤
          ρ ^ (-w) * (mesh J a) ^ t * P₀) → False := by
  classical
  let u' := (β + u) / 2
  have hβu' : β < u' := by dsimp [u']; linarith
  have hu'u : u' < u := by dsimp [u']; linarith
  obtain ⟨v, hv, hregular⟩ := regular_reverse_data_impossible hσ hβ hβu'
    (show u' ≤ 2 by linarith) ht htb hG
  let w := min (v / 4) ((u - u') / 4)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hwv : w ≤ v / 4 := min_le_left _ _
  have hwu : w ≤ (u - u') / 4 := min_le_right _ _
  obtain ⟨J, hJ, Dreg, hDreg, hselect⟩ := Submission.br3_rw_regularize w hw
  obtain ⟨Dgain, hDgain, hgain⟩ := hregular J hJ
  refine ⟨w, hw, J, hJ, min Dreg Dgain, lt_min hDreg hDgain, ?_⟩
  intro ρ hρ hρD hρ1 S T M P₀ hP₀ hM hS hSbox hSsep hcard
    hTcard hTbox hTsep hTnc hTinc hMlower hsource
  obtain ⟨n, hscale, hprev, hselectρ⟩ :=
    hselect ρ hρ (hρD.trans_le (min_le_left _ _))
  have hT : ∀ x ∈ S, (T x).Nonempty ∧
      (∀ y ∈ S, (T x).card ≤ 2 * (T y).card) ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') := by
    intro x hx
    refine ⟨card_pos.mp (Nat.cast_pos.mp (hM.trans_le (hTcard x hx).1)),
      ?_, hTbox x hx, hTsep x hx⟩
    intro y hy
    exact_mod_cast (show ((T x).card : ℝ) ≤ 2 * (T y).card by
      linarith [(hTcard x hx).2, (hTcard y hy).1])
  obtain ⟨Q, U, m, hQS, hQ, hQret, hm, hU, hQreg, hUreg⟩ :=
    hselectρ (blockGrid J) (fun _ _ _ => rfl) S T hS hSbox hSsep hT
  obtain ⟨hprofile⟩ :=
    Submission.Obl.br3_rw_multiscale_of_expansion.exists_grid_exactProfile
      J n hρ hscale Q hQ (fun x hx => hSbox x (hQS hx))
      (fun x hx y hy hne => hSsep x (hQS hx) y (hQS hy) hne) hQreg
  have hQcard : ρ ^ (-u') ≤ (Q.card : ℝ) := by
    calc
      _ ≤ ρ ^ (w - u) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
      _ = ρ ^ w * ρ ^ (-u) := by rw [sub_eq_add_neg, Real.rpow_add hρ]
      _ ≤ ρ ^ w * S.card := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ _ := hQret
  have hUnc : ∀ x ∈ Q, Nonconcentrated ρ σ (ρ ^ (-v)) (U x) := by
    intro x hx
    have hh := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.nonconcentrated_subset_with_loss
      hρ (hTnc x (hQS hx)) (hU x hx).1
      (show ρ ^ w * ((T x).card : ℝ) ≤ (U x).card by
        simpa only [(hU x hx).2.1] using (hU x hx).2.2)
    exact hh.mono_constant hρ
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  have hmlower : ρ ^ (t + v) * P₀ ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := hQ
    calc
      _ ≤ ρ ^ (t + w + w) * P₀ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) hP₀.le
      _ = ρ ^ w * (ρ ^ (t + w) * P₀) := by rw [← mul_assoc, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ ρ ^ w * M := mul_le_mul_of_nonneg_left hMlower (by positivity)
      _ ≤ ρ ^ w * (T x).card := mul_le_mul_of_nonneg_left (hTcard x (hQS hx)).1 (by positivity)
      _ ≤ _ := (hU x hx).2.2
  apply hgain ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1 n hscale hprev Q U m P₀
    hP₀ hQ hm (fun x hx => hSbox x (hQS hx))
    (fun x hx y hy hne => hSsep x (hQS hx) y (hQS hy) hne)
    hprofile hQcard (fun x hx => (hU x hx).2.1)
    (fun x hx l hl => hTbox x (hQS hx) l ((hU x hx).1 hl))
    (fun x hx l hl l' hl' hne =>
      hTsep x (hQS hx) l ((hU x hx).1 hl) l' ((hU x hx).1 hl') hne)
    hUnc (fun x hx l hl => hTinc x (hQS hx) l ((hU x hx).1 hl))
    (by
      intro k hk x hx y hy l hl l' hl'
      have hfilter (A : Finset Plane) (v : Plane) :
          A.filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh J k) z =
            Submission.Obl.br3_rw_critical_endpoint.Boot.cell (mesh J k) v) =
          A.filter (fun z => blockGrid J k z = blockGrid J k v) := by
        apply filter_congr
        intro z _
        exact Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality.grid_block_iff J k z v
      rw [hfilter, hfilter]
      exact hUreg k hk x hx y hy l hl l' hl') hmlower
  intro a _ hρa x hx
  have hsub : (cell Q (blockGrid J a) x).biUnion U ⊆
      (cell S (blockGrid J a) x).biUnion T := by
    intro l hl
    obtain ⟨y, hy, hl⟩ := mem_biUnion.mp hl
    obtain ⟨hyQ, hcell⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hQS hyQ, hcell⟩, (hU y hyQ).1 hl⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((hsource a hρa x (hQS hx)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
        (Real.rpow_nonneg (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos J a).le t)) hP₀.le))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
