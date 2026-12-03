/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/PrimalFromDual.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.PrimalRows
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.TransposeGraph
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.ConfigurationRegularization

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Lib.BR3PreparedDualGain
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (Configuration)

/-- Transpose an actual selected dual subgraph, select heavy original
rows, and apply actual simultaneous primal regularization. All original
reverse-prefix bounds pass through the entire construction by inclusion. -/
theorem primal_from_regularized_dual {χ : ℝ} (hχ : 0 < χ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D → δ ≤ 1 → ∃ n : ℕ,
        mesh J n ≤ δ / 4 ∧ δ / 4 < mesh J (n - 1) ∧
        ∀ (η s d σ θ CP CT CK : ℝ) (P Z : Finset Plane) (m : ℕ)
          (A F V : Plane → Finset Plane),
        0 < θ → 0 ≤ CP → 0 ≤ CT → P.Nonempty → 0 < m →
        (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        Nonconcentrated δ d CP P →
        (∀ x ∈ P, (A x).card = m) →
        (∀ x ∈ P, ∀ l ∈ A x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ x ∈ P, Nonconcentrated δ s CT (A x)) →
        (∀ x ∈ P, F x ⊆ A x) →
        (∀ x ∈ P, ∀ y ∈ P, (F x).Nonempty → (F y).Nonempty → x ≠ y → δ ≤ dist x y) →
        (∀ x ∈ P, ∀ l ∈ F x, |residual x l| ≤ δ) →
        (∀ y ∈ Z, V y ⊆ Submission.Lib.BR3PreparedDualGain.dualFamily P F y) →
        (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → δ ≤ dist y z) →
        θ * (P.card : ℝ) * m ≤ ∑ y ∈ Z, ((V y).card : ℝ) →
        2 * CP / θ ≤ δ ^ (-η) → 2 * CT / θ ≤ δ ^ (-η) →
        (∀ y ∈ Z, ∀ k : ℕ,
          ((((V y).image dual).image (blockGrid 1 k)).card : ℝ) ≤ CK * ((2 : ℝ) ^ k) ^ σ) →
        ∃ (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
          Q ⊆ P ∧ Q.Nonempty ∧ δ ^ χ * (θ / 2) * P.card ≤ (Q.card : ℝ) ∧
          0 < m' ∧ δ ^ χ * (θ / 2) * m ≤ (m' : ℝ) ∧
          (∀ x ∈ Q, W x ⊆ A x) ∧
          Configuration δ (η + χ) s d m' Q W ∧
          (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
            (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
              (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
          (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
            ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
              ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) ∧
          (∀ l ∈ Q.biUnion W, ∀ k : ℕ,
            (((reverseFibre Q W l).image (blockGrid 1 k)).card : ℝ) ≤ CK * ((2 : ℝ) ^ k) ^ σ) := by
  classical
  obtain ⟨J, hJ, D, hD, hreg⟩ := SoftProfiles.regularize_natural_configuration hχ
  refine ⟨J, hJ, D, hD, ?_⟩
  intro δ hδ hδD hδ1
  obtain ⟨n, hscale, hprev, hregularize⟩ := hreg δ hδ hδD hδ1
  refine ⟨n, hscale, hprev, ?_⟩
  intro η s d σ θ CP CT CK P Z m A F V hθ hCP hCT hP hm hPb hPnc hAcard hAb hAnc
    hFA hFsep hFinc hV hZsep hmass hpoint hline hK1
  let B := Submission.Lib.BR3PreparedDualGain.dualFamily Z V
  have hBF := transpose_subset_original P Z F V hV
  have hVambient (y : Plane) (hy : y ∈ Z) : V y ⊆ P.image dual := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hV y hy hx)
    exact mem_image_of_mem dual (mem_filter.mp hz).1
  have hBmass : θ * (P.card : ℝ) * m ≤ ∑ x ∈ P, ((B x).card : ℝ) := by
    simpa only [B, transpose_mass P Z V hVambient] using hmass
  have hBunion := transpose_union_subset P Z V
  have hBsep : ∀ l ∈ P.biUnion B, ∀ l' ∈ P.biUnion B, l ≠ l' → δ ≤ dist l l' := by
    intro l hl l' hl' hne
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hBunion hl)
    obtain ⟨y', hy', rfl⟩ := mem_image.mp (hBunion hl')
    rw [dual_dist]
    exact hZsep y hy y' hy' (fun hh => hne (congrArg dual hh))
  obtain ⟨Q₀, m₀, U, hQ₀P, hQ₀, hQ₀ret, hm₀, hm₀ret, hUB, hcfg⟩ :=
    primal_configuration_of_dense_rows hδ hθ hCP hCT P m A B hP hm hPb hPnc hAcard hAb hAnc
      (fun x hx => (hBF x).trans (hFA x hx))
      (fun x hx y hy hBx hBy hne => hFsep x hx y hy (hBx.mono (hBF x)) (hBy.mono (hBF y)) hne)
      hBsep (fun x hx l hl => hFinc x hx l (hBF x hl)) hBmass hpoint hline
  obtain ⟨Q, m', W, hQQ₀, hWU, hQ, hQret, hmret, hm', hcfg', hregQ, hregW⟩ :=
    hregularize η s d Q₀ m₀ U hm₀ hcfg
  have hQP : Q ⊆ P := hQQ₀.trans hQ₀P
  have hWB (x : Plane) (hx : x ∈ Q) : W x ⊆ B x := (hWU x hx).trans (hUB x (hQQ₀ hx))
  refine ⟨Q, m', W, hQP, hQ, ?_, hm', ?_,
    (fun x hx => (hWB x hx).trans ((hBF x).trans (hFA x (hQP hx)))), hcfg', hregQ, hregW, ?_⟩
  · calc
      _ = δ ^ χ * ((θ / 2) * (P.card : ℝ)) := by ring
      _ ≤ δ ^ χ * Q₀.card := mul_le_mul_of_nonneg_left hQ₀ret (by positivity)
      _ ≤ _ := hQret
  · calc
      _ = δ ^ χ * ((θ / 2) * m) := by ring
      _ ≤ δ ^ χ * m₀ := mul_le_mul_of_nonneg_left hm₀ret (by positivity)
      _ ≤ _ := hmret
  · intro l hl k
    have hlB : l ∈ P.biUnion B := by
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨x, hQP hx, hWB x hx hl⟩
    have hdual : dual l ∈ Z := by
      obtain ⟨y, hy, hyl⟩ := mem_image.mp (hBunion hlB)
      simpa only [← hyl, dual_dual] using hy
    have hreverse : reverseFibre Q W l ⊆ (V (dual l)).image dual := by
      apply Finset.Subset.trans (s₂ := reverseFibre P B l) ?_ (transpose_reverse_subset P Z V l)
      intro x hx
      obtain ⟨hxQ, hlx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hQP hxQ, hWB x hxQ hlx⟩
    exact (Nat.cast_le.mpr (card_le_card (image_subset_image hreverse))).trans (hK1 (dual l) hdual k)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
