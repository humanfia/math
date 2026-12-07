/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CardFreeLower.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.PrefixCounting
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FlatLower

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree

open Finset
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Forward incidence pruning and an ambient union-prefix cap repair every
original pencil to the matching centered lower exponent. No sparse degree
cap, pencil lower bound, or point-prefix bound on the assigned rows is assumed.
The source tolerance is chosen before the block length. -/
theorem lower_of_ambient_prefix {s d t κ : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hκ : 0 < κ) (hR : RWBound s d t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card =
            (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
      ∀ Q : Finset Plane, P.biUnion T ⊆ Q →
        (∀ k : ℕ, k ≤ n → ((Q.image (q k)).card : ℝ) ≤
          ρ ^ (-(κ / 8)) * ((2 : ℝ) ^ (N * k)) ^ (s + t)) →
      ∀ x ∈ P, Submission.Lib.BR3TwoSided.Lower ρ κ s (T x) := by
  classical
  obtain ⟨η, hη, hη1, hprefix⟩ := original_prefix_bound hs hs2 hd hd2 ht
    (show 0 < κ / 8 by positivity) hR
  obtain ⟨D₀, hD₀, hsmall₀⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < κ / 4 by positivity) (by norm_num : (0 : ℝ) < 4 / 3)
  refine ⟨η, hη, hη1, ?_⟩
  intro N hN
  obtain ⟨D₁, hD₁, hNprefix⟩ := hprefix N hN
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < κ / 2 by positivity) (show 0 < (2 * (2 : ℝ) ^ N) ^ s by positivity)
  refine ⟨min D₀ (min D₁ D₂), lt_min hD₀ (lt_min hD₁ hD₂), ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hregP hregT Q hUQ hQ x hx
  change mesh N n ≤ ρ / 4 at hscale
  have hρD₀ := hρD.trans_le (min_le_left _ _)
  have hρD₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hqeq : q = blockGrid N := by
    funext k v i
    exact hq k v i
  have hF := hNprefix ρ hρ hρD₁ hρ1 n hscale hprev q hq P m T hcfg hregP hregT
  have hcounts k (hkn : k ≤ n) :
      (((T x).image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-(κ / 2)) * (mesh N k) ^ (-s) := by
    have hQ' : ((Q.image (q k)).card : ℝ) ≤
        ρ ^ (-(κ / 8)) * (mesh N k) ^ (-(s + t)) := by
      simpa only [Pruning.mesh_rpow_eq, neg_neg] using hQ k hkn
    have hF' : (3 / 4 : ℝ) * (((T x).image (q k)).card : ℝ) ≤
        ρ ^ (-(κ / 8)) * (mesh N k) ^ t * ((P.biUnion T).image (q k)).card := by
      simpa only [Pruning.mesh_rpow_eq] using hF k hkn x hx
    have hbound := prefix_bound_of_ambient (q k) hρ (mesh_pos N k) hUQ hF' hQ'
    have hbound' : (((T x).image (blockGrid N k)).card : ℝ) ≤
        (4 / 3 : ℝ) * ρ ^ (-(κ / 4)) * (mesh N k) ^ (-s) := by
      simpa only [hqeq, show -(κ / 8 + κ / 8) = -(κ / 4) by ring,
        show t - (s + t) = -s by ring] using hbound
    have hcoef : (4 / 3 : ℝ) * ρ ^ (-(κ / 4)) ≤ ρ ^ (-(κ / 2)) := by
      calc
        _ = ((4 / 3 : ℝ) * ρ ^ (κ / 4)) * ρ ^ (-(κ / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hρ]
          congr 1
          ring
        _ ≤ 1 * ρ ^ (-(κ / 2)) :=
          mul_le_mul_of_nonneg_right (hsmall₀ ρ hρ hρD₀) (by positivity)
        _ = _ := one_mul _
    exact hbound'.trans
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (mesh_pos N k).le _))
  apply FlatLower.lower_of_prefix_counts hρ hs (by linarith : 2 * mesh N n ≤ ρ)
    (ψ := κ / 2)
  · simpa only [show κ - κ / 2 = κ / 2 by ring] using hsmall₂ ρ hρ hρD₂
  · intro k hkn l hl l' hl'
    change ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l')).card
    simpa only [hqeq] using hregT k hkn x hx x hx l hl l' hl'
  · exact hcounts

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree
