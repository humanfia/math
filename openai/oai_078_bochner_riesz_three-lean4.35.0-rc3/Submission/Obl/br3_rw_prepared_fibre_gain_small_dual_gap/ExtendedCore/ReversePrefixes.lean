-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/ReversePrefixes.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalPrefixPruning
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.SimultaneousCells

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixes

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid CFrozen)

/-- Original-pair incidence rates control all specified reverse prefixes on
one actual retained graph. This explicit finite version is independent of
any restrictions on the dual dimensions. -/
theorem prune {I B : Type*} [DecidableEq I] [DecidableEq B]
    {ρ C s d t α ηR η D c : ℝ} (S : Finset I) (M : I → ℕ)
    (θ δ ε : I → ℝ) (J : I → ℕ)
    (hM : ∀ i ∈ S, 0 < M i) (hρ : 0 < ρ)
    (hρM : ∀ i ∈ S, ρ ≤ 1 / (M i : ℝ)) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hθ : ∀ i ∈ S, 0 < θ i) (hδ : ∀ i ∈ S, 0 < δ i)
    (hε : ∀ i ∈ S, 0 < ε i)
    (hR : ∀ r : ℝ, 0 < r → r < D → ∀ (Q : Finset Plane) (n : ℕ)
      (U : Plane → Finset Plane), CFrozen r ηR s d Q n U →
        c * r ^ (-t + α) * n ≤ ((Q.biUnion U).card : ℝ))
    (hscale : ∀ i ∈ S, 8 * (1 / (M i : ℝ)) < D)
    (hthin : ∀ i ∈ S, (17 : ℝ) ^ 2 * (1 / (M i : ℝ)) ^ (-η) ≤
      (8 * (1 / (M i : ℝ))) ^ (-ηR))
    (hbudget : ∀ i ∈ S, 4 / δ i * (9 * C) ≤ (1 / (M i : ℝ)) ^ (-η))
    (hgain : ∀ i ∈ S,
      4 < δ i * (c * (8 * (1 / (M i : ℝ))) ^ (-t + α) / (17 : ℝ) ^ 2) * θ i)
    (g : Plane → B) (F : I → B → Plane)
    (hfg : ∀ i ∈ S, ∀ l, roundGrid (1 / (M i : ℝ)) l = F i (g l))
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (π : I → ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hπ : ∀ i ∈ S, 0 < π i)
    (hpop : ∀ i ∈ S, ∀ y ∈ P.image (roundGrid (1 / (M i : ℝ))),
      (CoarseMixture.fibre P (roundGrid (1 / (M i : ℝ))) y).card = π i)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hPNC : Nonconcentrated ρ d C P)
    (hTNC : ∀ x ∈ P, Nonconcentrated ρ s C (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
      (1 - ∑ i ∈ S, ((J i : ℝ) * δ i +
          36 / (1 / (M i : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ J i + ε i)) *
        (P.card : ℝ) * m ≤ ∑ x ∈ P, ((G x).card : ℝ) ∧
      ∀ i ∈ S, ∀ b : B,
        ε i * (((P.filter (fun x => ∃ l ∈ G x, g l = b)).image
          (roundGrid (1 / (M i : ℝ)))).card : ℝ) ≤
            θ i * (P.image (roundGrid (1 / (M i : ℝ)))).card := by
  classical
  have hresult := SimultaneousCells.assemble S P T m hP hm hcard
    (fun i => roundGrid (1 / (M i : ℝ))) g ε
    (fun i => (J i : ℝ) * δ i +
      36 / (1 / (M i : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ J i + ε i)
    (fun i => θ i * (P.image (roundGrid (1 / (M i : ℝ)))).card)
    (fun i hi => (hε i hi).le) (by
    intro i hi
    obtain ⟨V, hV, hcells⟩ := OriginalPrefixPruning.prune (hM i hi) hρ (hρM i hi) hC
      hs hs2 hd hd2 hc (hθ i hi) (hδ i hi) (hε i hi) hR
      (hscale i hi) (hthin i hi) (hbudget i hi) (hgain i hi)
      P T m (π i) hP hm (hπ i hi) (hpop i hi) hcard hPb hTb hPNC hTNC hinc
      g (F i) (hfg i hi) (J i)
    refine ⟨V, ?_, hcells⟩
    linarith)
  obtain ⟨G, hG⟩ := hresult
  exact ⟨G, hG⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixes
