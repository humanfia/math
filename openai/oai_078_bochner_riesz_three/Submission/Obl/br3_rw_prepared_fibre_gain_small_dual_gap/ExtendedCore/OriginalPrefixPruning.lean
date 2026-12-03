-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/OriginalPrefixPruning.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.GlobalCoarse
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseLikelihood
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalPrefixPruning

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (roundGrid WCfg Adm CFrozen IΩ unif window_bound_of_RFrozen)

/-- Original-pair R controls reverse occupied point cells directly. The
coarse and fine line labels are actual nested labels; the output retains
original incidences. The explicit smallness conditions are the ordinary R
thinning and robust-selection budgets. There is no dual-core hypothesis. -/
theorem prune {K : Type*} [DecidableEq K]
    {ρ C s d t α ηR η D c θ δ ε : ℝ} {M : ℕ}
    (hM : 0 < M) (hρ : 0 < ρ) (hρM : ρ ≤ 1 / (M : ℝ)) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hc : 0 ≤ c) (hθ : 0 < θ) (hδ : 0 < δ) (hε : 0 < ε)
    (hR : ∀ r : ℝ, 0 < r → r < D → ∀ (Q : Finset Plane) (n : ℕ)
      (U : Plane → Finset Plane), CFrozen r ηR s d Q n U →
        c * r ^ (-t + α) * n ≤ ((Q.biUnion U).card : ℝ))
    (hscale : 8 * (1 / (M : ℝ)) < D)
    (hthin : (17 : ℝ) ^ 2 * (1 / (M : ℝ)) ^ (-η) ≤
      (8 * (1 / (M : ℝ))) ^ (-ηR))
    (hbudget : 4 / δ * (9 * C) ≤ (1 / (M : ℝ)) ^ (-η))
    (hgain : 4 < δ * (c * (8 * (1 / (M : ℝ))) ^ (-t + α) / (17 : ℝ) ^ 2) * θ)
    (P : Finset Plane) (T : Plane → Finset Plane) (m π : ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hπ : 0 < π)
    (hpop : ∀ y ∈ P.image (roundGrid (1 / (M : ℝ))),
      (CoarseMixture.fibre P (roundGrid (1 / (M : ℝ))) y).card = π)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hPNC : Nonconcentrated ρ d C P)
    (hTNC : ∀ x ∈ P, Nonconcentrated ρ s C (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (g : Plane → K) (F : K → Plane)
    (hfg : ∀ l, roundGrid (1 / (M : ℝ)) l = F (g l)) (J : ℕ) :
    ∃ V : Finset (IΩ P T),
      1 - (J * δ + 36 / (1 / (M : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ J) - ε ≤
        ∑ ω ∈ V, unif P m ∧
      ∀ b : K, ε * (((V.filter (fun ω => g ω.1.2 = b)).image
        (fun ω => roundGrid (1 / (M : ℝ)) ω.1.1)).card : ℝ) ≤
          θ * (P.image (roundGrid (1 / (M : ℝ)))).card := by
  have hh : 0 < 1 / (M : ℝ) := by positivity
  have hh1 : 1 / (M : ℝ) ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact (div_le_one (by positivity : (0 : ℝ) < M)).mpr hM1
  have hW5 := GlobalCoarse.configuration hM hρ hρM hC hs hs2 hd hd2
    P T m π hP hm hπ hpop hcard hPb hTb hPNC hTNC hinc
  have hW : WCfg (1 / (M : ℝ)) (9 * C) 8 s d
      (P.image (roundGrid (1 / (M : ℝ))))
      (CoarseMixture.lines P T (roundGrid (1 / (M : ℝ))))
      (CoarseMixture.weight P T (roundGrid (1 / (M : ℝ))) m) := by
    refine ⟨hW5.A_nonneg, hW5.ne, hW5.box, hW5.sep, hW5.nc, hW5.nonneg,
      hW5.total, hW5.lbox, hW5.lsep, ?_, hW5.lnc⟩
    intro y hy L hL
    exact (hW5.inc y hy L hL).trans (by linarith)
  have hX := window_bound_of_RFrozen hR hc hh hscale hthin
    (fun _ => True) (fun _ _ _ _ => trivial)
  exact CoarseLikelihood.prune_from_bound hh hh1 hθ hδ hε P T _ g F hfg
    m π hP hm hcard hpop hW (fun Q n U hU => hX Q n U hU trivial) hbudget hgain J

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalPrefixPruning
