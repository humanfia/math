/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/TerminalPreparation.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Preparation
import Submission.Obl.k4_finite_width_path_realization.Toolkit.WidthWindow

/-! The terminal numerical part of finite-width path preparation, with complete
exact problems chosen before their fixed-format resolution systems. -/

namespace Submission.Obl.k4_finite_width_path_realization

open Filter

/-- A finite cutoff gives bad problems with arbitrary relative-profile and
time accuracy, and true terminal systems whose every chart has controlled
narrowness. The bad horizon margin is fixed before either approximation. -/
theorem exists_prepared_terminal_family {ds rate S η : ℝ}
    (es : ExtremalSetup ds rate S η) (hi : InitialHorizon)
    (hbw : BoundedWidth ds rate S η) :
    ∃ ell : ℝ, 0 ≤ ell ∧ ∀ ζ : ℝ, 0 < ζ → ∃ a : ℝ, 0 < a ∧
      ∀ e t : ℝ, 0 < e → 0 < t → ∃ p : ExactProblem,
        NearMaximizer ds rate S η t p ∧
        ¬ NarrowTerminal p.1 (rate + a) (ell + ζ) ∧
        (∀ r : ℝ, 0 ≤ r → r ≤ p.1.L →
          |p.1.f r - p.1.f 0 - ds * r| ≤ e * p.1.L) ∧
        ∃ M D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ b : Atlas p.1 k,
          1 ≤ b.κ ∧ p.1.K k ≤ b.κ ∧ b.κ ≤ p.1.N k ^ ε ∧
          (p.1.N k ^ (rate - e) < (2 : ℝ) ^ b.T ∧
            (2 : ℝ) ^ b.T ≤ p.1.N k ^ (rate + e)) ∧
          (∀ i, p.1.N k ^ (-(ell + ζ)) < |Matrix.det (b.Q i)| * (4 : ℝ) ^ b.T ∧
            |Matrix.det (b.Q i)| * (4 : ℝ) ^ b.T ≤
              p.1.N k ^ (-max 0 (ell - ζ) + ε)) ∧ b.TrueAt M D p.1.L := by
  obtain ⟨ell, hell, _, hlower, habove⟩ := es.exists_optimal_width hi hbw
  refine ⟨ell, hell, fun ζ hζ => ?_⟩
  obtain ⟨a, ha, hbad⟩ := habove ζ hζ
  refine ⟨a, ha, fun e t he ht => ?_⟩
  let δ := min (a / 2) (e / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ ≤ a := le_trans (min_le_left _ _) (by linarith)
  have hδe : δ ≤ e := le_trans (min_le_right _ _) (by linarith)
  obtain ⟨tnarrow, htnarrow, hnarrow⟩ := hlower ζ hζ (δ / 2) (by positivity)
  obtain ⟨tprofile, htprofile, hprofile⟩ := es.profile_on_near_maximizers he
  let u := min t (min tnarrow (min tprofile (e / 2)))
  have hu : 0 < u := lt_min ht (lt_min htnarrow (lt_min htprofile (by positivity)))
  have hut : u ≤ t := min_le_left _ _
  have hun : u ≤ tnarrow :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hup : u ≤ tprofile :=
    le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (min_le_left _ _)
  have hue : u ≤ e / 2 :=
    le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (min_le_right _ _)
  obtain ⟨p, hp, hnot⟩ := hbad u hu
  have hH : rate - e < horizon p.1 :=
    lt_of_le_of_lt (by linarith) hp.2.2.2.2
  have hnot' : ¬ NarrowTerminal p.1 (rate + δ) (ell + ζ) := by
    intro h
    exact hnot (h.mono p.2 (by linarith) le_rfl)
  obtain ⟨M, D, hwindow⟩ := terminal_time_width_window p.2 hH
    (by linarith : rate + δ / 2 < rate + δ) (hnarrow p (hp.mono hun)) hnot'
  refine ⟨p, hp.mono hut, hnot, hprofile u hup p hp, M, D, fun ε hε => ?_⟩
  apply (hwindow ε hε).mono
  intro k hk
  obtain ⟨b, hκ, hK, hκN, hT, hwidth, htrue⟩ := hk
  have hN : 1 ≤ p.1.N k := le_trans (by norm_num) (p.2.N_ge k)
  exact ⟨b, hκ, hK, hκN,
    ⟨hT.1, hT.2.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))⟩,
    hwidth, htrue⟩

end Submission.Obl.k4_finite_width_path_realization
