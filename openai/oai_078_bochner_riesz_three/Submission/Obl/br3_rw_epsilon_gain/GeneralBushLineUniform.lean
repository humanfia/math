-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushLineUniform.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushLineFrostman
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushProfiles

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped Classical

/-- Actual window line parameters satisfy the full `2s` nonconcentration
bound, with constants fixed before the number of scales. -/
theorem window_line_frostman_uniform {s θ ν : ℝ} (hs : 0 ≤ s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → ε + κ ≤ ν * (θ - s) / 64 → 0 < n →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ a h : ℕ, a ≤ n → h ≤ n →
        2 * palScale r n a ≤ palScale r n h → 10 * r ≤ palScale r n h →
        21440 * palBase r n * palScale r n h ≤ 1 / 2 →
      ∀ T ∈ S.image (fun q => tb h (tb a (cls q))),
      ∀ p₀ ∈ S.image Prod.fst, ∀ c : ℝ, r ≤ c → r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2 →
      ∀ d : ℝ, (∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) →
      ∀ x y ρ' : ℝ, palScale r n a / (100 * palScale r n h) ≤ ρ' →
      (((windowLines S cls tb a h T).filter (fun j =>
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).1 - x| ≤ ρ' ∧
        |(tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
          (4 * (16 * palScale r n h)) j).2 - y| ≤ ρ')).card : ℝ) ≤
      lineFrostmanConstant r s ε c (r ^ (-ν)) (S.image cls).card d (palBase r n) *
        ρ' ^ (2 * s) * (windowLines S cls tb a h T).card := by
  obtain ⟨r₀, hr₀, hr₀4, hmoment⟩ := single_tube_pin_moment hs hsθ hθ hν hν1
  refine ⟨r₀, hr₀, hr₀4, ?_⟩
  intro r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hn H a h ha hh hδρ hrρ hρsmall
    T hT p₀ hp₀ c hrc hcfar d hunif x y ρ' hρ'
  have hr := H.fail.r_pos
  have hr1 : r < 1 := by linarith [hsmall.trans hr₀4]
  exact H.window_line_frostman_of_moments hs (hsθ.trans_le hθ).le hn hr1 ha hh
    hδρ hrρ hρsmall hT hp₀ hrc hcfar (r ^ (-ν)) (by positivity)
    (fun i hi hrw hw2 => hmoment r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hn H
      i hi hrw hw2) hunif x y ρ' hρ'

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
