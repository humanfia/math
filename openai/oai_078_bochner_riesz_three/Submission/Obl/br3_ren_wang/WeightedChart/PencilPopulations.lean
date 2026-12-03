-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PencilPopulations.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.Supercritical.Model
import Submission.Lib.BR3PrefixMass

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

/-- The ACTUAL exactly regular original pencil supplies positive natural
populations and occupied counts at ALL levels, common across all pins.
Their product is the original m, including all original root cells. -/
theorem actual_pencil_populations {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d N n P m T) :
    ∃ μ F : ℕ → ℕ, ∀ j ≤ n,
      0 < μ j ∧ 0 < F j ∧ F j * μ j = m ∧
      (∀ x ∈ P, ((T x).image (blockGrid N j)).card = F j) ∧
      (∀ x ∈ P, ∀ b ∈ (T x).image (blockGrid N j),
        ((T x).filter (fun l => blockGrid N j l = b)).card = μ j) := by
  have hcommon (j : ℕ) : ∃ F μ : ℕ, 0 < F ∧ 0 < μ ∧ F * μ = m ∧
      (∀ x ∈ P, ((T x).image (blockGrid N (min j n))).card = F) ∧
      (∀ x ∈ P, ∀ b ∈ (T x).image (blockGrid N (min j n)),
        ((T x).filter (fun l => blockGrid N (min j n) l = b)).card = μ) :=
    Submission.Lib.BR3PrefixMass.common_population P T (blockGrid N (min j n)) m
      src.cfg.1 src.cfg.2.2.2.2.1 (fun x hx => (src.cfg.2.2.2.2.2 x hx).1)
      (src.pencil_regular (min j n) (min_le_right _ _))
  choose F μ hF hμ hprod hcount hpop using hcommon
  refine ⟨μ, F, ?_⟩
  intro j hj
  refine ⟨hμ j, hF j, hprod j, ?_, ?_⟩
  · simpa only [min_eq_left hj] using hcount j
  · simpa only [min_eq_left hj] using hpop j

end Submission.Obl.br3_ren_wang.WeightedChart
