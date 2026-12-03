import Submission.Obl.k4_profile_adapted_quadratic_completion.LayerMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.Rescaling
import Submission.Obl.k4_profile_adapted_quadratic_completion.LargeRhoNumerics

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MeasureTheory MvPolynomial Set Filter
open Submission.Lib.K4XInterface
open Submission.Obl.k4_finite_affine_candidate_return

noncomputable section

/-- For rho at least one half, the exact direct exit follows from the
original path and residual alone, for every potential degree. -/
theorem completionAt_large_rho (cc J D q : ℕ) (d₁ κ₁ S η ρ e : ℝ)
    (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ)
    (hd : 0 ≤ d₁) (hρ : 1 / 2 ≤ ρ)
    (hgrid : Model.Grid κ₁ ρ m s gain δ₀ u0) :
    Model.CompletionAt cc J D q d₁ κ₁ S η ρ e m s gain δ₀ u0 := by
  intro N K L d W ω ν E P B f g G hpb hprofile Mp Dp Mf Df
  rcases hpb with ⟨hN, hNlim, hK, hL, hdim, hdim1, hS, hη, hrest⟩
  obtain ⟨Mb, Db, hbasic⟩ := hrest.1
  refine ⟨Mp, 0, ?_⟩
  intro Mi Di hMi hDi ε hε
  refine ⟨1, by norm_num, by norm_num, ε / 4, by positivity, ?_⟩
  have hbig : ∀ᶠ k in atTop, 4 ≤ N k ^ (ε / 4) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 4)).comp hNlim).eventually_ge_atTop 4
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hbig
  refine ⟨k₀, ?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHmass hatlas
  let p : PathData (W k) :=
    { r := r, T := T, nw := nw, κ := κ, C := C, lev := lev, par := par,
      world := γ, bin := j, center := c, velocity := u, frame := Q, test := R,
      assigned := A, counted := F, lists := lst }
  have hp : p.Valid 0 (N k) L (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp (ε / 4) :=
    (valid_iff_criticalPath p (N k) L (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp (ε / 4)).2 hpath
  have hκ : 0 < p.κ := lt_of_lt_of_le one_pos hp.one_le_slack
  have hm : 0 < m := hgrid.1.1
  have hgain : 0 < gain := hgrid.2.1
  have hν : ∀ w, IsProbabilityMeasure (ν k w) := fun w => ((hbasic k).2.2.2.1 w).1
  have hω0 : ∀ w, 0 ≤ ω k w := (hbasic k).2.1
  have hω : ∑ w, ω k w = 1 := (hbasic k).2.2.1
  obtain ⟨b, hb, hbmass⟩ := exists_dense_path_entry_at_level hp hν hω0 hω H
    (fun w => (hH w).2) (by dsimp [p]; positivity : 0 < p.κ⁻¹ / 2) hHmass 0 hm
  have hNk : 1 < N k := lt_of_lt_of_le (by norm_num) (hN k)
  obtain ⟨hslack, hcoarse, hvalue, hmassnum⟩ := large_rho_scalar_budgets
    (r := p.r (p.lev b)) hNk hκ hρ hgain.le hL.le hε hd hp.slack_le (hk₀ k hk)
  have hroom : p.r (p.lev b) + 2 * gain * L ≤ L := by
    rw [hb]
    exact grid_first_level_room hgrid hL.le (hp.level_bounds 0 hm).1
  have hB : 0 ≤ B k (p.world b) :=
    le_of_lt (((hbasic k).2.2.2.1 (p.world b)).2.1)
  have hmass : ENNReal.ofReal (N k ^ (-((d₁ * gain + ρ * gain) * L) - ε) /
      (2 : ℝ) ^ p.T (p.lev b)) * ν k (p.world b) (p.assigned b) ≤
      ((ν k (p.world b)).prod volume) (H (p.world b) ∩ p.counted b) := by
    apply le_trans _ hbmass
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [hb]
    exact div_le_div_of_nonneg_right hmassnum (by positivity)
  have hout := directCandidate_of_rescaled_path_entry hp hNk.le hMi H d₁ ρ gain ε gain b
    le_rfl hgrid.2.2.1 hroom hB hslack hcoarse hvalue hmass
  exact Or.inr (Or.inl hout)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
