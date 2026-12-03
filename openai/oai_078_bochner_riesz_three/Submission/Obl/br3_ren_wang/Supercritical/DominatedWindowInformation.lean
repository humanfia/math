-- Adapted from this LOT tree, o209/x0826, commit 8b86d4df.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/DominatedWindowInformation.lean.
-- Existing provenance retained. The source interface is weakened to uncapped RegularSource.
import Submission.Obl.br3_ren_wang.Supercritical.PowerWindowLikelihood
import Submission.Obl.br3_ren_wang.Supercritical.OrdinaryChain
import Submission.Lib.BR3RobustInformation

/-!
The original geometric window bad mass controls information under ANY
dominated later law. Both original conditional marginals stay fixed.
The domination constant may be a positive power of inverse precision.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3RobustInformation
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI
open scoped Classical

section Window

variable {N a b : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
  [Nonempty (IΩ P T)]

/-- The geometric bad event is exactly the bad likelihood event for
the FULL ORIGINAL conditional product. -/
theorem window_bad_iff_original_likelihood (hab : a ≤ b) (hP : P.Nonempty)
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P)
    {θ : ℝ} (hθ : 0 < θ) (ω : IΩ P T) :
    BadAt N a b P T m θ ω.1 ↔
      θ * fiberMass (fun _ => unif P m)
          (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v))
          (gLab N a b P T ω, cLab N b P T ω, cLab N a P T ω) <
        conditionalProductReference (fun _ => unif P m)
          (gLab N a b P T) (cLab N b P T) (cLab N a P T)
          (gLab N a b P T ω, cLab N b P T ω, cLab N a P T ω) := by
  have hg := good_iff hab hP hm hT hreg (-Real.log θ) ω
  have he : Real.exp (-(-Real.log θ)) = θ := by
    rw [neg_neg, Real.exp_log hθ]
  rw [he] at hg
  have he' : Real.exp (-Real.log θ) = θ⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hθ]
  rw [he'] at hg
  have hC : 0 < fm (fun _ : IΩ P T => unif P m) (cLab N a P T) ω :=
    fm_pos (fun _ => (unif_pos hP hm).le) _ (unif_pos hP hm)
  change _ ↔ θ * fm (fun _ => unif P m)
      (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v)) ω <
    (fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N a P T v)) ω *
      fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v)) ω) /
        fm (fun _ => unif P m) (cLab N a P T) ω
  rw [lt_div_iff₀ hC]
  have hb : BadAt N a b P T m θ ω.1 ↔ ¬ (θ⁻¹ *
      (fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N a P T v)) ω *
        fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v)) ω) ≤
      fm (fun _ => unif P m)
        (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v)) ω *
          fm (fun _ => unif P m) (cLab N a P T) ω) := by
    simpa only [not_not] using not_congr hg.symm
  rw [hb, not_le]
  constructor
  · intro h
    have hh := mul_lt_mul_of_pos_left h hθ
    simpa only [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] using hh
  · intro h
    apply (mul_lt_mul_iff_of_pos_left hθ).mp
    simpa only [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] using h

/-- Per-parent geometric bad mass is converted to global ORIGINAL
conditional-likelihood mass, using actual incidence counts. -/
theorem original_window_likelihood_bad_mass_le (hab : a ≤ b) (hP : P.Nonempty)
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P)
    {θ β : ℝ} (hθ : 0 < θ)
    (hβ : ∀ x₀ ∈ P,
      ∑ y ∈ wY N a b P x₀,
        ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
          θ * wν N a b P T m x₀ y L <
            νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L),
          wν N a b P T m x₀ y L ≤ β * (wY N a b P x₀).card) :
    (∑ ω : IΩ P T, if θ * fiberMass (fun _ => unif P m)
        (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v))
        (gLab N a b P T ω, cLab N b P T ω, cLab N a P T ω) <
      conditionalProductReference (fun _ => unif P m)
        (gLab N a b P T) (cLab N b P T) (cLab N a P T)
        (gLab N a b P T ω, cLab N b P T ω, cLab N a P T ω)
      then unif P m else 0) ≤ β := by
  have hcount := bad_count_le hab hm hreg θ β hβ
  have hPm : (0 : ℝ) < P.card * m :=
    mul_pos (by exact_mod_cast hP.card_pos) (by exact_mod_cast hm)
  calc
    _ = ∑ ω : IΩ P T, if BadAt N a b P T m θ ω.1 then unif P m else 0 := by
      apply sum_congr rfl
      intro ω _
      rw [window_bad_iff_original_likelihood hab hP hm hT hreg hθ ω]
    _ = (((incPairs P T).filter (BadAt N a b P T m θ)).card : ℝ) * unif P m := by
      rw [sum_coe_sort (incPairs P T)
        (fun z => if BadAt N a b P T m θ z then unif P m else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ β := by
      unfold unif
      rw [mul_one_div, div_le_iff₀ hPm]
      simpa only [mul_assoc] using hcount

/-- Arbitrary dominated restrictions retain original window
information, with only two logarithmic marginal-change costs. -/
theorem dominated_window_information_ge (hab : a ≤ b) (hP : P.Nonempty)
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K θ β : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hsmall : K * β < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hβ : ∀ x₀ ∈ P,
      ∑ y ∈ wY N a b P x₀,
        ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
          θ * wν N a b P T m x₀ y L <
            νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L),
          wν N a b P T m x₀ y L ≤ β * (wY N a b P x₀).card) :
    (1 - K * β) * -Real.log θ - 2 * Real.log K - Real.log 2 ≤
      information (tableMeasure q) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  exact conditional_information_lower_of_original_likelihood
    (fun _ => unif P m) q (fun _ => (unif_pos hP hm).le) hq
    (sum_unif hP hm hT) hq1 hK hdom hsmall hθ hθ1
    (gLab N a b P T) (cLab N b P T) (cLab N a P T)
    (original_window_likelihood_bad_mass_le hab hP hm hT hreg hθ hβ)

end Window

/-- The positive-power likelihood estimate holds after any dominated
change of law. Inactive rates contribute zero before the explicit
logarithmic density losses. -/
theorem WindowLikelihoodAt.dominated_information_ge
    {σ v r ℓ ε η ξ D ρ s d K : ℝ} {N n a b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)]
    (h : WindowLikelihoodAt σ v r ℓ ε η ξ N D)
    (hρ : 0 < ρ) (hρD : ρ < D) (hρ1 : ρ < 1) (hℓ : 0 < ℓ)
    (hab : a ≤ b) (hb : b ≤ n) (hscale : mesh N n ≤ ρ / 4)
    (hρmesh : ρ ≤ mesh N b) (hwindow : wmesh N a b ≤ ρ ^ ℓ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsrc : RegularSource ρ η s d N n P m T)
    (hlower : ∀ k : ℕ, a ≤ k → k ≤ b →
      v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a)
    (hprefix : ∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (hK : 1 ≤ K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (hsmall : K * ρ ^ ξ < 1) :
    (1 - K * ρ ^ ξ) * max (r - ε) 0 * Real.log (1 / wmesh N a b) -
        2 * Real.log K - Real.log 2 ≤
      information (tableMeasure q) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  have hprob := tableMeasure_probability q hq hq1
  by_cases hactive : ε ≤ r
  · have hw : 0 < wmesh N a b := wmesh_pos N a b
    have hw1 : wmesh N a b ≤ 1 :=
      (hwindow.trans_lt (Real.rpow_lt_one hρ.le hρ1 hℓ)).le
    have hbad := h ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow
      s d P m T hs hs1 hsrc hlower hprefix
    have hh := dominated_window_information_ge hab hsrc.cfg.1 hsrc.cfg.2.2.2.2.1
      (fun x hx => (hsrc.cfg.2.2.2.2.2 x hx).1) (hsrc.point_regular b hb)
      q hq hq1 (lt_of_lt_of_le zero_lt_one hK) hdom hsmall
      (Real.rpow_pos_of_pos hw (r - ε))
      (Real.rpow_le_one hw.le hw1 (by linarith)) hbad
    have he : -Real.log (wmesh N a b ^ (r - ε)) =
        (r - ε) * Real.log (1 / wmesh N a b) := by
      rw [Real.log_rpow hw]
      simp only [one_div, Real.log_inv]
      ring
    rw [he] at hh
    rw [max_eq_left (by linarith : 0 ≤ r - ε)]
    convert hh using 1 <;> ring
  · rw [max_eq_right (by linarith : r - ε ≤ 0), mul_zero, zero_mul]
    have hi := information_nonneg (tableMeasure q)
      (X := gLab N a b P T) (Y := cLab N b P T) (Z := cLab N a P T)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have hlogK := Real.log_nonneg hK
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hi, hlogK, hlog2]

end Submission.Obl.br3_ren_wang.Supercritical
