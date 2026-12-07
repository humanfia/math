/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/PrimalRefinement.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.Predicates
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.RefinedConfigurationGain
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CoreParameters

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

/-- The actual retained primal data needed by the coarse-excess assembly.
Every conclusion concerns finite original or terminal-rounded objects.
The degree loss, tolerances, and new block length all precede old N. -/
def PrimalRefinement (s d t v : ℝ) : Prop := by
  classical
  exact ∃ a η ψ : ℝ, 0 < a ∧ 0 < η ∧ 0 < ψ ∧ ∃ J : ℕ, 0 < J ∧
    ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 < m →
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration
        ρ η s d m P T →
      (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card) →
      (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        (cell (T x) (blockGrid N j) l).card = (cell (T y) (blockGrid N j) l').card) →
      (∀ j : ℕ, j ≤ n → ((P.image (blockGrid N j)).card : ℝ) ≤
        ρ ^ (-ψ) * ((2 : ℝ) ^ (N * j)) ^ d) →
      ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + a)) * m →
    ∃ (n' : ℕ) (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
      mesh J n' ≤ (2 * ρ) / 4 ∧ (2 * ρ) / 4 < mesh J (n' - 1) ∧
      Q ⊆ P ∧ 0 < m' ∧
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration
        (2 * ρ) v s d m' Q W ∧
      (∀ x ∈ Q, W x ⊆ terminalPencil (mesh N n) P T x) ∧
      ρ ^ v * m ≤ (m' : ℝ) ∧
      (∀ j : ℕ, j ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q,
        (cell Q (blockGrid J j) x).card = (cell Q (blockGrid J j) y).card) ∧
      (∀ j : ℕ, j ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
        (cell (W x) (blockGrid J j) l).card = (cell (W y) (blockGrid J j) l').card) ∧
      (∀ l ∈ Q.biUnion W, ∀ j : ℕ,
        (((Q.filter (fun x => l ∈ W x)).image (blockGrid 1 j)).card : ℝ) ≤
          (2 * ρ) ^ (-v) * ((2 : ℝ) ^ j) ^ (d - t))

/-- The retained primal construction closes the prepared core at a fixed
pair. No input property of the supplied half graph is needed: the actual
construction may refine the original assigned graph again. -/
theorem prepared_power_of_primal_refinement {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hsgap : κ ≤ s - 2 * γ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ))
    (hrefine : ∀ v : ℝ, 0 < v → PrimalRefinement s d ((d + s) / 2 - γ) v) :
    PreparedPower s d ((d + s) / 2 - γ) θ := by
  classical
  let t := (d + s) / 2 - γ
  obtain ⟨eG, ψG, v, cG, heG, hψG, hv, hcG, hgain⟩ :=
    gain_of_retained_configuration_on_core hκ hγ hs hs1 hsd hd hgap hσgap hsgap hθ hbase
  obtain ⟨a, ηR, ψR, ha, hηR, hψR, J, hJ, hprepare⟩ := hrefine v hv
  let e := min a eG
  let η := min ηR (θ / 16)
  let ε := min ψR ψG
  let c := min 1 cG
  have he : 0 < e := lt_min ha heG
  have hη : 0 < η := lt_min hηR (by positivity)
  have hε : 0 < ε := lt_min hψR hψG
  have hc : 0 < c := lt_min zero_lt_one hcG
  have hηR' : η ≤ ηR := min_le_left _ _
  have hηθ : η ≤ θ / 16 := min_le_right _ _
  have hεR : ε ≤ ψR := min_le_left _ _
  have hεG : ε ≤ ψG := min_le_right _ _
  have hea : e ≤ a := min_le_left _ _
  have heG' : e ≤ eG := min_le_right _ _
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcG' : c ≤ cG := min_le_right _ _
  refine ⟨ε, e, η, hε, he, hη, ?_⟩
  intro N hN
  obtain ⟨DR, hDR, hR⟩ := hprepare N hN
  obtain ⟨DG, hDG, hG⟩ := hgain J N
  refine ⟨min DR DG, c, by positivity, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg _hPcap hmcap hregP hregT
    hprefix hexcess _G _hprepared
  have hqeq : q = blockGrid N := by
    funext k x i
    exact hq k x i
  subst q
  have hm : 0 < m := hcfg.2.2.2.2.1
  have hnatural :
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration
        ρ η s d m P T :=
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration.of_frozen
      hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2.1 hcfg.2.2.2.2.2
  have hprefix' {ψ : ℝ} (hψ : ε ≤ ψ) (j : ℕ) (hj : j ≤ n) :
      ((P.image (blockGrid N j)).card : ℝ) ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ (N * j)) ^ d :=
    (hprefix j hj).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  by_cases hfailure : ((P.biUnion T).card : ℝ) ≤ ρ ^ (-(t + a)) * m
  · obtain ⟨n', Q, m', W, hscale', hprev', hQP, hm', hcfg', hWT, hdegree,
        hregP', hregT', hK1⟩ :=
      hR ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n hscale hprev P m T hm
        (hnatural.weaken hρ hρ1.le hηR' le_rfl le_rfl) hregP hregT (hprefix' hεR) hfailure
    have hmcap' : (m : ℝ) ≤ ρ ^ (-s - θ / 16) := hmcap.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
    have hbound := hG ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1 η n hscale P m T hm hnatural
      hmcap' hregT (hprefix' hεG) hexcess n' hscale' hprev' Q m' W hQP hm'
      hcfg' hWT hdegree hregP' hregT' hK1
    apply le_trans _ hbound
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcG'
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e] at heG'; linarith))
        (by positivity) hcG.le) (Nat.cast_nonneg m)
  · have hlarge : ρ ^ (-(t + a)) * m < ((P.biUnion T).card : ℝ) := lt_of_not_ge hfailure
    apply le_trans _ hlarge.le
    have hpower : ρ ^ (-(t + e)) ≤ ρ ^ (-(t + a)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    have hh := mul_le_mul hc1 hpower (by positivity) zero_le_one
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
