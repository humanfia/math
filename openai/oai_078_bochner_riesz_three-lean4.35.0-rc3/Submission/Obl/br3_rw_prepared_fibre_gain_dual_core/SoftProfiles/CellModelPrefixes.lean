/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellModelPrefixes.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellLocalModel
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.LocalPointPrefixes

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_succ mesh_window_factor cell)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The actual point-cell model has the requested source tolerance AND
point-prefix allowance at every binary level. All source losses precede
N; the original block constants are paid by its scale cutoff. -/
theorem cell_local_model_with_prefixes {s d θ ηlocal ψlocal Dlocal : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hθ : 0 < θ) (hηlocal : 0 < ηlocal) (hψlocal : 0 < ψlocal) (hDlocal : 0 < Dlocal) :
    ∃ η ψ : ℝ, 0 < η ∧ 0 < ψ ∧ ∀ N : ℕ,
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (m : ℝ) ≤ ρ ^ (-s - θ / 2) →
        (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (cell P (blockGrid N j) x).card = (cell P (blockGrid N j) y).card) →
        (∀ j : ℕ, j ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          (cell (T x) (blockGrid N j) l).card = (cell (T y) (blockGrid N j) l').card) →
        (∀ j : ℕ, j ≤ n → ((P.image (blockGrid N j)).card : ℝ) ≤
          ρ ^ (-ψ) * (mesh N j) ^ (-d)) →
      ∀ k : ℕ, k ≤ n →
        (∃ x ∈ P, ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
          (((T x).image (blockGrid N k)).card : ℝ)) →
      ∀ x₀ ∈ P, ∃ (Q : Finset Plane) (m' μ' : ℕ) (V : Plane → Finset Plane),
        Q ⊆ cell P (blockGrid N (n - k)) x₀ ∧ Q.Nonempty ∧
        (cell P (blockGrid N (n - k)) x₀).card ≤ 3600 * Q.card ∧
        3 * mesh N k / 4 < min Dlocal 1 ∧ 0 < m' ∧ 0 < μ' ∧
        (m : ℝ) ≤ 3136 * (m' : ℝ) * μ' ∧
        (3 * mesh N k / 4) ^ (-(s + θ / 2)) < (m' : ℝ) ∧
        Configuration (3 * mesh N k / 4) ηlocal s d m'
          (Q.image (localPoint (ρ / mesh N k) x₀)) V ∧
        (μ' : ℝ) * ((Q.image (localPoint (ρ / mesh N k) x₀)).biUnion V).card ≤
          (((cell P (blockGrid N (n - k)) x₀).biUnion T).card : ℝ) ∧
        (∀ j : ℕ,
          ((((Q.image (localPoint (ρ / mesh N k) x₀))).image (blockGrid 1 j)).card : ℝ) ≤
            (3 * mesh N k / 4) ^ (-ψlocal) * ((2 : ℝ) ^ j) ^ d) := by
  classical
  let ζ := θ / 4
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨ηM, ψM, hηM, hψM, hmodel⟩ := cell_local_model hs hs1 hd hd2 hθ hηlocal
  let η := min ηM (ζ * ψlocal / 4)
  let ψ := min ψM (ζ * ψlocal / 4)
  have hη : 0 < η := by dsimp [η]; positivity
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  have hηM' : η ≤ ηM := min_le_left _ _
  have hψM' : ψ ≤ ψM := min_le_left _ _
  have hreserve : η + ψ < ζ * ψlocal := by
    have hηr : η ≤ ζ * ψlocal / 4 := min_le_right _ _
    have hψr : ψ ≤ ζ * ψlocal / 4 := min_le_right _ _
    nlinarith
  obtain ⟨Dl, hDl, hlogcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 2 by positivity) (by norm_num : (0 : ℝ) < 32)
  obtain ⟨Dr, hDr, hthreshold⟩ := exists_relative_scale_threshold hζ (lt_min hDlocal zero_lt_one)
  refine ⟨η, ψ, hη, hψ, ?_⟩
  intro N
  obtain ⟨Dm, hDm, hM⟩ := hmodel N
  let K := 4 * (2 : ℝ) ^ d * ((2 : ℝ) ^ N) ^ d
  obtain ⟨Dc, hDc, hcoef⟩ := Submission.Obl.br3_rw_critical_endpoint.Boot.exists_coarse_loss_budget
    (show 0 < K by dsimp [K]; positivity) hζ hψlocal hreserve
  obtain ⟨Ds, hDs, hscalecost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    hζ (show 0 < 4 * (2 : ℝ) ^ N by positivity)
  refine ⟨min Dm (min Dc (min Ds (min Dl Dr))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hmcap hregP hregT hprefix k hkn hexcess x₀ hx₀
  obtain ⟨hρDm, hrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρDc, hrest⟩ := lt_min_iff.mp hrest
  obtain ⟨hρDs, hrest⟩ := lt_min_iff.mp hrest
  obtain ⟨hρDl, hρDr⟩ := lt_min_iff.mp hrest
  have hcfgM := hcfg.weaken hρ hρ1.le hηM' le_rfl le_rfl
  have hprefixM j (hj : j ≤ n) : ((P.image (blockGrid N j)).card : ℝ) ≤
      ρ ^ (-ψM) * (mesh N j) ^ (-d) :=
    (hprefix j hj).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
      (Real.rpow_nonneg (mesh_pos N j).le _))
  obtain ⟨Q, m', μ', V, hQsub, hQ, hQcard, hm', hμ', hmass, hmexcess, hcfgLocal, hlift⟩ :=
    hM ρ hρ hρDm hρ1 n hscale hprev P m T hm hcfgM hmcap hregP hregT hprefixM k hkn hexcess x₀ hx₀
  obtain ⟨x₁, hx₁, hexcess₁⟩ := hexcess
  have hsmall : Real.log 16 < θ / 2 * Real.log (1 / ρ) := by
    have h16 : 16 * ρ ^ (θ / 2) < 1 := by
      have hh := hlogcost ρ hρ hρDl
      nlinarith
    have hh := Real.log_lt_log (show 0 < 16 * ρ ^ (θ / 2) by positivity) h16
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ, Real.log_one] at hh
    rw [one_div, Real.log_inv]
    linarith
  have hcard₁ : ((T x₁).card : ℝ) ≤ ρ ^ (-s - θ / 2) := by
    rw [hcfg.card_eq x₁ hx₁]
    exact hmcap
  have hscales := scales_of_fibre_excess N k hρ hρ1 hs hs1 hθ
    (le_refl (θ / 2)) hsmall (T x₁) (hcfg.line_bound x₁ hx₁) hcard₁ hexcess₁
  let R := mesh N k
  have hR : 0 < R := mesh_pos N k
  have hRρ : R ≤ ρ ^ ζ := hscales.1.le
  have hlocalSmall : 3 * R / 4 < min Dlocal 1 := hthreshold ρ R hρ hρDr hR hRρ
  have hn : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    simp only [hn0, mesh, Nat.mul_zero, pow_zero, div_one] at hscale
    linarith
  have hfactor := mesh_window_factor N k n hkn
  have hpred : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
    simpa only [Nat.sub_add_cancel hn] using mesh_succ N (n - 1)
  have hcoefScale : (4 * (2 : ℝ) ^ N) * R ≤ 1 :=
    (mul_le_mul_of_nonneg_left hRρ (by positivity)).trans (hscalecost ρ hρ hρDs)
  have hρw : ρ ≤ 2 * mesh N (n - k) := by
    have hh := mul_le_mul_of_nonneg_right hcoefScale (mesh_pos N (n - k)).le
    have hp := hprev
    rw [hpred, hfactor] at hp
    dsimp [R] at hh
    nlinarith only [hp, hh, mesh_pos N (n - k)]
  have hrad := complementary_cell_radius hρ hρ1 hkn hscale hprev
  have hbits := local_point_all_prefixes (N := N) (a := n - k) (k := k)
    hρ hρ1 hη.le hd (div_pos hρ hR) hrad.1
    (by simpa only [Nat.sub_add_cancel hkn] using hscale) hρw hcfg.point_sep hcfg.point_nc
    (by simpa only [Nat.sub_add_cancel hkn] using hregP)
    (by simpa only [Nat.sub_add_cancel hkn] using hprefix) hx₀ hQsub
  have hcoefficient : K * ρ ^ (-(η + ψ)) ≤ (3 * R / 4) ^ (-ψlocal) := by
    apply (hcoef ρ hρ hρDc R hR hRρ).trans
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine ⟨Q, m', μ', V, hQsub, hQ, hQcard, hlocalSmall, hm', hμ', hmass,
    hmexcess, hcfgLocal, hlift, ?_⟩
  intro j
  exact (hbits j).trans (mul_le_mul_of_nonneg_right hcoefficient (by positivity))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
