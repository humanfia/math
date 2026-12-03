/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellLocalModel.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalModel
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellPopulation
import Submission.Lib.BR3PrefixMass
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_coordinate_close)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell mem_cell cell_nonempty cell_subset)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning
  (grid_mesh_eq_iff_q grid_mesh_image_card mesh_rpow_eq)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A genuine coarse fibre excess gives a normalized finest-excess model
in EVERY complementary original point cell. All source tolerances precede
N. The population hypothesis of the canonical chart is derived from the
actual frozen point prefixes, and the degree witness survives the chart. -/
theorem cell_local_model {s d θ ηlocal : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hθ : 0 < θ) (hηlocal : 0 < ηlocal) :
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
        0 < m' ∧ 0 < μ' ∧
        (m : ℝ) ≤ 3136 * (m' : ℝ) * μ' ∧
        (3 * mesh N k / 4) ^ (-(s + θ / 2)) < (m' : ℝ) ∧
        Configuration (3 * mesh N k / 4) ηlocal s d m'
          (Q.image (localPoint (ρ / mesh N k) x₀)) V ∧
        (μ' : ℝ) * ((Q.image (localPoint (ρ / mesh N k) x₀)).biUnion V).card ≤
          (((cell P (blockGrid N (n - k)) x₀).biUnion T).card : ℝ) := by
  classical
  obtain ⟨η, ε, Dm, hη, hε, hDm, hmodel⟩ :=
    local_model_from_population (show 0 < θ / 4 by positivity) hηlocal hs.le hs1 hd hd2
  obtain ⟨De, hDe, hdegreecost⟩ := exists_degree_excess_cutoff s θ hθ
  obtain ⟨Dl, hDl, hlogcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < θ / 2 by positivity) (by norm_num : (0 : ℝ) < 32)
  let ψ := ε / 2
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  refine ⟨η, ψ, hη, hψ, ?_⟩
  intro N
  let C := (4 * (2 : ℝ) ^ N) ^ d
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Dp, hDp, hpopcost⟩ := Submission.Obl.br3_weighted_graph_separation.exists_small_power
    (show 0 < ε / 2 by positivity) hC
  refine ⟨min Dm (min De (min Dl Dp)), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hmcap hregP hregT hprefix k hkn hexcess x₀ hx₀
  obtain ⟨hρDm, hrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρDe, hrest⟩ := lt_min_iff.mp hrest
  obtain ⟨hρDl, hρDp⟩ := lt_min_iff.mp hrest
  obtain ⟨x₁, hx₁, hexcess⟩ := hexcess
  have hsmall : Real.log 16 < θ / 2 * Real.log (1 / ρ) := by
    have h16 : 16 * ρ ^ (θ / 2) < 1 := by
      have hh := hlogcost ρ hρ hρDl
      nlinarith
    have hh := Real.log_lt_log (show 0 < 16 * ρ ^ (θ / 2) by positivity) h16
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hρ _).ne',
      Real.log_rpow hρ, Real.log_one] at hh
    rw [one_div, Real.log_inv]
    linarith
  have hcard₁ : ((T x₁).card : ℝ) ≤ ρ ^ (-s - θ / 2) := by
    rw [hcfg.card_eq x₁ hx₁]
    exact hmcap
  have hscales := scales_of_fibre_excess N k hρ hρ1 hs hs1 hθ
    (le_refl (θ / 2)) hsmall (T x₁) (hcfg.line_bound x₁ hx₁) hcard₁ hexcess
  let R := mesh N k
  let r := ρ / R
  let A := cell P (blockGrid N (n - k)) x₀
  have hR : 0 < R := mesh_pos N k
  have hr : 0 < r := div_pos hρ hR
  have hR1 : R ≤ 1 := hscales.1.le.trans (Real.rpow_le_one hρ.le hρ1.le (by positivity))
  have hr1 : r ≤ 1 := hscales.2.le.trans (Real.rpow_le_one hρ.le hρ1.le (by positivity))
  have hscaleR : R * r = ρ := by dsimp [r]; field_simp
  have hρR : ρ ≤ R := (div_le_one hR).mp hr1
  have hAP : A ⊆ P := cell_subset _ _ _
  have hA : A.Nonempty := cell_nonempty hx₀
  have hrad := complementary_cell_radius hρ hρ1 hkn hscale hprev
  have hwr : mesh N (n - k) ≤ r := by
    dsimp [r, R]
    linarith [hrad.1, mesh_pos N (n - k)]
  have hbox : ∀ y ∈ A, |y 0 - x₀ 0| ≤ r ∧ |y 1 - x₀ 1| ≤ r := by
    intro y hy
    have hyq := (mem_cell.mp hy).2
    exact ⟨(blockGrid_coordinate_close N (n - k) y x₀ hyq 0).le.trans hwr,
      (blockGrid_coordinate_close N (n - k) y x₀ hyq 1).le.trans hwr⟩
  have hcoef : C * ρ ^ (-ψ) ≤ ρ ^ (-ε) := by
    calc
      _ = (C * ρ ^ (ε / 2)) * ρ ^ (-ε) := by
        have hp : ρ ^ (-ψ) = ρ ^ (ε / 2) * ρ ^ (-ε) := by
          rw [← Real.rpow_add hρ]
          congr 1
          dsimp [ψ]
          ring
        rw [hp]
        ring
      _ ≤ 1 * ρ ^ (-ε) := mul_le_mul_of_nonneg_right (hpopcost ρ hρ hρDp) (by positivity)
      _ = _ := one_mul _
  have hpopulation : (P.card : ℝ) ≤ ρ ^ (-ε) * r ^ (-d) * A.card := by
    have hh := complementary_cell_population hρ hρ1 hd hkn hscale hprev hregP hprefix hx₀
    change (P.card : ℝ) ≤ C * ρ ^ (-ψ) * r ^ (-d) * A.card at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Nat.cast_nonneg _))
  have hq : ∀ j x i, blockGrid N j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋ := fun _ _ _ => rfl
  have hregR : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l)).card =
      ((T y).filter (fun z => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R z =
        Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l')).card := by
    intro x hx y hy l hl l' hl'
    simpa only [R, grid_mesh_eq_iff_q N (blockGrid N) hq, cell] using
      hregT k hkn x hx y hy l hl l' hl'
  obtain ⟨F, μ, hF, hμ, hprod, hcount, huniform⟩ :=
    Submission.Lib.BR3PrefixMass.common_population P T
      (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R) m hcfg.nonempty hm hcfg.card_eq hregR
  have hcountq x (hx : x ∈ P) : ((T x).image (blockGrid N k)).card = F := by
    rw [← grid_mesh_image_card N (blockGrid N) hq k (T x)]
    exact hcount x hx
  have hexF : ρ ^ (-θ) * R ^ (-s) < (F : ℝ) := by
    rw [hcountq x₁ hx₁] at hexcess
    simpa only [R, mesh_rpow_eq, neg_neg] using hexcess
  obtain ⟨Q, m', μ', V, hQA, hQ, hQcard, hm', hμ', _, hFbound, hmass, hlocal, hlift⟩ :=
    hmodel ρ R r hρ hρDm hR hR1 hr hr1 hscaleR hscales.1.le P A T m F μ
      hcfg hAP hA x₀ (hcfg.point_bound x₀ hx₀).1 hbox hpopulation hF hμ hprod.symm
      (fun x hx => hcount x (hAP hx)) (fun x hx => huniform x (hAP hx))
  refine ⟨Q, m', μ', V, hQA, hQ, hQcard, hm', hμ', hmass, ?_, hlocal, hlift⟩
  exact degree_excess_survives_zoom hρ hR hρR hθ
    (hdegreecost ρ hρ hρDe R hR hscales.1.le) hexF hFbound

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
