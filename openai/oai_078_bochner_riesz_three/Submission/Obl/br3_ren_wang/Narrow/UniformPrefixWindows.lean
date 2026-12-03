-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/UniformPrefixWindows.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/UniformPrefixWindows.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PrefixWindows
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.UniformGeometry
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.RGrid

/-!
Uniform geometry of original prefix-certified pencil windows. The input
loss is chosen before `N`; the constants introduced by the block grid
are paid only in the small-scale threshold that follows `N`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- Original prefix allowances and all block constants fit into a
prescribed small power of every long window mesh. -/
theorem exists_prefix_window_line_budget {ℓ ζ : ℝ} (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ a b : ℕ, wmesh N a b ≤ ρ ^ ℓ →
      ∀ σ K : ℝ, σ ≤ 1 → K ≤ ρ ^ (-η) →
        (9 * K * ((2 : ℝ) ^ N) ^ σ) * (48 : ℝ) ^ σ ≤ (wmesh N a b) ^ (-ζ) := by
  let η := ℓ * ζ / 2
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro N
  let C : ℝ := 9 * (16 * (2 : ℝ) ^ N) ^ (2 : ℕ)
  obtain ⟨D, hD, _, hsmall⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound C hη
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD a b hwindow σ K hσ hK
  have hbase : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hcoef : 9 * ((2 : ℝ) ^ N) ^ σ * (48 : ℝ) ^ σ ≤ C := by
    calc
      _ = 9 * (((2 : ℝ) ^ N) * 48) ^ σ := by
        rw [Real.mul_rpow (by positivity) (by norm_num)]; ring
      _ ≤ 9 * (((2 : ℝ) ^ N) * 48) ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hσ) (by norm_num)
      _ ≤ C := by rw [Real.rpow_one]; dsimp only [C]; nlinarith [sq_nonneg ((2 : ℝ) ^ N - 1)]
  have hC := hsmall ρ hρ hρD.le
  have hproduct : (9 * K * ((2 : ℝ) ^ N) ^ σ) * (48 : ℝ) ^ σ ≤
      ρ ^ (-η) * ρ ^ (-η) := by
    calc
      _ ≤ (9 * ρ ^ (-η) * ((2 : ℝ) ^ N) ^ σ) * (48 : ℝ) ^ σ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num))
            (by positivity)) (by positivity)
      _ = ρ ^ (-η) * (9 * ((2 : ℝ) ^ N) ^ σ * (48 : ℝ) ^ σ) := by ring
      _ ≤ ρ ^ (-η) * ρ ^ (-η) :=
        mul_le_mul_of_nonneg_left (hcoef.trans hC) (by positivity)
  apply hproduct.trans
  rw [← Real.rpow_add hρ]
  have he : -η + -η = ℓ * (-ζ) := by dsimp only [η]; ring
  rw [he, Real.rpow_mul hρ.le]
  exact Real.rpow_le_rpow_of_nonpos (wmesh_pos N a b) hwindow (neg_nonpos.mpr hζ.le)

/-- Every long superlinear point window has its actual weighted law at
any original prefix-certified pencil dimension. Both input allowances
precede `N`, uniformly in the two selected dimensions. -/
theorem exists_uniform_prefix_window_wcfg {ℓ ζ : ℝ} (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n a b : ℕ, a ≤ b → b ≤ n → mesh N n ≤ ρ / 4 →
        ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
      ∀ (s d v σ : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 ≤ s → s ≤ 1 → 0 ≤ v → v ≤ 2 → 0 ≤ σ → σ ≤ 1 →
        Source ρ η s d N n P m T →
        (∀ k : ℕ, a ≤ k → k ≤ b →
          v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a) →
        (∀ x ∈ P, ∀ j ≤ b - a,
          (((T x).image (blockGrid N 0)).card : ℝ) ≤
            ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card) →
        ∀ x₀ ∈ P, WCfg (wmesh N a b) ((wmesh N a b) ^ (-ζ)) 8 σ v
          (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  obtain ⟨η₀, hη₀, hgeo⟩ := exists_uniform_superlinear_window_wcfg hℓ hζ
  obtain ⟨η₁, hη₁, hbud⟩ := exists_prefix_window_line_budget hℓ hζ
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨D₀, hD₀, hgeoN⟩ := hgeo N hN
  obtain ⟨D₁, hD₁, hbudN⟩ := hbud N
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d v σ P m T
    hs hs1 hv hv2 hσ hσ1 hsource hlower hprefix x₀ hx₀
  obtain ⟨hp⟩ := exact_profile_of_frozen_regularity hρ hscale hsource.cfg
    (blockGrid N) (by intro k x i; rfl) hsource.point_regular
  have hcfg := cfg_of_cfrozen (cfrozen_mono_eta hρ hρ1.le (min_le_left η₀ η₁) hsource.cfg)
  have hw := hgeoN ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n 9 a b hab hb
    hρmesh hwindow s d v P m T hs hs1 hv hv2 hcfg hp hlower x₀ hx₀
  have hK : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hη.le)
  have hKη : ρ ^ (-η) ≤ ρ ^ (-η₁) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp only [η]; linarith [min_le_right η₀ η₁])
  exact hsource.window_wcfg_change_pencil_dimension hab hb hρmesh hσ hK hprefix
    (hbudN ρ hρ (hρD.trans_le (min_le_right _ _)) a b hwindow σ (ρ ^ (-η)) hσ1 hKη) hw

end Submission.Obl.br3_ren_wang.Narrow
