-- Integrated from this LOT tree, o005/x0093, commit 6b754363,
-- Narrow/ActualSourceProfiles.lean; original attribution is retained.
import Submission.Obl.br3_ren_wang.Narrow.ReservedProfiles
import Submission.Obl.br3_ren_wang.Supercritical.Model
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.TerminalReserve

namespace Submission.Obl.br3_ren_wang.Narrow

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

theorem source_of_supercritical {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (src : Supercritical.Source ρ η s d N n P m T) : Source ρ η s d N n P m T :=
  ⟨src.cfg, src.point_cap, src.pencil_cap, src.point_regular, src.pencil_regular⟩

/-- The literal original source yields the finite profiles and point
excess used by compact scalar selection on the resolved horizon n-3.
Its input allowance is chosen BEFORE N. A post-block cutoff pays all
fixed grid/root errors and any prescribed minimum scalar horizon. -/
theorem uniform_reserved_original_profiles {s d θ ε : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hθ : 0 < θ) (hε : 0 < ε) (K₀ : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Supercritical.Source ρ η s d N n P m T → Supercritical.PointExcess ρ θ d N n P →
      ∀ x₀ ∈ P,
      K₀ ≤ n - 3 ∧ 3 ≤ n - 3 ∧ ρ ≤ mesh N (n - 3) ∧
      FiniteOriginalProfiles s d ε (ε * (n - 3 : ℕ)) (n - 3)
        (relativeGridProfile N P) (relativeGridProfile N (T x₀)) ∧
      (∃ j ≤ n - 3, d * j + (θ / 2) * (n - 3 : ℕ) ≤ relativeGridProfile N P j) := by
  let η := ε / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro N hN
  let B := (N : ℝ) * Real.log 2
  let C := Real.log 9 / B
  let E := profileGridError N
  let K := max K₀ (max 3 (max ⌈12 / ε⌉₊ (max ⌈E / ε⌉₊ ⌈2 * (C + 6) / θ⌉₊)))
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  obtain ⟨Δ, hΔ, hlong⟩ := exists_small_resolved_horizon hN K
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale hprev P m T src hexcess x₀ hx₀
  let H := n - 3
  have hHn : H ≤ n := Nat.sub_le _ _
  have hnH : n ≤ H + 3 := by dsimp only [H]; omega
  have hKH : K ≤ H := hlong ρ hρ hρΔ n H (hscale.trans (by linarith only [hρ])) hnH
  have hK₀H : K₀ ≤ H := by dsimp only [K] at hKH; omega
  have hH : 3 ≤ H := by dsimp only [K] at hKH; omega
  have h12ceil : ⌈12 / ε⌉₊ ≤ H := by dsimp only [K] at hKH; omega
  have hEceil : ⌈E / ε⌉₊ ≤ H := by dsimp only [K] at hKH; omega
  have hθceil : ⌈2 * (C + 6) / θ⌉₊ ≤ H := by dsimp only [K] at hKH; omega
  have h12 : 12 ≤ ε * H := by
    have hh := (div_le_iff₀ hε).mp ((Nat.le_ceil (12 / ε)).trans (Nat.cast_le.mpr h12ceil))
    nlinarith only [hh]
  have hE : E ≤ ε * H := by
    have hh := (div_le_iff₀ hε).mp ((Nat.le_ceil (E / ε)).trans (Nat.cast_le.mpr hEceil))
    nlinarith only [hh]
  have hθbudget : 2 * (C + 6) ≤ θ * H := by
    have hh := (div_le_iff₀ hθ).mp
      ((Nat.le_ceil (2 * (C + 6) / θ)).trans (Nat.cast_le.mpr hθceil))
    nlinarith only [hh]
  have hρH : ρ ≤ mesh N H :=
    (MI.original_scale_lt_reserved_mesh N n hN (by dsimp only [H] at hH; omega) hprev).le
  have srcN := source_of_supercritical src
  have hp := srcN.finite_original_profiles hN hρ hρ1 hη.le hs hs1 hd hd2 hscale hprev hx₀
  have hpH := hp.reserve hs hs1 hd hd2 hη.le le_rfl hH hHn hnH hE h12
  have hHprec : (H : ℝ) ≤ Real.log (1 / ρ) / B := by
    apply (le_div_iff₀ hB).mpr
    have hh := Real.log_le_log hρ hρH
    rw [log_mesh] at hh
    rw [one_div, Real.log_inv]
    dsimp only [B]
    nlinarith only [hh]
  have hθprec := mul_le_mul_of_nonneg_left hHprec hθ.le
  have heN : PointExcess ρ θ d N n P := hexcess
  obtain ⟨j, hj, he⟩ := heN.relative_log_excess srcN hN hρ
  have heH : ∃ j ≤ n, d * j + θ * H - C < relativeGridProfile N P j := by
    refine ⟨j, hj, ?_⟩
    dsimp only [C, B] at hθprec ⊢
    rw [← mul_div_assoc] at hθprec
    linarith only [he, hθprec]
  exact ⟨hK₀H, hH, hρH, hpH, hp.reserve_point_excess hd hHn hnH hθbudget heH⟩

end Submission.Obl.br3_ren_wang.Narrow
