/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/ProfileWindow.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowPrefixes
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowTerm
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileLinearWindows

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos cell)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open scoped Classical

/-- The regularity needed by the information chain is a field of the original
exact point profile. No new regularization is performed in a window. -/
theorem regAt_of_exact_profile {N n B R b : ℕ} {P : Finset Plane}
    (hp : ExactProfile n B R P (blockGrid N)) (hb : b ≤ n) : RegAt N b P := by
  intro x hx y hy
  exact (hp.cell_card b hb x hx).trans (hp.cell_card b hb y hy).symm

/-- Construct the actual conditional window law directly from an original
configuration and a population bound on its exact point profile. -/
theorem window_wcfg_of_profile {N n R a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {ρ η s d₀ v K A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 ≤ η) (hρmesh : ρ ≤ mesh N b) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hK : 1 ≤ K) (hpointA : 9 * K * (16 * (2 : ℝ) ^ N) ^ v ≤ A)
    (hlineA : ρ ^ (-η) * (48 : ℝ) ^ s ≤ A)
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hcfg : Cfg ρ η s d₀ P m T)
    (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (hp.population k : ℝ) ≤ K * (mesh N k / mesh N a) ^ v * hp.population a)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    WCfg (wmesh N a b) A 8 s v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  apply window_wcfg N a b hab hρ hρmesh hs hv
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hη))
    hK hpointA hlineA P T m hcfg.2.2.2.2.1
    (fun z hz => (hcfg.2.1 z hz).1)
    (fun z hz => (hcfg.2.2.2.2.2 z hz).1)
    (fun z hz l hl => ((hcfg.2.2.2.2.2 z hz).2.1 l hl).1)
    (fun z hz => (hcfg.2.2.2.2.2 z hz).2.2.2.1)
    (fun z hz => (hcfg.2.2.2.2.2 z hz).2.2.2.2)
    hp.population (fun k hk => hp.cell_card k (hk.trans hbn)) hprofile x₀ hx₀

/-- A superlinear profile piece supplies an R window at its selected lower
dimension. Its geometric constant contains no population error. -/
theorem window_wcfg_of_superlinear {N n R a b : ℕ} (hN : 0 < N)
    (hab : a ≤ b) (hbn : b ≤ n)
    {ρ η s d₀ v A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η)
    (hρmesh : ρ ≤ mesh N b) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hpointA : 9 * (16 * (2 : ℝ) ^ N) ^ v ≤ A)
    (hlineA : ρ ^ (-η) * (48 : ℝ) ^ s ≤ A)
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hcfg : Cfg ρ η s d₀ P m T)
    (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hlower : ∀ k, a ≤ k → k ≤ b →
      v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    WCfg (wmesh N a b) A 8 s v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  apply window_wcfg_of_profile hab hbn hρ hρ1 hη hρmesh hs hv le_rfl
    (by simpa using hpointA) hlineA hcfg hp (x₀ := x₀) (hx₀ := hx₀)
  intro k hak hkb
  simpa only [one_mul] using
    population_ratio_of_profile_lower hN hp hcfg.1 hak (hkb.trans hbn) (hlower k hak hkb)

/-- A controlled point-profile chord gives the actual B-window geometry.
The error is relative to the window length, with the original population
function retained throughout. -/
theorem window_wcfg_of_chord_controlled {N n R a b : ℕ} (hN : 0 < N)
    (hab : a < b) (hbn : b ≤ n)
    {ρ η s d₀ ε A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η)
    (hρmesh : ρ ≤ mesh N b) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hcfg : Cfg ρ η s d₀ P m T)
    (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hchord : ChordControlled (gridLogProfile N P) ε a b)
    (hv : 0 ≤ chordSlope (gridLogProfile N P) a b)
    (hpointA : 9 * (mesh N (b - a)) ^ (-ε) * (16 * (2 : ℝ) ^ N) ^
      chordSlope (gridLogProfile N P) a b ≤ A)
    (hlineA : ρ ^ (-η) * (48 : ℝ) ^ s ≤ A)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    WCfg (wmesh N a b) A 8 s (chordSlope (gridLogProfile N P) a b)
      (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  have hmesh1 : mesh N (b - a) ≤ 1 := by
    simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using
      Submission.Obl.br3_rw_multiscale_of_expansion.mesh_mono N (Nat.zero_le (b - a))
  apply window_wcfg_of_profile hab.le hbn hρ hρ1 hη hρmesh hs hv
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mesh_pos _ _) hmesh1
      (neg_nonpos.mpr hε)) hpointA hlineA hcfg hp (x₀ := x₀) (hx₀ := hx₀)
  exact fun k hak hkb => hchord.population_power_bound hN hp hcfg.1 hab hbn hak hkb

/-- All corner subsets have the B prefix property on the same controlled
chord, including binary levels beyond the endpoint of the original window. -/
theorem wY_binary_prefixes_of_chord_controlled {N n R a b : ℕ} (hN : 0 < N)
    (hab : a < b) (hbn : b ≤ n) {P : Finset Plane} (hne : P.Nonempty)
    (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    {ε ψ : ℝ} (hε : 0 ≤ ε)
    (hchord : ChordControlled (gridLogProfile N P) ε a b)
    (hv : 0 ≤ chordSlope (gridLogProfile N P) a b)
    (hbudget : (wmesh N a b) ^ (-ε) * ((2 : ℝ) ^ N) ^
      chordSlope (gridLogProfile N P) a b ≤ (wmesh N a b) ^ (-ψ))
    {x₀ : Plane} (hx₀ : x₀ ∈ P) (Q : Finset Plane) (hQ : Q ⊆ wY N a b P x₀) :
    BinaryPrefixes (wmesh N a b) ψ (chordSlope (gridLogProfile N P) a b) Q := by
  apply wY_binary_prefixes N a b hN hab.le P hx₀
    (fun j hj => regAt_of_exact_profile hp (hj.trans hbn))
    (wmesh_pos _ _ _) hv hbudget (Q := Q) (hQ := hQ)
  intro k hk
  have hbound := hchord.occupied_power_bound hN hne hab
    (Nat.le_add_right a k) (by omega : a + k ≤ b)
  have hscale : wmesh N a b ≤ mesh N (b - a) := by
    dsimp [wmesh]
    linarith [mesh_pos N (b - a)]
  have hcost := Real.rpow_le_rpow_of_nonpos (wmesh_pos N a b) hscale
    (neg_nonpos.mpr hε)
  rw [Nat.add_sub_cancel_left] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (by positivity)) (Nat.cast_nonneg _))

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
