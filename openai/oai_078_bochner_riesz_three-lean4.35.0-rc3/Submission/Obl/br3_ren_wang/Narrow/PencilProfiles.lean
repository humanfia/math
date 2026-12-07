-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/PencilProfiles.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PencilProfiles.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.FiniteWindowFamily
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness

/-!
The ordinary-window APIs consume the actual original pencil profile
at one chosen source point. The profile-to-count conversion keeps its
occupied root count and exactly the allowed original power loss.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- Exact original regularity makes the whole occupied pencil profile
independent of the chosen original source point. -/
theorem Source.pencil_prefix_card_eq {ρ η s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Source ρ η s d N n P m T) {k : ℕ} (hk : k ≤ n)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    ((T x).image (blockGrid N k)).card = ((T y).image (blockGrid N k)).card :=
  Submission.Obl.br3_rw_sharp_joint_reverse_pruning.fibre_image_card_eq h.cfg.2.2.2.2.1
    (fun z hz => (h.cfg.2.2.2.2.2 z hz).1) (h.pencil_regular k hk) hx hy

/-- The required original-prefix certificate is precisely a lower
bound for the root-adjusted logarithmic profile. -/
theorem prefix_certificate_iff_log_profile {N : ℕ} (hN : 0 < N)
    {ρ η σ : ℝ} (hρ : 0 < ρ) (L : Finset Plane) (hL : L.Nonempty) (j : ℕ) :
    (((L.image (blockGrid N 0)).card : ℝ) ≤
      ρ ^ (-η) * (mesh N j) ^ σ * (L.image (blockGrid N j)).card) ↔
    σ * (j : ℝ) ≤ gridLogProfile N L j - gridLogProfile N L 0 +
      η * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hF (k : ℕ) : (0 : ℝ) < (L.image (blockGrid N k)).card :=
    Nat.cast_pos.mpr (hL.image _).card_pos
  have hpos : 0 < ρ ^ (-η) * (mesh N j) ^ σ * (L.image (blockGrid N j)).card := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hρ _)
      (Real.rpow_pos_of_pos (mesh_pos N j) _)) (hF j)
  have hpρ := Real.rpow_pos_of_pos hρ (-η)
  have hpm := Real.rpow_pos_of_pos (mesh_pos N j) σ
  rw [← Real.log_le_log_iff (hF 0) hpos]
  rw [Real.log_mul (mul_pos hpρ hpm).ne' (hF j).ne',
    Real.log_mul hpρ.ne' hpm.ne', Real.log_rpow hρ,
    Real.log_rpow (mesh_pos N j), log_mesh]
  unfold gridLogProfile
  rw [← sub_div, ← add_div, le_div_iff₀ hA]
  rw [one_div, Real.log_inv]
  constructor <;> intro h <;> nlinarith only [h]

/-- A lower pencil profile at one original point certifies the full
original pencils at every source point, with the same input allowance. -/
theorem Source.prefix_certificate_of_log_profile {ρ η s d σ : ℝ} {N n b : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Source ρ η s d N n P m T) (hN : 0 < N) (hρ : 0 < ρ)
    (hb : b ≤ n) {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (hlower : ∀ j ≤ b, σ * (j : ℝ) ≤
      gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 +
        η * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2)) :
    ∀ x ∈ P, ∀ j ≤ b,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card := by
  have hL : (T x₀).Nonempty := card_pos.mp (by
    rw [(h.cfg.2.2.2.2.2 x₀ hx₀).1]
    exact h.cfg.2.2.2.2.1)
  intro x hx j hj
  rw [h.pencil_prefix_card_eq (Nat.zero_le n) hx hx₀,
    h.pencil_prefix_card_eq (hj.trans hb) hx hx₀]
  exact (prefix_certificate_iff_log_profile hN hρ (T x₀) hL j).mpr (hlower j hj)

/-- The uniform ordinary-window information is available from the two
actual numerical profiles. The pencil profile is observed at one
original source point, not on a selected row or a chart proxy. -/
theorem Source.window_information_of_profiles
    {σ v r ℓ ε η D ρ s d : ℝ} {N n a b : ℕ}
    (hw : WindowInformationAt σ v r ℓ ε η N D)
    (hN : 0 < N) (hρ : 0 < ρ) (hρD : ρ < D) (hρ1 : ρ < 1)
    (hab : a ≤ b) (hb : b ≤ n) (hscale : mesh N n ≤ ρ / 4)
    (hρmesh : ρ ≤ mesh N b) (hwindow : wmesh N a b ≤ ρ ^ ℓ)
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsrc : Source ρ η s d N n P m T)
    (hpoint : ∀ j : ℕ, a ≤ j → j ≤ b →
      v * ((j : ℝ) - a) ≤ gridLogProfile N P j - gridLogProfile N P a)
    {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (hpencil : ∀ j ≤ b - a, σ * (j : ℝ) ≤
      gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 +
        η * Real.log (1 / ρ) / ((N : ℝ) * Real.log 2))
    [Nonempty (IΩ P T)] :
    (r - ε) * Real.log (1 / wmesh N a b) - 1 ≤
      Submission.Lib.BR3PacketFinite.Information.information (incLaw P T m)
        (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  apply hw ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T hs hs1
    hsrc hpoint
  exact hsrc.prefix_certificate_of_log_profile hN hρ (by omega) hx₀ hpencil

end Submission.Obl.br3_ren_wang.Narrow
