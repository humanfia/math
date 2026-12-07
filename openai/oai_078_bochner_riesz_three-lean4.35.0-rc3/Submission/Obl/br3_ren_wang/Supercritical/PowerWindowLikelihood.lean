-- Adapted from this LOT tree, o209/x0826, commit 8b86d4df.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/PowerWindowLikelihood.lean.
-- Existing provenance retained. The source interface is weakened to uncapped RegularSource.
import Submission.Obl.br3_ren_wang.Supercritical.UniformPrefixWindows
import Submission.Obl.br3_ren_wang.Supercritical.Tolerances
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget

/-!
Original window likelihood tails decay by a positive power of the
ORIGINAL precision. Unlike an averaged information bound, this estimate
can be used after a rare restriction with a polynomial density increase.
The positive tail power and source tolerance precede the block length.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- A positive-power bound on the actual original conditional likelihood
bad set, uniformly over the original parent cells. -/
def WindowLikelihoodAt (σ v r ℓ ε η ξ : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
  ∀ n a b : ℕ, a ≤ b → b ≤ n → mesh N n ≤ ρ / 4 →
    ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
  ∀ (s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    0 ≤ s → s ≤ 1 → RegularSource ρ η s d N n P m T →
    (∀ k : ℕ, a ≤ k → k ≤ b →
      v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a) →
    (∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card) →
    ∀ x₀ ∈ P,
      ∑ y ∈ wY N a b P x₀,
        ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
          (wmesh N a b) ^ (r - ε) * wν N a b P T m x₀ y L <
            νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L),
          wν N a b P T m x₀ y L ≤ ρ ^ ξ * (wY N a b P x₀).card

/-- Any supplied rate gives a positive-power conditional likelihood tail.
Pencil dimensions are certified by the actual original prefixes. -/
theorem uniform_power_window_likelihood {σ v r ℓ ε : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hv : 0 ≤ v) (hv2 : v ≤ 2)
    (hr2 : r ≤ 2) (hR : RFrozen σ v r) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      WindowLikelihoodAt σ v r ℓ ε η ξ N D := by
  classical
  obtain ⟨ηR, DR, cR, hηR, hDR, hcR, hboundR⟩ := hR (ε / 4) (by positivity)
  let μ := min (ε / 8) (min (ηR / 8) (1 / 2))
  have hμ : 0 < μ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hμε : μ ≤ ε / 8 := min_le_left _ _
  have hμη : μ ≤ ηR / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ1 : μ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨η, hη, hgeo⟩ := exists_uniform_prefix_window_wcfg hℓ (show 0 < ηR / 8 by positivity)
  obtain ⟨H, hH, hHhalf, hbud⟩ :=
    Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget.scale_conditions
      hDR hcR hηR hμ hμ1 (show μ + ηR / 8 < ηR / 2 by linarith)
      hr2 (show 0 ≤ ε / 4 by positivity) (show ε / 4 + 2 * μ ≤ ε by linarith)
  refine ⟨η, ℓ * (μ / 2), hη, mul_pos hℓ (by positivity), ?_⟩
  intro N hN
  obtain ⟨Dg, hDg, hgeoN⟩ := hgeo N hN
  refine ⟨min Dg (H ^ (1 / ℓ)), lt_min hDg (Real.rpow_pos_of_pos hH _), ?_⟩
  intro ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T hs hs1 hsource
    hlower hprefix x₀ hx₀
  have hpow : ρ ^ ℓ < H := by
    have hh := Real.rpow_lt_rpow hρ.le (hρD.trans_le (min_le_right _ _)) hℓ
    have he : (1 / ℓ) * ℓ = (1 : ℝ) := by field_simp
    rw [← Real.rpow_mul hH.le, he, Real.rpow_one] at hh
    exact hh
  let w := wmesh N a b
  have hw : 0 < w := wmesh_pos N a b
  have hwH : w ≤ H := (hwindow.trans_lt hpow).le
  obtain ⟨hwD, hthin, hball, hgain, hbad⟩ := hbud w hw hwH
  have hX : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
      Adm w (ηR / 2) 8 σ v Q m' V → True →
        (cR * (8 * w) ^ (-r + ε / 4) / (17 : ℝ) ^ 2) * m' ≤ ((Q.biUnion V).card : ℝ) := by
    intro Q m' V hcfg _
    exact window_bound_of_RFrozen hboundR hcR.le hw hwD hthin
      (fun _ => True) (fun _ _ _ _ => trivial) Q m' V hcfg trivial
  have hW := hgeoN ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n a b hab hb
    hscale hρmesh hwindow s d v σ P m T hs hs1 hv hv2 hσ hσ1 hsource hlower hprefix
  have hball' : 4 / w ^ μ * w ^ (-(ηR / 8)) ≤ w ^ (-(ηR / 2)) := by
    apply le_trans _ hball
    exact mul_le_mul_of_nonneg_left (by nlinarith only [Real.rpow_nonneg hw.le (-(ηR / 8))])
      (by positivity)
  have hbnd := bad_mass_le hw (show w ≤ 1 by linarith only [hwH, hHhalf])
    (Real.rpow_pos_of_pos hw (r - ε)) (Real.rpow_pos_of_pos hw μ)
    (fun _ => True) (fun _ _ _ _ => trivial) hX (hW x₀ hx₀) trivial hball' hgain (levels w)
  have hbad' : (levels w : ℝ) * w ^ μ + 36 / w ^ 2 * (1 / 2 : ℝ) ^ levels w ≤ w ^ (μ / 2) :=
    le_trans (le_add_of_nonneg_right (Real.rpow_nonneg hw.le μ)) hbad
  have htail : w ^ (μ / 2) ≤ ρ ^ (ℓ * (μ / 2)) := by
    rw [Real.rpow_mul hρ.le]
    exact Real.rpow_le_rpow hw.le hwindow (by positivity)
  exact hbnd.trans (mul_le_mul_of_nonneg_right (hbad'.trans htail) (Nat.cast_nonneg _))

/-- Stronger source hypotheses and a smaller positive tail power keep
the actual likelihood estimate valid. -/
theorem WindowLikelihoodAt.mono {σ v r ℓ ε η ξ η' ξ' D D' : ℝ} {N : ℕ}
    (h : WindowLikelihoodAt σ v r ℓ ε η ξ N D)
    (hη : η' ≤ η) (hξ : ξ' ≤ ξ) (hD : D' ≤ D) :
    WindowLikelihoodAt σ v r ℓ ε η' ξ' N D' := by
  intro ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T hs hs1 hsrc
    hlower hprefix x hx
  have hprefix' : ∀ y ∈ P, ∀ j ≤ b - a,
      (((T y).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T y).image (blockGrid N j)).card := by
    intro y hy j hj
    exact (hprefix y hy j hj).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
          (Real.rpow_nonneg (Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos N j).le _))
        (Nat.cast_nonneg _))
  have hh := h ρ hρ (hρD.trans_le hD) hρ1 n a b hab hb hscale hρmesh hwindow s d P m T
    hs hs1 (hsrc.mono_eta hρ hρ1.le hη) hlower hprefix' x hx
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hξ) (Nat.cast_nonneg _))

/-- A finite family has a common positive tail power as well as one
source tolerance, both chosen before the block length. -/
theorem finite_common_window_likelihood (K : ℕ) (σ v r : ℕ → ℝ) (ℓ ε : ℝ)
    (havailable : ∀ i < K, ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ WindowLikelihoodAt (σ i) (v i) (r i) ℓ ε η ξ N D) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, WindowLikelihoodAt (σ i) (v i) (r i) ℓ ε η ξ N D := by
  induction K with
  | zero =>
    exact ⟨1, 1, zero_lt_one, zero_lt_one,
      fun _ _ => ⟨1, zero_lt_one, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩
  | succ K ih =>
    obtain ⟨η₀, ξ₀, hη₀, hξ₀, h₀⟩ := ih (fun i hi => havailable i (by omega))
    obtain ⟨η₁, ξ₁, hη₁, hξ₁, h₁⟩ := havailable K (Nat.lt_succ_self K)
    refine ⟨min η₀ η₁, min ξ₀ ξ₁, lt_min hη₀ hη₁, lt_min hξ₀ hξ₁, ?_⟩
    intro N hN
    obtain ⟨D₀, hD₀, hw₀⟩ := h₀ N hN
    obtain ⟨D₁, hD₁, hw₁⟩ := h₁ N hN
    refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (hw₀ i hi).mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
    · exact hw₁.mono (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)

/-- Actual power likelihood tails over any finite grid of BOTH point
and pencil dimensions supplied by incidence estimates. -/
theorem uniform_finite_power_window_likelihood (K : ℕ) (σ v r : ℕ → ℝ)
    (hσ : ∀ i < K, 0 ≤ σ i) (hσ1 : ∀ i < K, σ i ≤ 1)
    (hv : ∀ i < K, 0 ≤ v i) (hv2 : ∀ i < K, v i ≤ 2)
    (hr2 : ∀ i < K, r i ≤ 2) (hR : ∀ i < K, RFrozen (σ i) (v i) (r i))
    {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, WindowLikelihoodAt (σ i) (v i) (r i) ℓ ε η ξ N D := by
  apply finite_common_window_likelihood
  intro i hi
  exact uniform_power_window_likelihood (hσ i hi) (hσ1 i hi) (hv i hi) (hv2 i hi)
    (hr2 i hi) (hR i hi) hℓ hε

end Submission.Obl.br3_ren_wang.Supercritical
