import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__interiorSpinorGradients.Scale
import Submission.Obl.Weinstein__interiorSpinorGradients.Square
import Submission.Obl.Weinstein__interiorSpinorGradients.Absorb

/-! # Interior covariant gradient estimates for the contact monopole spinors -/

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Metric
open scoped ContDiff

private lemma cdMap_scale (A : Potential) (f : BoxSpace → ℂ) (x : BoxSpace) (s : ℝ) :
    cdMap A (s • f) x = s • cdMap A f x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [cdMap_apply, smul_apply, cov, fderiv_const_smul_field, Pi.smul_apply, smul_add]
  simp [Complex.real_smul]; ring

private lemma cd_scale (A : Potential) (f : BoxSpace → ℂ) (V : BoxSpace → BoxSpace) (s : ℝ) :
    cd A (s • f) V = s • cd A f V := by
  funext x
  change cov A (s • f) x (V x) = s • cov A f x (V x)
  rw [← cdMap_apply, cdMap_scale, smul_apply, cdMap_apply]

private lemma lap_scale (A : Potential) (f : BoxSpace → ℂ) (V : Fin 3 → BoxSpace → BoxSpace)
    (x : BoxSpace) (s : ℝ) : covLap V A (s • f) x = s • covLap V A f x := by
  simp [covLap, cd_scale, Finset.smul_sum]

theorem gradient_bounds (τ : ℝ) (q : BoxFrame) (K : ℝ) (ht : 0 < τ) (hk : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ) (u : Field), 1 ≤ s → FieldEquations τ q K (s^2) u →
      ∀ p ∈ box, max ‖cdMap u.A u.α p‖ (s*‖cdMap u.A u.β p‖) ≤ C*s := by
  obtain ⟨N,b⟩ := frame_bounds ht q
  obtain ⟨C,hC,pe⟩ := square_estimates b ht hk
  obtain ⟨D,hD,scalar⟩ := scaled_scalar_estimate b ht hC
  obtain ⟨B,hB,absorb⟩ := weighted_interior_bound b.one hD
  refine ⟨B,hB,?_⟩
  intro s u hs hu
  let G := fun x ↦ max ‖cdMap u.A u.α x‖ (s*‖cdMap u.A u.β x‖)
  have gs : ContinuousOn G wideBox := ((cdMap_smooth hu.2.2.1 hu.1).continuousOn.norm).sup
    ((continuousOn_const (c := s)).mul (cdMap_smooth hu.2.2.1 hu.2.1).continuousOn.norm)
  have g₀ x : 0 ≤ G x := (norm_nonneg _).trans (le_max_left ..)
  have sr : ball (0 : BoxSpace) (3/2 : ℝ) ⊆ region := ball_subset_ball (by norm_num)
  have ss : closedBall (0 : BoxSpace) (3/2 : ℝ) ⊆ wideBox := closedBall_subset_ball (by norm_num)
  apply absorb s G hs (gs.mono ss) g₀
  intro p hp h hh hhs _ inside near
  let P := place p h (frameMap τ q p)
  have N₀ : 0 ≤ N := by linarith [b.one]
  have s₀ : 0 ≤ s := by linarith
  have reach {z : Coords} (hz : ‖z‖ ≤ 2) : P z ∈ closedBall p (2*h*N) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (place_sub_le (b.direct p (sr hp)) hh.le z).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg hh.le N₀)])
  have im : MapsTo P (ball 0 2) region := fun z hz ↦ sr (inside (reach (mem_ball_zero_iff.mp hz).le))
  have pos : 0 ≤ 2*G p := by linarith [g₀ p]
  have est := scalar p s h (2*G p) u.A
  have H := pe s u hs hu
  have cur := fun x hx ↦ (H x hx).curvature
  have point {z : Coords} (hz : ‖z‖ ≤ 1) :
      PointEstimates (vec τ q) u s C (P z) ∧
      ‖cdMap u.A u.α (P z)‖ ≤ 2*G p ∧ ‖cdMap u.A u.β (P z)‖ ≤ 2*G p ∧
      s*‖cdMap u.A u.β (P z)‖ ≤ 2*G p := by
    have mem := reach (z := z) (by linarith)
    have close := near _ mem
    have αb := (le_max_left ..).trans close
    have βb := (le_max_right ..).trans close
    refine ⟨H _ (sr (inside mem)), αb, ?_, βb⟩
    calc
      _ ≤ s*‖cdMap u.A u.β (P z)‖ := by simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ _ := βb
  have a := est u.α (sr hp) hs hh hhs pos im hu.2.2.1 hu.1 cur (by
    intro z hz
    obtain ⟨e,a,b,_⟩ := point hz
    refine ⟨e.alpha, a, ((e.lap _ pos a b).1).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hs pos])
  have sb := est (s • u.β) (sr hp) hs hh hhs pos im hu.2.2.1 (contDiffOn_const.smul hu.2.1) cur (by
    intro z hz
    obtain ⟨e,a,b,b'⟩ := point hz
    simp only [Pi.smul_apply, cdMap_scale, lap_scale, norm_smul, Real.norm_of_nonneg s₀]
    refine ⟨e.beta, b', (mul_le_mul_of_nonneg_left ((e.lap _ pos a b).2) s₀).trans_eq ?_⟩
    ring)
  rw [cdMap_scale, norm_smul, Real.norm_of_nonneg s₀] at sb
  change h * max _ _ ≤ _
  rw [mul_max_of_nonneg _ _ hh.le]
  exact max_le a sb

end Submission.Obl.Weinstein__interiorSpinorGradients

open Submission.Obl.Weinstein__interiorSpinorGradients in

theorem Submission.Weinstein.interiorSpinorGradients : ∀ (τ : ℝ) (q : Submission.Lib.ContactMonopole.BoxFrame) (K : ℝ), 0 < τ → 0 < K → ∃ D : ℝ, 0 < D ∧ ∀ (r : ℝ) (u : Submission.Lib.ContactMonopole.Field), 1 ≤ r → Submission.Lib.ContactMonopole.FieldEquations τ q K r u → ∀ p ∈ Submission.Lib.MonopoleVortices.box, ∀ v : Submission.Lib.MonopoleVortices.BoxSpace, ‖Submission.Lib.MonopoleVortices.cov u.A u.α p v‖ ≤ D * Real.sqrt r * ‖v‖ ∧ ‖Submission.Lib.MonopoleVortices.cov u.A u.β p v‖ ≤ D * ‖v‖ := by
  intro τ q K ht hk
  obtain ⟨C,hC,bound⟩ := gradient_bounds τ q K ht hk
  refine ⟨C, by linarith, ?_⟩
  intro r u hr hu p hp v
  have hs : 1 ≤ Real.sqrt r := (Real.one_le_sqrt).mpr hr
  have h := bound (Real.sqrt r) u hs (by simpa [Real.sq_sqrt (by linarith : 0 ≤ r)] using hu) p hp
  rw [max_le_iff] at h
  have hb : ‖cdMap u.A u.β p‖ ≤ C := by
    apply le_of_mul_le_mul_left (a := Real.sqrt r) _ (by linarith)
    simpa [mul_comm C] using h.2
  constructor
  · rw [← cdMap_apply]
    exact ((cdMap u.A u.α p).le_opNorm v).trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _))
  · rw [← cdMap_apply]
    exact ((cdMap u.A u.β p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
