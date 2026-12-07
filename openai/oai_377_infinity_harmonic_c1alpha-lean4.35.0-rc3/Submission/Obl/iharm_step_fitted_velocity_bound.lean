import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_step_fitted_velocity_bound.FrameSpatial
import Submission.Obl.iharm_step_fitted_velocity_bound.Support
import Submission.Obl.iharm_step_fitted_velocity_bound.Geometry
import Submission.Obl.iharm_fitted_envelope_covariance.Growth
set_option linter.unusedVariables false

open Submission.Obl.iharm_step_fitted_velocity_bound

/-!
# `Submission.iharm_step_fitted_velocity_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_step_fitted_velocity_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_step_fitted_velocity_bound/`
belong to this obligation.
-/

theorem Submission.iharm_step_fitted_velocity_bound : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 κ G : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (v W : E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ u : E × ℝ → ℝ, A u ↔ Continuous u ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = u z → ((∀ᶠ w in nhds z, u w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ u w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |u (x + h, t + ℓ) - u (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (0 < G) → (∀ u : E × ℝ → ℝ, A u → (u (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |u (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |u (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (A v) → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) → (ContinuousOn W {z : E × ℝ | 0 < z.2}) → (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) → ∃ Cq : ℝ, ∀ (x₀ : E) (r : ℝ) (p : E) (a : ℝ), (0 < r) → (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x₀ + h, r + ℓ) - v (x₀, r) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r) → ∀ K : ℝ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ (z : E × ℝ) (q : E), ε < z.2 → z.2 ≤ K * r → ‖z.1 - x₀ - (z.2 - r) • p‖ ≤ K * r → (P ε W z = W (z.1 + ε • q, z.2 + ε) - ε * ‖q‖ ^ 2 / 2) → ‖q - p‖ ≤ Cq * ((1 + Real.log K) ^ 2 + |Real.log (z.2 / r)|) := by
  intro E _ _ _ C0 κ G A d P C v W hd hA hP hC hG hg hv hvcenter hW hWcont hsand
  have hv' := (hA v).1 hv
  have hC0 : 0 ≤ C0 := by
    have hh := hvcenter.2 0 0 (by norm_num) (by simp)
    exact (abs_nonneg _).trans hh
  have hvgrowth := hg v hv hvcenter
  obtain ⟨D, hD, hinc⟩ := spatial_increment_bound (E := E) C0 G hC0 hG.le
  let D' : ℝ := D * (1 + Real.log 2)
  refine ⟨4 * (D' + κ ^ 2 / 2 + 1 / 2), ?_⟩
  intro x₀ r p a hr hfit K hK ε hε hεr z q hεt htK hx hopt
  have hframe := Submission.Obl.iharm_final_fitted_limit.frame_mem C0 A d hd hA
    hv hr x₀ p a hfit
  have hfits : Submission.Obl.iharm_fit_compactness.Fits C0
      (Submission.Obl.iharm_final_fitted_limit.fittedFrame v r x₀ p a) :=
    ((hA _).1 hframe.1).2.2
  have hfgrowth := hg _ hframe.1 hframe.2
  have hrelative := fitted_spatial_increment hr hD.le x₀ p a
    (hinc _ hfits hfgrowth) hK hε hεr hεt htK hx
  let T : ℝ := z.2 + ε
  let X : E := z.1 + ε • p
  let F : ℝ := (1 + Real.log K) ^ 2 + |Real.log (z.2 / r)|
  have hT : 0 < T := by dsimp [T]; linarith only [hε, hεt]
  obtain ⟨b, hb⟩ := barycentric_support hG.le hv'.1 hvgrowth hT X
  have hWC (y : E) : W (y, T) =
      Submission.Obl.iharm_barycentric_regular.barycentricEnvelope T
        (fun w => v (w, T)) y - κ ^ 2 * T / 2 := by
    rw [hW (y, T) hT, hC]
    rfl
  have hsupport (h : E) : W (X + h, T) - W (X, T) ≤
      inner ℝ b h + ‖h‖ ^ 2 / (2 * T) := by
    rw [hWC (X + h), hWC X]
    linarith only [hb h]
  have hslope : ‖b - p‖ ≤ D' * F + κ ^ 2 / 2 + 1 / 2 := by
    apply support_slope_bound (v := fun y => v (y, T)) (W := fun y => W (y, T))
      (x := X) hT (fun y => hsand (y, T) hT) ?_ hsupport
    intro h hh
    simpa only [D', F, X, T, mul_assoc, mul_left_comm, mul_comm] using hrelative h hh
  have hvbd := Submission.Obl.iharm_fitted_envelope_covariance.bddAbove_P_obj
    v G hvgrowth T z.1 ε hε
  have hWbd : BddAbove (Set.range fun y : E =>
      W (y, T) - ‖y - z.1‖ ^ 2 / (2 * ε)) := by
    obtain ⟨B, hB⟩ := hvbd
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (sub_le_sub_right (hsand (y, T) hT).2 _).trans (hB (Set.mem_range_self y))
  have hcompare : W (z.1 + ε • p, T) - ε * ‖p‖ ^ 2 / 2 ≤
      W (z.1 + ε • q, T) - ε * ‖q‖ ^ 2 / 2 := by
    have hh := le_csSup hWbd (Set.mem_range_self X)
    have he := hopt
    rw [hP] at he
    change sSup (Set.range fun y : E => W (y, T) - ‖y - z.1‖ ^ 2 / (2 * ε)) =
      W (z.1 + ε • q, T) - ε * ‖q‖ ^ 2 / 2 at he
    have hpenalty : ‖X - z.1‖ ^ 2 / (2 * ε) = ε * ‖p‖ ^ 2 / 2 := by
      dsimp [X]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow]
      field_simp
    rw [he, hpenalty] at hh
    exact hh
  have hvel : ‖q - p‖ ≤ 4 * ‖b - p‖ :=
    optimizer_velocity_bound (W := fun y => W (y, T)) (x := z.1) hε
      (by change 2 * ε < z.2 + ε; linarith only [hεt]) hcompare hsupport
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hF : 1 ≤ F := by
    dsimp [F]
    nlinarith only [hlogK, sq_nonneg (Real.log K), abs_nonneg (Real.log (z.2 / r))]
  have hcF := mul_le_mul_of_nonneg_left hF
    (by positivity : 0 ≤ κ ^ 2 / 2 + (1 / 2 : ℝ))
  change ‖q - p‖ ≤ (4 * (D' + κ ^ 2 / 2 + 1 / 2)) * F
  calc
    ‖q - p‖ ≤ 4 * ‖b - p‖ := hvel
    _ ≤ 4 * (D' * F + κ ^ 2 / 2 + 1 / 2) :=
      mul_le_mul_of_nonneg_left hslope (by norm_num)
    _ ≤ (4 * (D' + κ ^ 2 / 2 + 1 / 2)) * F := by
      linarith only [hcF]
