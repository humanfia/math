import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_sheared_fit_transfer.Geometry
set_option linter.unusedVariables false

/-!
# `Submission.iharm_sheared_fit_transfer`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_sheared_fit_transfer`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_sheared_fit_transfer/`
belong to this obligation.
-/

theorem Submission.iharm_sheared_fit_transfer : ∀ (m : ℕ), ∀ (U : ℕ → (EuclideanSpace ℝ (Fin (m + 1))) → ℝ) (z : ℕ → (EuclideanSpace ℝ (Fin (m + 1)))) (r l c : ℕ → ℝ) (Q : (ℕ → ((EuclideanSpace ℝ (Fin m)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))))) (v : ℕ → (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), (∀ i : ℕ, 0 < r i) → (∀ i : ℕ, 0 < l i) → Filter.Tendsto l Filter.atTop (nhds 0) → (∀ᶠ i in Filter.atTop, 1 / 2 ≤ c i) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖Q i (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) = U i (z i) + r i * c i * (t + l i * v i (x, t))) → (∀ (K S : ℝ), 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in Filter.atTop, ∀ (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → ∃ (N : (EuclideanSpace ℝ (Fin (m + 1)))) (d : ℝ) (p : (EuclideanSpace ℝ (Fin m))) (q : ℝ), ‖N‖ = 1 ∧ 0 < d ∧ d • N = c i • Q i (Real.sqrt (l i) • p, 1 + l i * q) ∧ ‖p‖ + |q| ≤ B ∧ ∀ Z : (EuclideanSpace ℝ (Fin (m + 1))), |inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)))| ≤ S * r i → ‖Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)) - inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t))) • N‖ ≤ Real.sqrt (32 * l i) * (S * r i) → |U i Z - U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) - d * inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)))| ≤ (32 * l i) * (S * r i)) → (∀ (K S : ℝ), 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in Filter.atTop, ∀ (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → ∃ (p : (EuclideanSpace ℝ (Fin m))) (q : ℝ), ‖p‖ + |q| ≤ B ∧ ∀ (h : (EuclideanSpace ℝ (Fin m))) (ℓ : ℝ), |ℓ| ≤ S → ‖h - ℓ • p‖ ≤ S → |v i (x + h, t + ℓ) - v i (x, t) - inner ℝ p h - q * ℓ| ≤ 128 * S) := by
  intro m U z r l c Q v hr hl hlim hc hQ hv hfits K S hK hS
  obtain ⟨B, hB, hfits⟩ := hfits K (2 * S) hK (by positivity)
  refine ⟨B, hB, ?_⟩
  have hsmalllim : Filter.Tendsto (fun i => Real.sqrt (l i) * (B + 1))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hlim).mul_const (B + 1)
  have hsmall : ∀ᶠ i in Filter.atTop, Real.sqrt (l i) * (B + 1) ≤ 1 :=
    (hsmalllim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      (fun i hi => hi.le)
  filter_upwards [hfits, hc, hsmall] with i hfit hci hsmalli
  have hci_pos : 0 < c i := by linarith
  intro x t hx ht
  obtain ⟨N, d, p, q, hN, hd, hslope, hpq, hfit⟩ := hfit x t hx ht
  refine ⟨p, q, hpq, ?_⟩
  intro h ell hell hh
  let H := Q i (Real.sqrt (l i) • h, ell)
  let Z := z i + r i • Q i (Real.sqrt (l i) • (x + h), t + ell)
  have hgeom := Submission.Obl.iharm_sheared_fit_transfer.sheared_increment_in_cylinder
    (Q i) (hQ i) (le_of_lt (hl i)) hB.le hS.le (by linarith : c i ≠ 0)
    hsmalli hN hslope hpq hell hh
  have hadd : Q i (Real.sqrt (l i) • (x + h), t + ell) =
      Q i (Real.sqrt (l i) • x, t) + H := by
    dsimp only [H]
    rw [← map_add]
    congr 1
    ext <;> simp [smul_add]
  have hdiff : Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)) = r i • H := by
    dsimp only [Z]
    rw [hadd, smul_add]
    abel
  have hax : |inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)))| ≤
      (2 * S) * r i := by
    rw [hdiff, real_inner_smul_right, abs_mul, abs_of_pos (hr i)]
    calc
      r i * |inner ℝ N H| ≤ r i * (2 * S) :=
        mul_le_mul_of_nonneg_left hgeom.1 (hr i).le
      _ = (2 * S) * r i := mul_comm _ _
  have hperp_id : r i • H - inner ℝ N (r i • H) • N =
      r i • (H - inner ℝ N H • N) := by
    rw [real_inner_smul_right, smul_sub, smul_smul]
  have hperp : ‖Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)) -
      inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t))) • N‖ ≤
      Real.sqrt (32 * l i) * ((2 * S) * r i) := by
    rw [hdiff, hperp_id, norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
    calc
      r i * ‖H - inner ℝ N H • N‖ ≤ r i * (Real.sqrt (32 * l i) * (2 * S)) :=
        mul_le_mul_of_nonneg_left hgeom.2 (hr i).le
      _ = Real.sqrt (32 * l i) * ((2 * S) * r i) := by ring
  have herr := hfit Z hax hperp
  have hlinear : d * inner ℝ N H =
      c i * (l i * inner ℝ p h + (1 + l i * q) * ell) := by
    calc
      d * inner ℝ N H = inner ℝ (d • N) H := (real_inner_smul_left _ _ _).symm
      _ = c i * (l i * inner ℝ p h + (1 + l i * q) * ell) := by
        rw [hslope, real_inner_smul_left]
        dsimp only [H]
        rw [Submission.Obl.iharm_sheared_fit_transfer.coordinate_inner (Q i) (hQ i)]
        simp only [real_inner_smul_left, real_inner_smul_right]
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hl i).le]
  have hres : U i Z - U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) -
      d * inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t))) =
      (r i * c i * l i) *
        (v i (x + h, t + ell) - v i (x, t) - inner ℝ p h - q * ell) := by
    rw [hdiff, real_inner_smul_right, mul_left_comm d (r i), hlinear]
    dsimp only [Z]
    rw [hv, hv]
    ring
  rw [hres, abs_mul, abs_of_pos (mul_pos (mul_pos (hr i) hci_pos) (hl i))] at herr
  have herr' : (r i * l i) * (c i *
      |v i (x + h, t + ell) - v i (x, t) - inner ℝ p h - q * ell|) ≤
      (r i * l i) * (64 * S) := by
    nlinarith only [herr]
  have herr'' := (mul_le_mul_iff_right₀ (mul_pos (hr i) (hl i))).mp herr'
  nlinarith [mul_le_mul_of_nonneg_right hci
    (abs_nonneg (v i (x + h, t + ell) - v i (x, t) - inner ℝ p h - q * ell))]
