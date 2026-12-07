import Mathlib
import ChallengeDeps

/-! A common scaled bump localizes vanishing first jets with a Lipschitz cost
that tends to zero. This estimate applies separately to all incident faces. -/

open Set Function Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__straightenTriangulatedVertexStars

private noncomputable def unitBump : ContDiffBump (0 : R3) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- The same bump is used on every face. -/
noncomputable def scaledBump (c : R3) (r : ℝ) (x : R3) : ℝ :=
  unitBump (r⁻¹ • (x - c))

theorem scaledBump_contDiff (c : R3) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledBump c r) :=
  unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

theorem scaledBump_zero {c x : R3} {r : ℝ} (hr : 0 < r) (hx : r ≤ dist x c) :
    scaledBump c r x = 0 := by
  apply unitBump.zero_of_le_dist
  change 1 ≤ dist (r⁻¹ • (x-c)) 0
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul,
    le_div_iff₀ hr,one_mul]
  simpa [dist_eq_norm] using hx

theorem scaledBump_one {c x : R3} {r : ℝ} (hr : 0 < r) (hx : dist x c ≤ r/2) :
    scaledBump c r x = 1 := by
  apply unitBump.one_of_mem_closedBall
  change ‖r⁻¹ • (x-c) - 0‖ ≤ 1/2
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul,
    div_le_iff₀ hr]
  rw [dist_eq_norm] at hx
  linarith

/-- If u vanishes at c and has Lipschitz constant η on the bump's support
ball, the localized function is globally Lipschitz with constant (1+L)η,
where L is the Lipschitz constant of the unit bump. -/
private theorem lipschitz_scaledBump_smul (c : R3) {r : ℝ} (hr : 0 < r)
    (u : R3 → R3) (uc : u c = 0) {L η : ℝ≥0} (hL : LipschitzWith L unitBump)
    (hu : LipschitzOnWith η u (closedBall c r)) :
    LipschitzWith ((1+L)*η) (fun x => scaledBump c r x • u x) := by
  let b := scaledBump c r
  let B := closedBall c r
  have db (x y : R3) : ‖b x - b y‖ ≤ (L/r) * dist x y := by
    calc
      _ ≤ L * dist (r⁻¹ • (x-c)) (r⁻¹ • (y-c)) := hL.dist_le_mul _ _
      _ = _ := by
        rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), dist_eq_norm]
        ring
  have small (y) (hy : y ∈ B) : ‖u y‖ ≤ η*r := by
    have h := hu.dist_le_mul y hy c (mem_closedBall_self hr.le)
    rw [uc, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy η.coe_nonneg)
  have bound (x y : R3) (hy : y ∈ B) :
      ‖b x • u x - b y • u y‖ ≤ (((1+L)*η : ℝ≥0) : ℝ) * dist x y := by
    have h1 : ‖b x • (u x-u y)‖ ≤ η * dist x y := by
      by_cases hx : x ∈ B
      · rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ b x from unitBump.nonneg)]
        calc
          _ ≤ 1 * ‖u x - u y‖ := mul_le_mul_of_nonneg_right unitBump.le_one (norm_nonneg _)
          _ ≤ _ := by simpa only [one_mul, ← dist_eq_norm] using hu.dist_le_mul x hx y hy
      · rw [show b x = 0 from scaledBump_zero hr (le_of_lt (lt_of_not_ge hx)),zero_smul,norm_zero]
        positivity
    have h2 : ‖(b x - b y) • u y‖ ≤ (L : ℝ) * η * dist x y := by
      rw [norm_smul]
      calc
        _ ≤ ((L:ℝ)/r * dist x y) * ((η:ℝ)*r) :=
          mul_le_mul (db x y) (small _ hy) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    have eq : b x • u x - b y • u y = b x • (u x-u y) + (b x-b y) • u y := by
      rw [smul_sub, sub_smul]
      abel
    rw [eq]
    push_cast
    exact (norm_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hy : y ∈ B
  · exact bound _ _ hy
  by_cases hx : x ∈ B
  · rw [dist_comm x y, dist_comm (scaledBump c r x • u x)]
    exact bound _ _ hx
  · rw [scaledBump_zero hr (le_of_lt (lt_of_not_ge hx)),scaledBump_zero hr (le_of_lt (lt_of_not_ge hy))]
    simpa only [zero_smul, dist_self] using
      (mul_nonneg ((1+L)*η).coe_nonneg (dist_nonneg : 0 ≤ dist x y))

/-- A function with vanishing first jet can be localized with arbitrarily
small global Lipschitz constant. No smoothness is required away from c. -/
theorem eventually_lipschitz_cutoff {u : R3 → R3} {c : R3} (uc : u c = 0)
    (du : HasStrictFDerivAt u (0 : R3 →L[ℝ] R3) c) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, LipschitzWith ε (fun x => scaledBump c r x • u x) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport unitBump.hasCompactSupport
    (unitBump.contDiff : ContDiff ℝ 1 _) one_ne_zero
  let η := ε / (1+L)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A,hA,hLip⟩ := du.exists_lipschitzOnWith_of_nnNorm_lt η (by simpa using hη)
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp hA
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hrd
  have h := lipschitz_scaledBump_smul c hr u uc hL
    (hLip.mono ((closedBall_subset_closedBall (le_of_lt hrd)).trans sub))
  rwa [show (1+L)*η = ε by dsimp [η]; field_simp] at h

end Submission.Obl.Piccirillo__straightenTriangulatedVertexStars
