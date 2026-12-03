import Mathlib
import Submission.Seed.IHarm.Vocabulary

noncomputable section

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_sum_rule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A quadratic test polynomial in an arbitrary real normed space. -/
def bilinearTest (a : ℝ) (p : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (x y : V) : ℝ := a + p (y - x) + A (y - x) (y - x) / 2

lemma bilinearTest_contDiff (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : ContDiff ℝ 2 (bilinearTest a p A x) := by
  unfold bilinearTest
  fun_prop

lemma bilinearTest_apply_center (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : bilinearTest a p A x x = a := by
  simp [bilinearTest]

lemma bilinearTest_hasFDerivAt (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) :
    HasFDerivAt (bilinearTest a p A x)
      (p + (2 : ℝ)⁻¹ • (A (y - x) + A.flip (y - x))) y := by
  have hid := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hp := (p.hasFDerivAt.comp y hid).const_add a
  have hA := (A.hasFDerivAt_of_bilinear hid hid).mul_const (2 : ℝ)⁻¹
  unfold bilinearTest
  simp only [div_eq_mul_inv]
  apply (hp.add hA).congr_fderiv
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, id_eq, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.flip_apply]

lemma bilinearTest_fderiv (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) :
    fderiv ℝ (bilinearTest a p A x) y =
      p + (2 : ℝ)⁻¹ • (A (y - x) + A.flip (y - x)) :=
  (bilinearTest_hasFDerivAt a p A x y).fderiv

lemma bilinearTest_fderiv_center (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    fderiv ℝ (bilinearTest a p A x) x = p := by
  simp [bilinearTest_fderiv]

lemma bilinearTest_hessian (a : ℝ) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x y v : V) :
    fderiv ℝ (fderiv ℝ (bilinearTest a p A x)) y v v = A v v := by
  have hid := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hd := (((A.hasFDerivAt.comp y hid).add (A.flip.hasFDerivAt.comp y hid)).const_smul
      ((2 : ℝ)⁻¹)).const_add p
  have hd' : HasFDerivAt (fun y => p + (2 : ℝ)⁻¹ • (A (y - x) + A.flip (y - x)))
      ((2 : ℝ)⁻¹ • (A + A.flip)) y := by
    simpa only [Pi.add_apply, Pi.smul_apply, Function.comp_def, id_eq,
      ContinuousLinearMap.comp_id, zero_add] using hd
  rw [show fderiv ℝ (bilinearTest a p A x) =
      (fun y => p + (2 : ℝ)⁻¹ • (A (y - x) + A.flip (y - x))) from
      funext (bilinearTest_fderiv a p A x), hd'.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

/-- A smooth quadratic form dominating the square of any finite-dimensional norm. -/
lemma exists_bilinear_norm_sq_le [FiniteDimensional ℝ V] :
    ∃ Q : V →L[ℝ] V →L[ℝ] ℝ, ∀ h : V, ‖h‖ ^ 2 ≤ Q h h := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let M : ℝ := ‖e.symm.toContinuousLinearMap‖
  let Q : V →L[ℝ] V →L[ℝ] ℝ :=
    (M ^ 2 + 1) • (innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  refine ⟨Q, ?_⟩
  intro h
  have hb : ‖h‖ ≤ M * ‖e h‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using e.symm.toContinuousLinearMap.le_opNorm (e h)
  have hM : 0 ≤ M := norm_nonneg _
  have hsq : ‖h‖ ^ 2 ≤ M ^ 2 * ‖e h‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg h) (mul_nonneg hM (norm_nonneg (e h)))).2 hb
  change ‖h‖ ^ 2 ≤ (M ^ 2 + 1) * inner ℝ (e h) (e h)
  rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖e h‖]

/-- An upper quadratic expansion satisfies the directional viscosity inequality.
The construction uses a smooth quadratic form dominating the given norm. -/
theorem directional_nonneg_of_bilinear_upper [FiniteDimensional ℝ V]
    {g : V → ℝ} {U : Set V} {ξ : (V →L[ℝ] ℝ) → V}
    {x : V} {p : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hsub : Submission.Seed.IHarm.IsDirSubsolution ξ U g) (hx : x ∈ U)
    (hexp : ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
      g (x + h) ≤ g x + p h + A h h / 2 + w * ‖h‖ ^ 2) :
    0 ≤ A (ξ p) (ξ p) := by
  obtain ⟨Q, hQ⟩ := exists_bilinear_norm_sq_le (V := V)
  have htest (w : ℝ) (hw : 0 < w) : 0 ≤ A (ξ p) (ξ p) + 2 * w * Q (ξ p) (ξ p) := by
    obtain ⟨δ, hδ, hupper⟩ := hexp w hw
    let B := A + (2 * w) • Q
    have ht := hsub x hx (bilinearTest (g x) p B x)
      (bilinearTest_contDiff (g x) p B x).contDiffAt
      (bilinearTest_apply_center (g x) p B x) (by
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
        have hh := hupper (y - x) (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
        simp only [add_sub_cancel] at hh
        have hdom := mul_le_mul_of_nonneg_left (hQ (y - x)) hw.le
        dsimp [bilinearTest, B]
        simp only [add_apply, smul_apply, smul_eq_mul]
        linarith)
    simpa only [bilinearTest_fderiv_center, bilinearTest_hessian,
      B, add_apply, smul_apply, smul_eq_mul] using ht
  apply le_of_forall_pos_le_add
  intro ε hε
  have hq : 0 ≤ Q (ξ p) (ξ p) := (sq_nonneg ‖ξ p‖).trans (hQ (ξ p))
  let w := ε / (2 * (Q (ξ p) (ξ p) + 1))
  have hw : 0 < w := by dsimp [w]; positivity
  have heq : 2 * w * (Q (ξ p) (ξ p) + 1) = ε := by
    dsimp [w]
    field_simp
  have ht := htest w hw
  nlinarith

end Submission.Obl.iharm_sum_rule
