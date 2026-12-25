import Mathlib
import Submission.Seed.IHarm.Vocabulary
import Submission.Seed.OAI360.Subgradient
import Submission.Lib.IHarmCalculus

/-!
# Quadratic expansions in directional viscosity arguments

Explicit quadratic tests, the directional inequality from an upper expansion,
and first/second order conditions for a smooth test touching a sum at quadratic
expansion points.

Adapted from: here:o001
Written in session x0013 for the theorem of sums (reference NOTES H2 and H3).
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace Submission.Lib.IHarmQuadratic

section BilinearTests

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

/-- The upper-expansion criterion only needs the viscosity condition at its center. -/
theorem directional_nonneg_of_bilinear_upper_at [FiniteDimensional ℝ V]
    {g : V → ℝ} {ξ : (V →L[ℝ] ℝ) → V}
    {x : V} {p : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hsub : ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ x → φ x = g x →
      (∀ᶠ y in 𝓝 x, g y ≤ φ y) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) x (ξ (fderiv ℝ φ x)) (ξ (fderiv ℝ φ x)))
    (hexp : ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
      g (x + h) ≤ g x + p h + A h h / 2 + w * ‖h‖ ^ 2) :
    0 ≤ A (ξ p) (ξ p) := by
  apply directional_nonneg_of_bilinear_upper (U := {x}) ?_ (mem_singleton x) hexp
  intro z hz φ hφ heq hupper
  have hz' : z = x := hz
  subst z
  exact hsub φ hφ heq hupper

end BilinearTests

section QuadraticTests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The inner-product formulation of the upper quadratic expansion criterion. -/
theorem directional_nonneg_of_quadratic_upper
    {g : E → ℝ} {U : Set E} {ξ : (E →L[ℝ] ℝ) → E}
    {x p : E} {A : E →L[ℝ] E}
    (hsub : Submission.Seed.IHarm.IsDirSubsolution ξ U g) (hx : x ∈ U)
    (hexp : ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      g (x + h) ≤ g x + inner ℝ p h + inner ℝ (A h) h / 2 + w * ‖h‖ ^ 2) :
    0 ≤ inner ℝ (A (ξ (innerSL ℝ p))) (ξ (innerSL ℝ p)) := by
  exact directional_nonneg_of_bilinear_upper
    (p := innerSL ℝ p) (A := (innerSL ℝ).comp A) hsub hx hexp

/-- An Alexandrov expansion supplied by the seed implies the viscosity inequality. -/
theorem directional_nonneg_of_quadraticExpansion
    {g : E → ℝ} {U : Set E} {ξ : (E →L[ℝ] ℝ) → E}
    {x p : E} {A : E →L[ℝ] E}
    (hsub : Submission.Seed.IHarm.IsDirSubsolution ξ U g) (hx : x ∈ U)
    (hexp : Submission.Seed.OAI360.HasQuadraticExpansion (fun h => g (x + h)) p A) :
    0 ≤ inner ℝ (A (ξ (innerSL ℝ p))) (ξ (innerSL ℝ p)) := by
  apply directional_nonneg_of_quadratic_upper hsub hx
  intro w hw
  obtain ⟨δ, hδ, hbound⟩ := hexp w hw
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have hu := (abs_le.mp (hbound h hh)).2
  simp only [Submission.Seed.OAI360.quadraticTaylor, add_zero] at hu
  linarith

end QuadraticTests

section ContactExpansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A smooth upper contact with a lower quadratic expansion fixes the first derivative
and bounds the quadratic term by the Hessian of the test. -/
theorem contact_conditions_of_bilinear_lower
    {f φ : V → ℝ} {x : V} {p : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : ∀ᶠ y in 𝓝 x, f y - φ y ≤ f x - φ x)
    (hlower : ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
      f x + p h + A h h / 2 - w * ‖h‖ ^ 2 ≤ f (x + h)) :
    p = fderiv ℝ φ x ∧ ∀ v : V, A v v ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  obtain ⟨Q, hQ⟩ := exists_bilinear_norm_sq_le (V := V)
  have htest (w : ℝ) (hw : 0 < w) : p = fderiv ℝ φ x ∧
      ∀ v : V, A v v ≤ fderiv ℝ (fderiv ℝ φ) x v v + 2 * w * Q v v := by
    obtain ⟨δ, hδ, hbound⟩ := hlower w hw
    let B : V →L[ℝ] V →L[ℝ] ℝ := A - (2 * w) • Q
    have hpoly := (bilinearTest_contDiff (f x) p B x).contDiffAt (x := x)
    have hmaxTest : IsLocalMax (fun y => bilinearTest (f x) p B x y - φ y) x := by
      filter_upwards [hmax, Metric.ball_mem_nhds x hδ] with y hy hyδ
      have hb := hbound (y - x) (by simpa only [Metric.mem_ball, dist_eq_norm] using hyδ)
      simp only [add_sub_cancel] at hb
      have hdom := mul_le_mul_of_nonneg_left (hQ (y - x)) hw.le
      simp only [bilinearTest_apply_center]
      dsimp [bilinearTest, B]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      linarith
    constructor
    · have hd := (bilinearTest_hasFDerivAt (f x) p B x x).sub
        (hφ.differentiableAt (by norm_num)).hasFDerivAt
      simp only [sub_self, map_zero, add_zero, smul_zero] at hd
      exact sub_eq_zero.mp (hmaxTest.hasFDerivAt_eq_zero hd)
    · intro v
      have hs := Submission.Lib.IHarmCalculus.fderiv2_nonpos_of_localMax
        (hpoly.sub hφ) hmaxTest v
      rw [Submission.Lib.IHarmCalculus.fderiv2_sub x v v hpoly hφ,
        bilinearTest_hessian] at hs
      dsimp [B] at hs
      simp only [sub_apply, smul_apply, smul_eq_mul] at hs
      linarith
  refine ⟨(htest 1 zero_lt_one).1, ?_⟩
  intro v
  apply le_of_forall_pos_le_add
  intro ε hε
  have hq : 0 ≤ Q v v := (sq_nonneg ‖v‖).trans (hQ v)
  let w := ε / (2 * (Q v v + 1))
  have hw : 0 < w := by dsimp [w]; positivity
  have heq : 2 * w * (Q v v + 1) = ε := by
    dsimp [w]
    field_simp
  have ht := (htest w hw).2 v
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The first- and second-order conditions at a smooth upper contact to an
Alexandrov expansion. -/
theorem contact_conditions_of_quadraticExpansion
    {f φ : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : ∀ᶠ y in 𝓝 x, f y - φ y ≤ f x - φ x)
    (hexp : Submission.Seed.OAI360.HasQuadraticExpansion (fun h => f (x + h)) p A) :
    innerSL ℝ p = fderiv ℝ φ x ∧
      ∀ v : E, inner ℝ (A v) v ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  apply contact_conditions_of_bilinear_lower (p := innerSL ℝ p)
    (A := (innerSL ℝ).comp A) hφ hmax
  intro w hw
  obtain ⟨δ, hδ, hbound⟩ := hexp w hw
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have hl := (abs_le.mp (hbound h hh)).1
  simp only [Submission.Seed.OAI360.quadraticTaylor, add_zero] at hl
  change f x + inner ℝ p h + inner ℝ (A h) h / 2 - w * ‖h‖ ^ 2 ≤ f (x + h)
  linarith

end ContactExpansion

section ProductExpansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}

/-- The sum of the factor covectors on the finite product. -/
def sumCovector (p : Fin N → V →L[ℝ] ℝ) : (Fin N → V) →L[ℝ] ℝ :=
  ∑ j, (p j).comp (ContinuousLinearMap.proj j)

/-- The block diagonal form on the finite product. -/
def blockBilinear (A : Fin N → V →L[ℝ] V →L[ℝ] ℝ) :
    (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ :=
  ∑ j, (A j).bilinearComp (ContinuousLinearMap.proj j) (ContinuousLinearMap.proj j)

lemma sumCovector_apply (p : Fin N → V →L[ℝ] ℝ) (h : Fin N → V) :
    sumCovector p h = ∑ j, p j (h j) := by
  simp [sumCovector]

lemma blockBilinear_apply (A : Fin N → V →L[ℝ] V →L[ℝ] ℝ) (h k : Fin N → V) :
    blockBilinear A h k = ∑ j, A j (h j) (k j) := by
  simp [blockBilinear, ContinuousLinearMap.bilinearComp_apply]

/-- Lower quadratic expansions add on the finite product with its usual sup norm. -/
theorem sum_bilinear_lower
    {f : Fin N → V → ℝ} {x : Fin N → V} {p : Fin N → V →L[ℝ] ℝ}
    {A : Fin N → V →L[ℝ] V →L[ℝ] ℝ}
    (hlower : ∀ j, ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
      f j (x j) + p j h + A j h h / 2 - w * ‖h‖ ^ 2 ≤ f j (x j + h)) :
    ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin N → V, ‖h‖ < δ →
      (∑ j, f j (x j)) + sumCovector p h + blockBilinear A h h / 2 - w * ‖h‖ ^ 2 ≤
        ∑ j, f j (x j + h j) := by
  intro w hw
  let κ := w / ((N : ℝ) + 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  choose δ hδ hbound using fun j => hlower j κ hκ
  have hnear : ∀ᶠ h : Fin N → V in 𝓝 0, ∀ j, ‖h j‖ < δ j := by
    apply Filter.eventually_all.mpr
    intro j
    have hlim : Tendsto (fun h : Fin N → V => h j) (𝓝 0) (𝓝 (0 : V)) :=
      (continuous_apply j).continuousAt.tendsto
    simpa only [Metric.mem_ball, dist_zero_right] using
      hlim.eventually (Metric.ball_mem_nhds (0 : V) (hδ j))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨r, hr, ?_⟩
  intro h hh
  have hall : ∀ j, ‖h j‖ < δ j := hball (by simpa only [dist_zero_right] using hh)
  have hsum := Finset.sum_le_sum (fun (j : Fin N) (_ : j ∈ Finset.univ) =>
    hbound j (h j) (hall j))
  have herr : ∑ j : Fin N, κ * ‖h j‖ ^ 2 ≤ w * ‖h‖ ^ 2 := by
    calc
      ∑ j : Fin N, κ * ‖h j‖ ^ 2 ≤ ∑ j : Fin N, κ * ‖h‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact norm_le_pi_norm h j
      _ = (N : ℝ) * κ * ‖h‖ ^ 2 := by simp; ring
      _ ≤ w * ‖h‖ ^ 2 := by
        have hκN : (N : ℝ) * κ ≤ w := by
          have heq : κ * ((N : ℝ) + 1) = w := by
            dsimp [κ]
            field_simp
          nlinarith
        exact mul_le_mul_of_nonneg_right hκN (sq_nonneg ‖h‖)
  rw [sumCovector_apply, blockBilinear_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [← Finset.sum_div] at hsum
  linarith

/-- Contact conditions for a sum of functions with factorwise lower expansions. -/
theorem sum_contact_conditions [FiniteDimensional ℝ V]
    {f : Fin N → V → ℝ} {x : Fin N → V} {p : Fin N → V →L[ℝ] ℝ}
    {A : Fin N → V →L[ℝ] V →L[ℝ] ℝ} {φ : (Fin N → V) → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : ∀ᶠ y in 𝓝 x, (∑ j, f j (y j)) - φ y ≤ (∑ j, f j (x j)) - φ x)
    (hlower : ∀ j, ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
      f j (x j) + p j h + A j h h / 2 - w * ‖h‖ ^ 2 ≤ f j (x j + h)) :
    (∀ j, p j = fderiv ℝ (fun y => φ (Function.update x j y)) (x j)) ∧
      ∀ v : Fin N → V, (∑ j, A j (v j) (v j)) ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  obtain ⟨hp, hA⟩ := contact_conditions_of_bilinear_lower
    (p := sumCovector p) (A := blockBilinear A) hφ hmax (sum_bilinear_lower hlower)
  constructor
  · intro j
    have hφ' : HasFDerivAt φ (sumCovector p) (Function.update x j (x j)) := by
      simpa only [Function.update_eq_self, hp] using
        (hφ.differentiableAt (by norm_num)).hasFDerivAt
    have hd := hφ'.comp (x j) (hasFDerivAt_update x (x j))
    have heq : (sumCovector p).comp (ContinuousLinearMap.pi
        (Pi.single j (ContinuousLinearMap.id ℝ V))) = p j := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, sumCovector_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [ContinuousLinearMap.pi_apply, hij]
      · simp
    exact (hd.congr_fderiv heq).fderiv.symm
  · intro v
    simpa only [blockBilinear_apply] using hA v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Product contact conditions in the seed's Alexandrov vocabulary. -/
theorem sum_contact_conditions_of_quadraticExpansion
    {f : Fin N → E → ℝ} {x p : Fin N → E} {A : Fin N → E →L[ℝ] E}
    {φ : (Fin N → E) → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : ∀ᶠ y in 𝓝 x, (∑ j, f j (y j)) - φ y ≤ (∑ j, f j (x j)) - φ x)
    (hexp : ∀ j, Submission.Seed.OAI360.HasQuadraticExpansion
      (fun h => f j (x j + h)) (p j) (A j)) :
    (∀ j, innerSL ℝ (p j) = fderiv ℝ (fun y => φ (Function.update x j y)) (x j)) ∧
      ∀ v : Fin N → E, (∑ j, inner ℝ (A j (v j)) (v j)) ≤
        fderiv ℝ (fderiv ℝ φ) x v v := by
  apply sum_contact_conditions (p := fun j => innerSL ℝ (p j))
    (A := fun j => (innerSL ℝ).comp (A j)) hφ hmax
  intro j w hw
  obtain ⟨δ, hδ, hbound⟩ := hexp j w hw
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have hl := (abs_le.mp (hbound h hh)).1
  simp only [Submission.Seed.OAI360.quadraticTaylor, add_zero] at hl
  change f j (x j) + inner ℝ (p j) h + inner ℝ (A j h) h / 2 - w * ‖h‖ ^ 2 ≤
    f j (x j + h)
  linarith

/-- The directional theorem of sums at points where all factors have quadratic expansions. -/
theorem sum_rule_at_quadratic_points
    {f : Fin N → E → ℝ} {U : Fin N → Set E} {x p : Fin N → E}
    {A : Fin N → E →L[ℝ] E} {φ : (Fin N → E) → ℝ}
    (ξ : Fin N → (E →L[ℝ] ℝ) → E) (c : Fin N → ℝ)
    (hsub : ∀ j, Submission.Seed.IHarm.IsDirSubsolution (ξ j) (U j) (f j))
    (hx : ∀ j, x j ∈ U j)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hmax : ∀ᶠ y in 𝓝 x, (∑ j, f j (y j)) - φ y ≤ (∑ j, f j (x j)) - φ x)
    (hexp : ∀ j, Submission.Seed.OAI360.HasQuadraticExpansion
      (fun h => f j (x j + h)) (p j) (A j)) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) x
      (fun j => c j • ξ j (fderiv ℝ (fun y => φ (Function.update x j y)) (x j)))
      (fun j => c j • ξ j (fderiv ℝ (fun y => φ (Function.update x j y)) (x j))) := by
  obtain ⟨hp, hH⟩ := sum_contact_conditions_of_quadraticExpansion hφ hmax hexp
  let v : Fin N → E := fun j =>
    ξ j (fderiv ℝ (fun y => φ (Function.update x j y)) (x j))
  have hj (j : Fin N) : 0 ≤ inner ℝ (A j (v j)) (v j) := by
    have h := directional_nonneg_of_quadraticExpansion (hsub j) (hx j) (hexp j)
    simpa only [hp j] using h
  have hs : 0 ≤ ∑ j : Fin N, inner ℝ (A j (c j • v j)) (c j • v j) := by
    apply Finset.sum_nonneg
    intro j _
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_nonneg (sq_nonneg (c j)) (hj j)]
  exact hs.trans (hH (fun j => c j • v j))

end ProductExpansion

end Submission.Lib.IHarmQuadratic
