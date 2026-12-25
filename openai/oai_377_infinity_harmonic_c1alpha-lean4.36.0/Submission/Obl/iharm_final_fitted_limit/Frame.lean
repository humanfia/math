import Mathlib
import Submission.Lib.IHarmTransform

open Filter
open scoped Topology

namespace Submission.Obl.iharm_final_fitted_limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def direction (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)

def Solution (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ z φ, ContDiffAt ℝ 2 φ z → φ z = v z →
    ((∀ᶠ w in 𝓝 z, v w ≤ φ w) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧
    ((∀ᶠ w in 𝓝 z, φ w ≤ v w) →
      fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)

def Fit (C0 : ℝ) (v : E × ℝ → ℝ) (x : E) (t r : ℝ) (p : E) (a : ℝ) : Prop :=
  ∀ h ℓ, |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r →
    |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r

def Fits (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ x t r, 0 < r → ∃ p a, Fit C0 v x t r p a

def Centered (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  v (0, 1) = 0 ∧ ∀ h ℓ, |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0

/-- The radius `R` fit at `(x,R)` becomes the zero fit at `(0,1)`. -/
noncomputable def fittedFrame (v : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (z : E × ℝ) : ℝ :=
  (v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2) - v (x, R)) / R -
    inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1)

noncomputable def frameLinear (R : ℝ) (hR : R ≠ 0) (p : E) : (E × ℝ) ≃L[ℝ] E × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (R • (z.1 + z.2 • p), R * z.2)
      invFun := fun z => (R⁻¹ • z.1 - (R⁻¹ * z.2) • p, R⁻¹ * z.2)
      map_add' := by
        intro z w
        ext <;> simp [add_smul, smul_add, mul_add]
        module
      map_smul' := by
        intro c z
        ext <;> simp [smul_add, smul_smul, mul_comm, mul_left_comm]
      left_inv := by
        intro z
        ext <;> simp [smul_add, smul_smul, hR]
      right_inv := by
        intro z
        ext <;> simp [smul_smul, hR] }

omit [FiniteDimensional ℝ E] in
lemma fittedFrame_centered (v : E × ℝ → ℝ) {R C0 : ℝ} (hR : 0 < R)
    (x p : E) (a : ℝ) (hf : Fit C0 v x R R p a) :
    Centered C0 (fittedFrame v R x p a) := by
  constructor
  · simp [fittedFrame]
  · intro h ℓ hℓ hh
    have hl : |R * ℓ| ≤ R := by simpa [abs_mul, abs_of_pos hR] using mul_le_mul_of_nonneg_left hℓ hR.le
    have hd : ‖R • (h + ℓ • p) - (R * ℓ) • p‖ ≤ R := by
      simpa [smul_add, smul_smul, norm_smul, abs_of_pos hR] using
        mul_le_mul_of_nonneg_left hh hR.le
    have hf' := hf (R • (h + ℓ • p)) (R * ℓ) hl hd
    have heq : fittedFrame v R x p a (h, 1 + ℓ) =
        (v (x + R • (h + ℓ • p), R + R * ℓ) - v (x, R) -
          inner ℝ p (R • (h + ℓ • p)) - (a - ‖p‖ ^ 2 / 2) * (R * ℓ)) / R := by
      simp only [fittedFrame, add_sub_cancel_left, smul_add,
        smul_smul, mul_add, mul_one, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, add_assoc]
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hR]
    exact (div_le_iff₀ hR).2 hf'

lemma frameLinear_apply (R : ℝ) (hR : R ≠ 0) (p : E) (z : E × ℝ) :
    frameLinear R hR p z = (R • (z.1 + z.2 • p), R * z.2) := rfl

lemma frameLinear_symm_apply (R : ℝ) (hR : R ≠ 0) (p : E) (z : E × ℝ) :
    (frameLinear R hR p).symm z =
      (R⁻¹ • z.1 - (R⁻¹ * z.2) • p, R⁻¹ * z.2) := rfl

noncomputable def frameAffine (p : E) (a : ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  -((InnerProductSpace.toDual ℝ E) p).comp (ContinuousLinearMap.fst ℝ E ℝ) -
    (a + ‖p‖ ^ 2 / 2) • ContinuousLinearMap.snd ℝ E ℝ

lemma frameAffine_apply (p : E) (a : ℝ) (z : E × ℝ) :
    frameAffine p a z = -inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * z.2 := by
  rfl

lemma frame_direction (R : ℝ) (hR : R ≠ 0) (p : E) (a : ℝ)
    (L : (E × ℝ) →L[ℝ] ℝ) :
    (frameLinear R hR p).symm
        (direction ((R • (L - frameAffine p a)).comp
          (frameLinear R hR p).symm.toContinuousLinearMap)) =
      R⁻¹ • direction L := by
  let g := (InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hg : (InnerProductSpace.toDual ℝ E).symm
      (((R • (L - frameAffine p a)).comp
        (frameLinear R hR p).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inl ℝ E ℝ)) = g + p := by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext h
    have he : (R⁻¹ • h, (0 : ℝ)) = R⁻¹ • (h, (0 : ℝ)) := by simp
    simp [g, frameAffine, frameLinear_symm_apply, ContinuousLinearMap.comp_apply,
      map_sub, map_smul]
    rw [he, map_smul]
    simp [smul_eq_mul, mul_add, hR]
  simp only [direction, hg, frameLinear_symm_apply, mul_one, Prod.smul_mk,
    smul_add]
  simp [g]

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

omit [FiniteDimensional ℝ E] in
lemma Solution.affine_transform {d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ}
    {v : E × ℝ → ℝ} (hv : Solution d v) (M : (E × ℝ) ≃L[ℝ] E × ℝ)
    (b : E × ℝ) (A : (E × ℝ) →L[ℝ] ℝ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Solution (fun L => M.symm (d ((c⁻¹ • (L - A)).comp M.symm.toContinuousLinearMap)))
      (fun y => c • v (M y + b) + A y + a) := by
  have hu : IsDirSubsolution d Set.univ v := by
    intro z hz φ hφ ht hh
    exact (hv z φ hφ ht).1 hh
  have hl : IsDirSubsolution (fun L => d (-L)) Set.univ (fun z => -v z) := by
    apply dirSubsolution_neg_iff.mpr
    intro z hz φ hφ ht hh
    exact (hv z φ hφ ht).2 hh
  have hu' := dirSubsolution_affine_transform hu M b A a hc
  have hl' := dirSubsolution_affine_transform hl M b (-A) (-a) hc
  intro z φ hφ ht
  constructor
  · exact hu' z (by trivial) φ hφ ht
  · intro hh
    have ht' : -φ z = c • -v (M z + b) + (-A) z + -a := by
      simp only [neg_apply, smul_neg]
      rw [ht]
      ring
    have hh' : ∀ᶠ w in 𝓝 z, c • -v (M w + b) + (-A) w + -a ≤ -φ w := by
      filter_upwards [hh] with w hw
      simp only [neg_apply, smul_neg]
      linarith
    have hh'' := hl' z (by trivial) (fun y => -φ y) hφ.neg ht' hh'
    have he : -((c⁻¹ • (-fderiv ℝ φ z - -A)).comp M.symm.toContinuousLinearMap) =
        (c⁻¹ • (fderiv ℝ φ z - A)).comp M.symm.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro y
      simp
      ring
    simp only [fderiv_fun_neg, he] at hh''
    rw [Submission.Lib.IHarmCalculus.fderiv2_neg] at hh''
    linarith

lemma fittedFrame_as_transform (v : E × ℝ → ℝ) (R : ℝ) (hR : R ≠ 0)
    (x p : E) (a : ℝ) (z : E × ℝ) :
    fittedFrame v R x p a z = R⁻¹ •
        v (frameLinear R hR p z + (x - R • p, 0)) +
      frameAffine p a z + (a + ‖p‖ ^ 2 / 2 - v (x, R) / R) := by
  have hp : R • (z.1 + z.2 • p) + (x - R • p) =
      x + R • z.1 + (R * (z.2 - 1)) • p := by module
  simp only [fittedFrame, frameLinear_apply, Prod.mk_add_mk, add_zero,
    frameAffine_apply, hp, smul_eq_mul]
  ring

lemma fittedFrame_solution {v : E × ℝ → ℝ} (hv : Solution direction v)
    {R : ℝ} (hR : 0 < R) (x p : E) (a : ℝ) :
    Solution direction (fittedFrame v R x p a) := by
  have hh := hv.affine_transform (frameLinear R hR.ne' p) (x - R • p, 0)
    (frameAffine p a) (a + ‖p‖ ^ 2 / 2 - v (x, R) / R) (inv_pos.mpr hR)
  have he : (fun L : (E × ℝ) →L[ℝ] ℝ =>
      (frameLinear R hR.ne' p).symm
        (direction (((R⁻¹)⁻¹ • (L - frameAffine p a)).comp
          (frameLinear R hR.ne' p).symm.toContinuousLinearMap))) =
      fun L => R⁻¹ • direction L := by
    funext L
    simpa only [inv_inv] using frame_direction R hR.ne' p a L
  rw [he] at hh
  have hf : (fun y => R⁻¹ • v (frameLinear R hR.ne' p y + (x - R • p, 0)) +
      frameAffine p a y + (a + ‖p‖ ^ 2 / 2 - v (x, R) / R)) =
      fittedFrame v R x p a := by
    funext z
    exact (fittedFrame_as_transform v R hR.ne' x p a z).symm
  rw [hf] at hh
  intro z φ hφ ht
  have hh' := hh z φ hφ ht
  simp only [map_smul, smul_apply, smul_eq_mul] at hh'
  constructor
  · intro hu
    have hu' := hh'.1 hu
    nlinarith [sq_pos_of_pos (inv_pos.mpr hR)]
  · intro hl
    have hl' := hh'.2 hl
    nlinarith [sq_pos_of_pos (inv_pos.mpr hR)]

omit [FiniteDimensional ℝ E] in
lemma fittedFrame_continuous {v : E × ℝ → ℝ} (hv : Continuous v)
    (R : ℝ) (x p : E) (a : ℝ) : Continuous (fittedFrame v R x p a) := by
  unfold fittedFrame
  fun_prop


omit [FiniteDimensional ℝ E] in
lemma fittedFrame_increment (v : E × ℝ → ℝ) {R : ℝ} (hR : R ≠ 0)
    (x p : E) (a : ℝ) (y : E) (s : ℝ) (q : E) (b : ℝ) (h : E) (ℓ : ℝ) :
    fittedFrame v R x p a (y + h, s + ℓ) - fittedFrame v R x p a (y, s) -
        inner ℝ (q - p) h - (b - a - ‖q - p‖ ^ 2 / 2) * ℓ =
      (v ((x + R • y + (R * (s - 1)) • p) + R • (h + ℓ • p), R * s + R * ℓ) -
        v (x + R • y + (R * (s - 1)) • p, R * s) -
        inner ℝ q (R • (h + ℓ • p)) - (b - ‖q‖ ^ 2 / 2) * (R * ℓ)) / R := by
  have hp : x + R • (y + h) + (R * (s + ℓ - 1)) • p =
      (x + R • y + (R * (s - 1)) • p) + R • (h + ℓ • p) := by module
  simp only [fittedFrame, hp, mul_add, inner_sub_left, inner_add_right,
    inner_smul_right, norm_sub_sq_real, real_inner_comm p q]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
lemma fittedFrame_fits {v : E × ℝ → ℝ} {C0 : ℝ} (hv : Fits C0 v)
    {R : ℝ} (hR : 0 < R) (x p : E) (a : ℝ) :
    Fits C0 (fittedFrame v R x p a) := by
  intro y s ρ hρ
  obtain ⟨q, b, hf⟩ := hv (x + R • y + (R * (s - 1)) • p) (R * s) (R * ρ)
    (mul_pos hR hρ)
  refine ⟨q - p, b - a, ?_⟩
  intro h ℓ hℓ hh
  have hl : |R * ℓ| ≤ R * ρ := by
    simpa [abs_mul, abs_of_pos hR] using mul_le_mul_of_nonneg_left hℓ hR.le
  have he : R • (h + ℓ • p) - (R * ℓ) • q = R • (h - ℓ • (q - p)) := by module
  have hd : ‖R • (h + ℓ • p) - (R * ℓ) • q‖ ≤ R * ρ := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hh hR.le
  rw [fittedFrame_increment v hR.ne' x p a y s q b h ℓ, abs_div, abs_of_pos hR]
  apply (div_le_iff₀ hR).2
  convert hf (R • (h + ℓ • p)) (R * ℓ) hl hd using 1
  ring

lemma frame_mem (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop)
    (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ)
    (hd : ∀ L, d L = direction L)
    (hA : ∀ v, A v ↔ Continuous v ∧ Solution d v ∧ Fits C0 v)
    {v : E × ℝ → ℝ} (hv : A v) {R : ℝ} (hR : 0 < R)
    (x p : E) (a : ℝ) (hfit : Fit C0 v x R R p a) :
    A (fittedFrame v R x p a) ∧ Centered C0 (fittedFrame v R x p a) := by
  have he : d = direction := funext hd
  subst d
  have hv' := (hA v).1 hv
  refine ⟨(hA _).2 ⟨fittedFrame_continuous hv'.1 R x p a,
    fittedFrame_solution hv'.2.1 hR x p a,
    fittedFrame_fits hv'.2.2 hR x p a⟩,
    fittedFrame_centered v hR x p a hfit⟩

omit [FiniteDimensional ℝ E] in
lemma fittedFrame_formula (v : E × ℝ → ℝ) {R : ℝ} (hR : R ≠ 0)
    (x p : E) (a : ℝ) (X : E) (T : ℝ) :
    fittedFrame v R x p a (X, T) =
      (v (x + R • X + (R * (T - 1)) • p, R * T) - v (x, R) -
        R * inner ℝ p X - R * (a + ‖p‖ ^ 2 / 2) * (T - 1)) / R := by
  dsimp [fittedFrame]
  field_simp

end Submission.Obl.iharm_final_fitted_limit
