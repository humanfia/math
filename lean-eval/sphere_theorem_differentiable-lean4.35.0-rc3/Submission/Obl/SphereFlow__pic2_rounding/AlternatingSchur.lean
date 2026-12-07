import Submission.Obl.SphereFlow__pic2_rounding.TensorSchur

/-! Quantitative Schur through an alternating tensor product.

The tensor `Rm ⊗ I - I ⊗ Rm` removes the unknown round factor without
introducing its derivatives. Its first derivative controls all of `∇Rm`
by the differential Bianchi identity.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option linter.unusedSectionVars false

/-- Every component of the round tensor in an orthonormal basis has absolute
value at most one. -/
theorem abs_schurRound_le_one {n : ℕ} (i j k l : Fin n) :
    |schurRound i j k l| ≤ 1 := by
  unfold schurRound
  split_ifs <;> norm_num

/-- If the alternating product of `D` with the round tensor is small, Bianchi
forces `D` itself to be small. No scalar factor or its regularity is assumed. -/
theorem schur_bound_of_alternating_product {n : ℕ} (hn : 3 ≤ n)
    (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hbianchi : ∀ a i j k l, D a i j k l + D i j a k l + D j a i k l = 0)
    {ε : ℝ}
    (halt : ∀ a i j k l p q r s,
      |D a i j k l * schurRound p q r s -
        schurRound i j k l * D a p q r s| ≤ ε) :
    ∀ a i j k l, |D a i j k l| ≤ 4 * ε := by
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  let s : Fin n → ℝ := fun a => D a p q p q
  have hd (a i j k l : Fin n) :
      |D a i j k l - s a * schurRound i j k l| ≤ ε := by
    have h := halt a i j k l p q p q
    simpa only [schurRound, ite_true, ite_eq_right hpq, ite_eq_right hpq.symm,
      mul_one, mul_zero, sub_zero, s, mul_comm] using h
  have hs := schur_defect_bound_of_bianchi hn D s hbianchi hd
  intro a i j k l
  calc
    |D a i j k l| = |(D a i j k l - s a * schurRound i j k l) +
        s a * schurRound i j k l| := by ring_nf
    _ ≤ |D a i j k l - s a * schurRound i j k l| +
        |s a * schurRound i j k l| := abs_add_le _ _
    _ ≤ ε + |s a| := add_le_add (hd a i j k l) (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_schurRound_le_one i j k l) (abs_nonneg (s a)))
    _ ≤ 4 * ε := by linarith [hs a]

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The metric wedge is bounded by two on arbitrary unit vectors. -/
theorem abs_roundEvaluation_le_two (X : Fin 4 → Fields I M) (x : M)
    (hX : UnitFields X x) : |roundEvaluation X x| ≤ 2 := by
  have h (i j : Fin 4) : |inner ℝ (X i x) (X j x)| ≤ 1 := by
    simpa only [hX i, hX j, one_mul] using abs_real_inner_le_norm (X i x) (X j x)
  have hmul (i j k l : Fin 4) :
      |inner ℝ (X i x) (X j x) * inner ℝ (X k x) (X l x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h i j) (h k l) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change |inner ℝ (X 0 x) (X 2 x) * inner ℝ (X 1 x) (X 3 x) -
    inner ℝ (X 0 x) (X 3 x) * inner ℝ (X 1 x) (X 2 x)| ≤ 2
  exact (abs_sub _ _).trans (by linarith [hmul 0 2 1 3, hmul 0 3 1 2])

/-- A scalar-free quantitative Schur estimate. Control of the derivative of
`Rm ⊗ I - I ⊗ Rm` controls every unit evaluation of `∇Rm`. -/
theorem drm_bound_of_alternating_product
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {ε : ℝ} (x : M)
    (halt : ∀ (A : Fields I M) (X Y : Fin 4 → Fields I M),
      ‖A x‖ = 1 → UnitFields X x → UnitFields Y x →
      |drm cov A (X 0) (X 1) (X 3) (X 2) x * roundEvaluation Y x -
        roundEvaluation X x * drm cov A (Y 0) (Y 1) (Y 3) (Y 2) x| ≤ ε)
    (A : Fields I M) (X : Fin 4 → Fields I M)
    (hA : ‖A x‖ = 1) (hX : UnitFields X x) :
    |drm cov A (X 0) (X 1) (X 3) (X 2) x| ≤ 7 * ε := by
  classical
  have hn0 : 0 < Module.finrank ℝ E := by omega
  obtain ⟨b, hb⟩ := orthonormalBasis_with_vector x (A x) hA hn0
  choose V hV hVx using fun i : Fin (Module.finrank ℝ E) =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (b i)
  let e : Fin (Module.finrank ℝ E) → Fields I M := fun i => ⟨V i, hV i⟩
  have he (i : Fin (Module.finrank ℝ E)) : e i x = b i := hVx i
  have horth (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (e i x) (e j x) = if i = j then 1 else 0 := by
    rw [he, he]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hunit (i : Fin (Module.finrank ℝ E)) : ‖e i x‖ = 1 := by
    rw [he]
    exact b.orthonormal.norm_eq_one i
  let p : Fin (Module.finrank ℝ E) := ⟨0, hn0⟩
  let q : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  let Y : Fin 4 → Fields I M := ![e p, e q, e p, e q]
  have hY : UnitFields Y x := by intro i; fin_cases i <;> simp [Y, hunit]
  have hRY : roundEvaluation Y x = 1 := by
    simp [roundEvaluation, Y, horth, hpq, hpq.symm, hunit]
  let s : Fin (Module.finrank ℝ E) → ℝ := fun a => drm cov (e a) (e p) (e q) (e q) (e p) x
  have hd (a i j k l : Fin (Module.finrank ℝ E)) :
      |drm cov (e a) (e i) (e j) (e l) (e k) x - s a * schurRound i j k l| ≤ ε := by
    have hu : UnitFields ![e i, e j, e k, e l] x := by
      intro r; fin_cases r <;> simp [hunit]
    have h := halt (e a) ![e i, e j, e k, e l] Y (hunit a) hu hY
    have hRX : roundEvaluation ![e i, e j, e k, e l] x = schurRound i j k l := by
      change inner ℝ (e i x) (e k x) * inner ℝ (e j x) (e l x) -
        inner ℝ (e i x) (e l x) * inner ℝ (e j x) (e k x) = _
      simp only [horth, schurRound]
    rw [hRY, hRX] at h
    change |drm cov (e a) (e i) (e j) (e l) (e k) x * 1 -
      schurRound i j k l * s a| ≤ ε at h
    simpa only [mul_one, one_mul, mul_comm] using h
  have hs := schur_defect_bound_of_bianchi hn
    (fun a i j k l => drm cov (e a) (e i) (e j) (e l) (e k) x) s
    (fun a i j k l => drm_bianchi cov htor (e a) (e i) (e j) (e l) (e k) x) hd p
  have hAp : A x = e p x := by rw [he, hb]
  have hD : drm cov A (e p) (e q) (e q) (e p) x = s p := by
    have hp (W : Fields I M) : nabla cov A W x = nabla cov (e p) W x := by
      simp only [nabla_apply, hAp]
    change drm cov A (e p) (e q) (e q) (e p) x =
      drm cov (e p) (e p) (e q) (e q) (e p) x
    simp only [drm_eq cov hmet, dir_apply, hAp]
    rw [rm_congr cov htor x (hp (e p)) rfl rfl rfl,
      rm_congr cov htor x rfl (hp (e q)) rfl rfl,
      rm_congr cov htor x rfl rfl (hp (e q)) rfl,
      rm_congr cov htor x rfl rfl rfl (hp (e p))]
  have h := halt A X Y hA hX hY
  simp only [hRY, mul_one] at h
  change |drm cov A (X 0) (X 1) (X 3) (X 2) x -
    roundEvaluation X x * drm cov A (e p) (e q) (e q) (e p) x| ≤ ε at h
  rw [hD] at h
  calc
    |drm cov A (X 0) (X 1) (X 3) (X 2) x| =
        |(drm cov A (X 0) (X 1) (X 3) (X 2) x - roundEvaluation X x * s p) +
          roundEvaluation X x * s p| := by ring_nf
    _ ≤ |drm cov A (X 0) (X 1) (X 3) (X 2) x - roundEvaluation X x * s p| +
        |roundEvaluation X x * s p| := abs_add_le _ _
    _ ≤ ε + 2 * |s p| := add_le_add h (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_roundEvaluation_le_two X x hX) (abs_nonneg _))
    _ ≤ 7 * ε := by linarith

end Submission.Obl.SphereFlow__pic2_rounding
