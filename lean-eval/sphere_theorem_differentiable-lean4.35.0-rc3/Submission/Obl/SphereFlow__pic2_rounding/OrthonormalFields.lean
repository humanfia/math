import Submission.Obl.SphereFlow__pic2_rounding.FirstJets
import Submission.Obl.SphereFlow__pic2_rounding.ManifoldSchur

/-! Local orthonormal frames represented by globally smooth fields. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.constant_curvature_sphere

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- A smooth field which is unit at one point has a global smooth representative
of its normalization near that point. -/
theorem exists_smooth_normalization (Y : Fields I M) (x : M) (hx : ‖Y x‖ = 1) :
    ∃ W : Fields I M, W x = Y x ∧
      ∀ᶠ y in 𝓝 x, W y = ‖Y y‖⁻¹ • Y y ∧ ‖W y‖ = 1 := by
  let q : M → ℝ := fun y => inner ℝ (Y y) (Y y)
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := (pairing Y Y).contMDiff
  have hqx : q x = 1 := by simp [q, hx]
  let U : Set M := {y | 0 < q y}
  have hU : IsOpen U := isOpen_lt continuous_const hq.continuous
  have hxU : x ∈ U := by change 0 < q x; rw [hqx]; norm_num
  let α : M → ℝ := fun y => (Real.sqrt (q y))⁻¹
  have hα (y : M) (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ α y :=
    (((Real.contDiffAt_sqrt (ne_of_gt hy)).inv
      (ne_of_gt (Real.sqrt_pos.mpr hy))).contMDiffAt).comp y hq.contMDiffAt
  let Z : (y : M) → TangentSpace I y := fun y => α y • Y y
  have hZ : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y)) U :=
    fun y hy => ((hα y hy).smul_section Y.contMDiff.contMDiffAt).contMDiffWithinAt
  obtain ⟨W, hW, he⟩ := exists_contMDiff_section_eventuallyEq hU hxU hZ
  have hαeq (y : M) : α y = ‖Y y‖⁻¹ := by
    simp only [α, q, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨W, hW⟩, ?_, ?_⟩
  · change W x = Y x
    rw [he.self_of_nhds]
    simp [Z, hαeq, hx]
  · filter_upwards [he, hU.mem_nhds hxU] with y hey hy
    have hn : ‖Y y‖ ≠ 0 := by
      intro h
      have hz : q y = 0 := by simp [q, h]
      exact (ne_of_gt hy) hz
    have he' : W y = ‖Y y‖⁻¹ • Y y := by rw [hey]; simp [Z, hαeq]
    refine ⟨he', ?_⟩
    change ‖W y‖ = 1
    rw [he', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]

/-- Any orthonormal family at one point extends to global smooth fields that
are orthonormal throughout some neighborhood of that point. -/
theorem exists_local_orthonormal_fields {n : ℕ} (x : M)
    (v : Fin n → TangentSpace I x)
    (hv : ∀ i j, inner ℝ (v i) (v j) = if i = j then 1 else 0) :
    ∃ e : Fin n → Fields I M, (∀ i, e i x = v i) ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · exact Filter.Eventually.of_forall fun _ i => Fin.elim0 i
  | succ n ih =>
    have hfront (i j : Fin n) : inner ℝ (v i.castSucc) (v j.castSucc) =
        if i = j then 1 else 0 := by simpa only [Fin.castSucc_inj] using hv i.castSucc j.castSucc
    obtain ⟨e, hex, he⟩ := ih (fun i => v i.castSucc) hfront
    obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
      (I := I) (v (Fin.last n))
    let Z : Fields I M := ⟨V, hV⟩
    let Y : Fields I M := Z - ∑ i : Fin n, fmul (pairing (e i) Z) (e i)
    have hY (y : M) : Y y = Z y - ∑ i : Fin n, inner ℝ (e i y) (Z y) • e i y := by
      change Z y - fieldEval y (∑ i : Fin n, fmul (pairing (e i) Z) (e i)) = _
      rw [map_sum]
      rfl
    have hYx : Y x = v (Fin.last n) := by
      rw [hY]
      have hz : Z x = v (Fin.last n) := hVx
      rw [hz]
      have hzero : (∑ i : Fin n, inner ℝ (e i x) (v (Fin.last n)) • e i x) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hex, hv]
        simp
      rw [hzero, sub_zero]
    have hnorm : ‖Y x‖ = 1 := by
      rw [hYx]
      have h := hv (Fin.last n) (Fin.last n)
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (v (Fin.last n))]
    obtain ⟨W, hWx, hW⟩ := exists_smooth_normalization Y x hnorm
    refine ⟨Fin.snoc e W, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hWx.trans hYx
      · simpa using hex j
    · filter_upwards [he, hW] with y hey hWy
      have horth (j : Fin n) : inner ℝ (Y y) (e j y) = 0 := by
        rw [hY, inner_sub_left, sum_inner]
        simp only [real_inner_smul_left, hey]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [real_inner_comm]
        exact sub_self _
      have hWj (j : Fin n) : inner ℝ (W y) (e j y) = 0 := by
        rw [hWy.1, real_inner_smul_left, horth, mul_zero]
      intro i j
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · simp [hWy.2]
        · rw [Fin.snoc_last, Fin.snoc_castSucc, hWj,
            ite_eq_right (Fin.castSucc_ne_last b).symm]
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · rw [Fin.snoc_castSucc, Fin.snoc_last, real_inner_comm, hWj]
          simp
        · simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using hey a b

end Submission.Obl.SphereFlow__pic2_rounding
