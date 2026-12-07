import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MixedGradient

/-! Globally smooth fields forming a local orthonormal frame in dimension three. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Smoothly normalize a field near a point where it is already unit. The denominator
is regularized away from that point so the scalar multiplier is globally smooth. -/
theorem exists_local_unit_multiplier (V : Fields I M) (x : M)
    (hV : inner ℝ (V x) (V x) = 1) :
    ∃ a : Scalars I M, a x = 1 ∧
      ∀ᶠ y in 𝓝 x, inner ℝ (a y • V y) (a y • V y) = 1 := by
  let q : Scalars I M := pairing V V
  let qpos : M → ℝ := fun y => q y + Real.smoothTransition (2 - 4 * q y)
  have hqp (y : M) : 0 < qpos y := by
    have hq : 0 ≤ q y := by
      change 0 ≤ inner ℝ (V y) (V y)
      exact real_inner_self_nonneg
    by_cases hy : q y ≤ 1 / 4
    · have hh : 1 ≤ 2 - 4 * q y := by linarith
      dsimp [qpos]
      rw [Real.smoothTransition.one_of_one_le hh]
      linarith
    · have hq' : 0 < q y := by linarith
      exact add_pos_of_pos_of_nonneg hq' (Real.smoothTransition.nonneg _)
  have hqs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ qpos :=
    q.contMDiff.add ((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      (contMDiff_const.sub (contMDiff_const.mul q.contMDiff)))
  have has : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun y => (Real.sqrt (qpos y))⁻¹) := by
    intro y
    have hs := (Real.contDiffAt_sqrt (hqp y).ne').comp_contMDiffAt (hqs y)
    exact (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (hqp y)).ne').comp_contMDiffAt
      (f := fun z : M => Real.sqrt (qpos z)) hs
  let a : Scalars I M := ⟨fun y => (Real.sqrt (qpos y))⁻¹, has⟩
  have hqx : q x = 1 := hV
  have hlocal : ∀ᶠ y in 𝓝 x, 1 / 2 < q y :=
    continuousAt_const.eventually_lt q.contMDiff.continuous.continuousAt (by rw [hqx]; norm_num)
  have hval (y : M) (hy : 1 / 2 < q y) : a y = (Real.sqrt (q y))⁻¹ := by
    change (Real.sqrt (q y + Real.smoothTransition (2 - 4 * q y)))⁻¹ = _
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * q y ≤ 0), add_zero]
  refine ⟨a, ?_, ?_⟩
  · rw [hval x (by rw [hqx]; norm_num), hqx]
    norm_num
  · filter_upwards [hlocal] with y hy
    rw [real_inner_smul_left, real_inner_smul_right, hval y hy]
    change (Real.sqrt (q y))⁻¹ * ((Real.sqrt (q y))⁻¹ * q y) = 1
    have hq : 0 < q y := by linarith
    have hr : (Real.sqrt (q y)) ^ 2 = q y := Real.sq_sqrt hq.le
    have hn : Real.sqrt (q y) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp
    nlinarith only [hr]

variable [T2Space M]

/-- Three prescribed orthonormal values extend to smooth fields orthonormal on a
neighborhood. Smooth regularized normalization keeps all fields globally defined. -/
theorem exists_local_orthonormal_three (x : M) (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x)) :
    ∃ e : Fin 3 → Fields I M,
      ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0 := by
  have hex (i : Fin 3) : ∃ V : Fields I M, V x = b i := by
    obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (b i)
    exact ⟨⟨V, hV⟩, hVx⟩
  choose V hV using hex
  have hb (i j : Fin 3) : inner ℝ (V i x) (V j x) = if i = j then 1 else 0 := by
    rw [hV, hV]
    exact b.inner_eq_ite i j
  obtain ⟨a₀, ha₀, hunit₀⟩ := exists_local_unit_multiplier (V 0) x (by simpa using hb 0 0)
  let e₀ := fmul a₀ (V 0)
  have he₀ : e₀ x = V 0 x := by simp [e₀, ha₀]
  let W₁ := V 1 - fmul (pairing e₀ (V 1)) e₀
  have hW₁ : W₁ x = V 1 x := by
    change V 1 x - inner ℝ (e₀ x) (V 1 x) • e₀ x = V 1 x
    rw [he₀, hb 0 1]
    simp
  obtain ⟨a₁, ha₁, hunit₁⟩ := exists_local_unit_multiplier W₁ x (by rw [hW₁, hb 1 1]; simp)
  let e₁ := fmul a₁ W₁
  have he₁ : e₁ x = V 1 x := by simp only [e₁, fmul_apply, ha₁, one_smul, hW₁]
  let W₂ := V 2 - fmul (pairing e₀ (V 2)) e₀ - fmul (pairing e₁ (V 2)) e₁
  have hW₂ : W₂ x = V 2 x := by
    change V 2 x - inner ℝ (e₀ x) (V 2 x) • e₀ x - inner ℝ (e₁ x) (V 2 x) • e₁ x = V 2 x
    rw [he₀, he₁, hb 0 2, hb 1 2]
    simp
  obtain ⟨a₂, -, hunit₂⟩ := exists_local_unit_multiplier W₂ x (by rw [hW₂, hb 2 2]; simp)
  let e₂ := fmul a₂ W₂
  refine ⟨![e₀, e₁, e₂], ?_⟩
  filter_upwards [hunit₀, hunit₁, hunit₂] with y h₀ h₁ h₂
  change inner ℝ (e₀ y) (e₀ y) = 1 at h₀
  change inner ℝ (e₁ y) (e₁ y) = 1 at h₁
  change inner ℝ (e₂ y) (e₂ y) = 1 at h₂
  have h01 : inner ℝ (e₀ y) (e₁ y) = 0 := by
    change inner ℝ (e₀ y) (a₁ y • (V 1 y - inner ℝ (e₀ y) (V 1 y) • e₀ y)) = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, h₀]
    ring
  have h10 : inner ℝ (e₁ y) (e₀ y) = 0 := (real_inner_comm _ _).trans h01
  have h02 : inner ℝ (e₀ y) (e₂ y) = 0 := by
    change inner ℝ (e₀ y) (a₂ y • (V 2 y - inner ℝ (e₀ y) (V 2 y) • e₀ y -
      inner ℝ (e₁ y) (V 2 y) • e₁ y)) = 0
    rw [real_inner_smul_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, h₀, h01]
    ring
  have h20 : inner ℝ (e₂ y) (e₀ y) = 0 := (real_inner_comm _ _).trans h02
  have h12 : inner ℝ (e₁ y) (e₂ y) = 0 := by
    change inner ℝ (e₁ y) (a₂ y • (V 2 y - inner ℝ (e₀ y) (V 2 y) • e₀ y -
      inner ℝ (e₁ y) (V 2 y) • e₁ y)) = 0
    rw [real_inner_smul_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, h10, h₁]
    ring
  have h21 : inner ℝ (e₂ y) (e₁ y) = 0 := (real_inner_comm _ _).trans h12
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h01
  · exact h02
  · exact h10
  · exact h₁
  · exact h12
  · exact h20
  · exact h21
  · exact h₂

/-- Existence of the smooth local orthonormal frames used by the differential estimates. -/
theorem exists_local_orthonormal_fields (hdim : Module.finrank ℝ E = 3) (x : M) :
    ∃ e : Fin (Module.finrank ℝ E) → Fields I M,
      ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0 := by
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  obtain ⟨e, he⟩ := exists_local_orthonormal_three x b
  refine ⟨fun i => e (Fin.cast hdim i), ?_⟩
  filter_upwards [he] with y hy
  intro i j
  simpa using hy (Fin.cast hdim i) (Fin.cast hdim j)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
