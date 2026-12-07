import Submission.Obl.constant_curvature_sphere.Curvature
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

section MetricCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [CompleteSpace E] in
/-- A nonzero value of a smooth field can be preserved while making its length locally constant. -/
theorem exists_smooth_field_const_inner_self
    {Z : ∀ x : M, TangentSpace I x}
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) {x : M} (hx : Z x ≠ 0) :
    ∃ W : ∀ y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% W) ∧ W x = Z x ∧
        ∀ᶠ y in 𝓝 x, inner ℝ (W y) (W y) = inner ℝ (Z x) (Z x) := by
  let q : M → ℝ := fun y ↦ inner ℝ (Z y) (Z y)
  have hq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (Z y) (Z y)) :=
    (isContMDiffRiemannianBundle_iff_inner (I := I) (F := E) (V := TangentSpace I)).mp
      inferInstance Z Z hZ hZ
  have hqx : 0 < q x := real_inner_self_pos.mpr hx
  let u := {y : M | 0 < q y}
  have hu : IsOpen u := isOpen_lt continuous_const hq.continuous
  let a : M → ℝ := fun y ↦ Real.sqrt (q x) / Real.sqrt (q y)
  have ha : ContMDiffOn I 𝓘(ℝ) ∞ a u := by
    intro y hy
    have hs : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (q y)) y :=
      (Real.contDiffAt_sqrt (ne_of_gt hy)).contMDiffAt.comp y (hq y)
    exact (contMDiffAt_const.div₀ hs (ne_of_gt (Real.sqrt_pos.mpr hy))).contMDiffWithinAt
  have haz : ContMDiffOn I I.tangent ∞ (T% (a • Z)) u := ha.smul_section hZ.contMDiffOn
  obtain ⟨W, hW, heW⟩ := exists_contMDiff_section_eventuallyEq hu hqx haz
  refine ⟨W, hW, ?_, ?_⟩
  · rw [heW.self_of_nhds]
    change a x • Z x = Z x
    simp [a, ne_of_gt (Real.sqrt_pos.mpr hqx)]
  · filter_upwards [heW, hu.mem_nhds hqx] with y hyW hy
    rw [hyW]
    change inner ℝ (a y • Z y) (a y • Z y) = q x
    rw [real_inner_smul_left, real_inner_smul_right]
    change a y * (a y * q y) = q x
    dsimp only [a]
    have hqy : 0 < q y := hy
    have hsy : Real.sqrt (q y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqy)
    have hsy2 : Real.sqrt (q y) ^ 2 = q y := Real.sq_sqrt (le_of_lt hqy)
    have hsx2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (le_of_lt hqx)
    field_simp
    nlinarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The derivative of a locally constant scalar function vanishes. -/
theorem mvfderiv_eq_zero_of_eventually_const {f : M → ℝ} {x : M} {c : ℝ}
    (he : f =ᶠ[𝓝 x] fun _ ↦ c) : mvfderiv I f x = 0 := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  simp

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include hmet

omit [ContMDiffCovariantDerivative cov ∞] [FiniteDimensional ℝ E] [CompleteSpace E]
  [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A field of locally constant length has covariant derivative perpendicular to itself. -/
theorem inner_cov_self_eq_zero_of_const_inner
    {W : ∀ x : M, TangentSpace I x}
    (hW : ContMDiff I I.tangent ∞ (T% W)) {x : M} {c : ℝ}
    (he : (fun y ↦ inner ℝ (W y) (W y)) =ᶠ[𝓝 x] fun _ ↦ c)
    (v : TangentSpace I x) : inner ℝ (cov W x v) (W x) = 0 := by
  have hm := hmet W W hW hW x v
  rw [mvfderiv_eq_zero_of_eventually_const he] at hm
  rw [real_inner_comm (cov W x v) (W x)] at hm
  simp only [zero_apply] at hm
  linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Curvature applied to a locally constant-length field is perpendicular to that field. -/
theorem inner_curv_self_eq_zero_of_const_inner
    {X Y W : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hW : ContMDiff I I.tangent ∞ (T% W)) {x : M} {c : ℝ}
    (he : (fun y ↦ inner ℝ (W y) (W y)) =ᶠ[𝓝 x] fun _ ↦ c) :
    inner ℝ (curv cov X Y W x) (W x) = 0 := by
  have hzero (A : ∀ y : M, TangentSpace I y) :
      (fun y ↦ inner ℝ (cov W y (A y)) (W y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    exact inner_cov_self_eq_zero_of_const_inner cov hmet hW hy (A y)
  have h₁ := hmet (fun y ↦ cov W y (Y y)) W (contMDiff_cov_apply cov hY hW) hW x (X x)
  have h₂ := hmet (fun y ↦ cov W y (X y)) W (contMDiff_cov_apply cov hX hW) hW x (Y x)
  rw [mvfderiv_eq_zero_of_eventually_const (hzero Y)] at h₁
  rw [mvfderiv_eq_zero_of_eventually_const (hzero X)] at h₂
  have h₃ := inner_cov_self_eq_zero_of_const_inner cov hmet hW he (mlieBracket I X Y x)
  simp only [zero_apply] at h₁ h₂
  rw [real_inner_comm (cov W x (X x)) (cov W x (Y x))] at h₁
  unfold curv
  rw [inner_sub_left, inner_sub_left, h₃]
  linarith

/-- Curvature of a metric-compatible torsion-free connection is perpendicular to its last input. -/
theorem inner_curv_self_eq_zero (htor : cov.torsion = 0)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    inner ℝ (curv cov X Y Z x) (Z x) = 0 := by
  by_cases hz : Z x = 0
  · simp [hz]
  obtain ⟨W, hW, heW, hnorm⟩ := exists_smooth_field_const_inner_self hZ hz
  rw [curv_congr_third cov htor hX hY hZ hW heW.symm, ← heW]
  exact inner_curv_self_eq_zero_of_const_inner cov hmet hX hY hW hnorm

/-- Skew-symmetry in the last two inputs of the metric curvature tensor. -/
theorem inner_curv_skew_last (htor : cov.torsion = 0)
    {X Y Z W : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hW : ContMDiff I I.tangent ∞ (T% W)) (x : M) :
    inner ℝ (curv cov X Y Z x) (W x) = -inner ℝ (curv cov X Y W x) (Z x) := by
  have h := inner_curv_self_eq_zero cov hmet htor hX hY (hZ.add_section hW) x
  rw [curv_add_third cov htor hX hY hZ hW] at h
  simp only [Pi.add_apply, inner_add_left, inner_add_right] at h
  rw [inner_curv_self_eq_zero cov hmet htor hX hY hZ,
    inner_curv_self_eq_zero cov hmet htor hX hY hW] at h
  linarith

/-- Interchanging the two pairs leaves the metric curvature tensor unchanged. -/
theorem inner_curv_pair_symmetry (htor : cov.torsion = 0)
    {X Y Z W : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z))
    (hW : ContMDiff I I.tangent ∞ (T% W)) (x : M) :
    inner ℝ (curv cov X Y Z x) (W x) = inner ℝ (curv cov Z W X x) (Y x) := by
  let S := {A : ∀ y : M, TangentSpace I y // ContMDiff I I.tangent ∞ (T% A)}
  let R (A B C D : S) := inner ℝ (curv cov A.1 B.1 C.1 x) (D.1 x)
  have hs₁ (A B C D : S) : R A B C D = -R B A C D := by
    dsimp only [R]
    rw [curv_swap cov A.1 B.1, inner_neg_left]
  have hs₂ (A B C D : S) : R A B C D = -R A B D C :=
    inner_curv_skew_last cov hmet htor A.2 B.2 C.2 D.2 x
  have hb (A B C D : S) : R A B C D + R B C A D + R C A B D = 0 := by
    have h := congrArg (fun v : TangentSpace I x ↦ inner ℝ v (D.1 x))
      (curv_first_bianchi cov htor A.2 B.2 C.2 x)
    simpa only [inner_add_left, inner_zero_left] using h
  exact curvature_pair_symmetry R hs₁ hs₂ hb ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩

end MetricCurvature

end Submission.Obl.constant_curvature_sphere
