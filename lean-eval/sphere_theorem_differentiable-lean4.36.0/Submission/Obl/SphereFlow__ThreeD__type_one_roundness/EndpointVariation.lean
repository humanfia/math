import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate variation with endpoint corrections. Corrections of order two
in the variation parameter preserve the prescribed variation field. -/
noncomputable def endpointVariation (a b : ℝ) (y J A B : ℝ → F) (u t : ℝ) : F :=
  y t + u • J t + (1 - (t - a) / (b - a)) • A u + ((t - a) / (b - a)) • B u

/-- Its velocity with respect to the curve parameter. -/
noncomputable def endpointVelocity (a b : ℝ) (T W A B : ℝ → F) (u t : ℝ) : F :=
  T t + u • W t + (b - a)⁻¹ • (B u - A u)

theorem endpointVariation_left {a b : ℝ} (y J A B : ℝ → F) (u : ℝ) :
    endpointVariation a b y J A B u a = y a + u • J a + A u := by
  simp [endpointVariation]

theorem endpointVariation_right {a b : ℝ} (hab : a < b) (y J A B : ℝ → F) (u : ℝ) :
    endpointVariation a b y J A B u b = y b + u • J b + B u := by
  simp [endpointVariation, (sub_pos.mpr hab).ne']

theorem endpointVariation_zero {a b : ℝ} (y J A B : ℝ → F)
    (hA : A 0 = 0) (hB : B 0 = 0) (t : ℝ) :
    endpointVariation a b y J A B 0 t = y t := by
  simp [endpointVariation, hA, hB]

theorem hasDerivAt_endpointVariation_parameter
    {a b u t : ℝ} {y J A B : ℝ → F} {A' B' : F}
    (hA : HasDerivAt A A' u) (hB : HasDerivAt B B' u) :
    HasDerivAt (fun v => endpointVariation a b y J A B v t)
      (J t + (1 - (t - a) / (b - a)) • A' + ((t - a) / (b - a)) • B') u := by
  have h := ((((hasDerivAt_id u).smul_const (J t)).const_add (y t)).add
    (hA.const_smul (1 - (t - a) / (b - a)))).add (hB.const_smul ((t - a) / (b - a)))
  convert h using 1
  · funext r
    rfl
  · simp

theorem hasDerivAt_endpointVariation_time
    {a b u t : ℝ} {y J A B : ℝ → F} {T W : F}
    (hy : HasDerivAt y T t) (hJ : HasDerivAt J W t) :
    HasDerivAt (fun s => endpointVariation a b y J A B u s)
      (T + u • W + (b - a)⁻¹ • (B u - A u)) t := by
  have hr := ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h := ((hy.add (hJ.const_smul u)).add ((hr.const_sub 1).smul_const (A u))).add
    (hr.smul_const (B u))
  convert h using 1
  · funext s
    rfl
  · simp only [div_eq_mul_inv, one_mul]
    module

theorem hasDerivAt_endpointVelocity_parameter
    {a b u t : ℝ} {T W A B : ℝ → F} {A' B' : F}
    (hA : HasDerivAt A A' u) (hB : HasDerivAt B B' u) :
    HasDerivAt (fun v => endpointVelocity a b T W A B v t)
      (W t + (b - a)⁻¹ • (B' - A')) u := by
  have h := (((hasDerivAt_id u).smul_const (W t)).const_add (T t)).add
    ((hB.sub hA).const_smul (b - a)⁻¹)
  convert h using 1
  · funext r
    rfl
  · simp

/-- The second parameter derivative of the corrected position. -/
theorem hasDerivAt_deriv_endpointVariation_parameter
    {a b u t : ℝ} {y J A B A' B' : ℝ → F} {A'' B'' : F}
    (hA : ∀ᶠ r in 𝓝 u, HasDerivAt A (A' r) r)
    (hB : ∀ᶠ r in 𝓝 u, HasDerivAt B (B' r) r)
    (hA' : HasDerivAt A' A'' u) (hB' : HasDerivAt B' B'' u) :
    HasDerivAt (deriv (fun r => endpointVariation a b y J A B r t))
      ((1 - (t - a) / (b - a)) • A'' + ((t - a) / (b - a)) • B'') u := by
  have h := ((hA'.const_smul (1 - (t - a) / (b - a))).const_add (J t)).add
    (hB'.const_smul ((t - a) / (b - a)))
  apply h.congr_of_eventuallyEq
  filter_upwards [hA, hB] with r hrA hrB
  exact (hasDerivAt_endpointVariation_parameter hrA hrB).deriv

/-- The second parameter derivative of the corrected velocity. -/
theorem hasDerivAt_deriv_endpointVelocity_parameter
    {a b u t : ℝ} {T W A B A' B' : ℝ → F} {A'' B'' : F}
    (hA : ∀ᶠ r in 𝓝 u, HasDerivAt A (A' r) r)
    (hB : ∀ᶠ r in 𝓝 u, HasDerivAt B (B' r) r)
    (hA' : HasDerivAt A' A'' u) (hB' : HasDerivAt B' B'' u) :
    HasDerivAt (deriv (fun r => endpointVelocity a b T W A B r t))
      ((b - a)⁻¹ • (B'' - A'')) u := by
  have h := ((hB'.sub hA').const_smul (b - a)⁻¹).const_add (W t)
  apply h.congr_of_eventuallyEq
  filter_upwards [hA, hB] with r hrA hrB
  exact (hasDerivAt_endpointVelocity_parameter hrA hrB).deriv

/-- Time differentiation of the interpolated variation acceleration. -/
theorem hasDerivAt_endpointAcceleration_time (a b t : ℝ) (A B : F) :
    HasDerivAt (fun s : ℝ => (1 - (s - a) / (b - a)) • A + ((s - a) / (b - a)) • B)
      ((b - a)⁻¹ • (B - A)) t := by
  have hr := ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h := ((hr.const_sub 1).smul_const A).add (hr.smul_const B)
  convert h using 1
  · funext s
    rfl
  · simp only [div_eq_mul_inv, one_mul]
    module

/-- A variation continuous near the central compact curve stays in its chart
for a uniform, closed interval of small variation parameters. -/
theorem variation_stays_in_open_set
    {z : ℝ → ℝ → F} {U : Set F} {a b : ℝ} (hU : IsOpen U)
    (hz : ∀ t ∈ Icc a b, ContinuousAt (Function.uncurry z) (0, t))
    (hbase : ∀ t ∈ Icc a b, z 0 t ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, z u t ∈ U := by
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, z u t ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht => (hz t ht).tendsto.eventually (hU.mem_nhds (hbase t ht)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r / 2, by positivity, ?_⟩
  intro u hu t ht
  have hm : u ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have : |u| ≤ r / 2 := abs_le.mpr hu
    linarith
  exact hball hm t ht

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
