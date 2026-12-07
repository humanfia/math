import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Scalar
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Set Filter
open scoped Topology
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

variable {T B : ℝ}
  {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I (⊤ : ℕ∞) M] in
/-- Replacing a Ricci bound by its absolute value supplies a nonnegative bound. -/
lemma ricci_bound_abs
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ |B| * (g t).inner x v v := by
  intro t ht x v
  have hq : 0 ≤ (g t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((g t).pos x v hv).le
  exact (hb t ht x v).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hq)

/-- The metric equation in the classical-flow predicate, on a real finite interval. -/
lemma quadratic_hasDerivWithinAt (hF : Flow I M T g c R)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t := by
  have h := (hF.2 t ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩).2.2.2.2 x v
  have hdom : {u : ℝ | 0 ≤ u ∧ (u : WithTop ℝ) < (T : WithTop ℝ)} = Ico 0 T := by
    ext u
    simp only [mem_ofPred_eq, WithTop.coe_lt_coe, mem_Ico]
  rw [hdom] at h
  exact h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I (⊤ : ℕ∞) M] in
/-- Multiplying the Ricci quadratic bound by the coefficient in the metric equation. -/
lemma quadratic_deriv_bound
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace I x) :
    |-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ (2 * B) * (g t).inner x v v := by
  calc
    |-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)| =
        2 * |LinearMap.trace ℝ E (((R t x).flip v).flip v)| := by
      rw [abs_mul]
      norm_num
    _ ≤ 2 * (B * (g t).inner x v v) :=
      mul_le_mul_of_nonneg_left (hb t ht x v) (by norm_num)
    _ = (2 * B) * (g t).inner x v v := by ring

/-- Uniform Ricci bounds give exponential comparison between any two times before T. -/
lemma quadratic_comparison (hF : Flow I M T g c R)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
    (x : M) (v : TangentSpace I x) :
    Real.exp (-(2 * B * |t - s|)) * (g s).inner x v v ≤ (g t).inner x v v ∧
      (g t).inner x v v ≤ Real.exp (2 * B * |t - s|) * (g s).inner x v v := by
  by_cases hv : v = 0
  · subst v
    simp
  · have hp (u : ℝ) (_ : u ∈ Ico 0 T) : 0 < (g u).inner x v v := (g u).pos x v hv
    have hd (u : ℝ) (hu : u ∈ Ico 0 T) := quadratic_hasDerivWithinAt hF hu x v
    have hb' (u : ℝ) (hu : u ∈ Ico 0 T) := quadratic_deriv_bound hb hu x v
    exact ⟨exp_mul_le_of_relative_deriv_bound hp hd hb' hs ht,
      le_exp_mul_of_relative_deriv_bound hp hd hb' hs ht⟩

/-- The absolute speed of a squared tangent-vector length is bounded up to the finite endpoint. -/
lemma quadratic_speed_bound (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace I x) :
    |-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤
      (2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) := by
  by_cases hv : v = 0
  · subst v
    simpa only [map_zero, mul_zero] using quadratic_deriv_bound hb ht x 0
  · exact deriv_le_of_relative_deriv_bound hT (by positivity)
      (fun u _ => (g u).pos x v hv)
      (fun u hu => quadratic_hasDerivWithinAt hF hu x v)
      (fun u hu => quadratic_deriv_bound hb hu x v) ht

/-- A time-Lipschitz estimate for the metric quadratic form, uniform relative to g(0). -/
lemma quadratic_sub_bound (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
    (x : M) (v : TangentSpace I x) :
    |(g t).inner x v v - (g s).inner x v v| ≤
      (2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) * |t - s| := by
  have hd (u : ℝ) (hu : u ∈ Ico 0 T) := quadratic_hasDerivWithinAt hF hu x v
  have hb' (u : ℝ) (hu : u ∈ Ico 0 T) :
      ‖-2 * LinearMap.trace ℝ E (((R u x).flip v).flip v)‖ ≤
        (2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) := by
    simpa only [Real.norm_eq_abs] using quadratic_speed_bound hF hT hB hb hu x v
  simpa only [Real.norm_eq_abs] using
    (convex_Ico (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb' hs ht

/-- Every nonzero tangent vector has a positive limiting squared length at T. -/
lemma exists_pos_quadratic_limit (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 a) := by
  exact exists_pos_limit_of_relative_deriv_bound hT (by positivity)
    (fun u _ => (g u).pos x v hv)
    (fun u hu => quadratic_hasDerivWithinAt hF hu x v)
    (fun u hu => quadratic_deriv_bound hb hu x v)

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
