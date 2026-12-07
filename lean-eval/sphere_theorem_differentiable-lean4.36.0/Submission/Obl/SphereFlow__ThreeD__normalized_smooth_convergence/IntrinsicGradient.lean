import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.SpatialOscillation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.PowerComparison
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bridge

/-!
# From an intrinsic gradient estimate to spatial oscillation

A gradient estimate relative to a fixed continuous Riemannian metric gives a
coordinate gradient bound on a fixed neighbourhood of each chart centre. The
compact connected finite-cover argument then bounds global oscillation. For a
Ricci flow with qualitative Type I roundness, the reference metric can be fixed
at a late time with an arbitrarily small loss in the extinction power.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section FixedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {J : Type*}

/-- Express a scalar differential in the fixed coordinate frame. -/
lemma scalar_fderiv_chart_eq (f : M → ℝ)
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) (u : E) :
    fderiv ℝ (fun y => f ((extChartAt I x).symm y)) z u =
      mvfderiv I f ((extChartAt I x).symm z)
        (frameMap I x ((extChartAt I x).symm z) u) := by
  have hy : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa using (extChartAt I x).map_target hz
  have hc : ContDiffOn ℝ ∞ (fun y => f ((extChartAt I x).symm y))
      (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.mp
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have he : f =ᶠ[𝓝 ((extChartAt I x).symm z)]
      (fun y => f ((extChartAt I x).symm y)) ∘ extChartAt I x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds ((extChartAt I x).map_target hz)]
      with y hy
    simp only [Function.comp_apply, (extChartAt I x).left_inv hy]
  have h := crl_mvfderiv_frame hy
    (by
      rw [(extChartAt I x).right_inv hz]
      exact (hc.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)).differentiableAt
        (by simp)) he u
  simpa only [(extChartAt I x).right_inv hz] using h.symm

/-- A squared intrinsic gradient bound in a fixed metric gives coordinate
operator-norm bounds, with a neighbourhood independent of the parameter. -/
theorem chart_gradient_bound_of_fixed_metric
    (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hG : ∀ x : M, ∀ u : E,
      ContinuousAt (fun z => coordMetric1 G x z u u) (extChartAt I x x))
    (f : J → M → ℝ) (w : J → ℝ) (D : Set J)
    (hf : ∀ t ∈ D, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (f t))
    (hw : ∀ t ∈ D, 0 ≤ w t)
    (hgrad : ∀ t ∈ D, ∀ x (v : TangentSpace I x),
      (mvfderiv I (f t) x v) ^ 2 ≤ (w t) ^ 2 * G.inner x v v) :
    ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ D, ∀ z ∈ U,
        ‖fderiv ℝ (fun y => f t ((extChartAt I x).symm y)) z‖ ≤ C * w t := by
  classical
  let b := Module.finBasis ℝ E
  obtain ⟨A, hA, hAop⟩ := b.exists_opNorm_le (F := ℝ)
  intro x
  let B : ℝ := 1 + ∑ i, |coordMetric1 G x (extChartAt I x x) (b i) (b i)|
  have hB : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBi (i : Fin (Module.finrank ℝ E)) :
      coordMetric1 G x (extChartAt I x x) (b i) (b i) < B := by
    have hsum := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) =>
        abs_nonneg (coordMetric1 G x (extChartAt I x x) (b j) (b j)))
      (Finset.mem_univ i)
    have := le_abs_self (coordMetric1 G x (extChartAt I x x) (b i) (b i))
    dsimp only [B]
    linarith
  have hloc : ∀ᶠ z in 𝓝 (extChartAt I x x),
      ∀ i, coordMetric1 G x z (b i) (b i) < B := by
    rw [eventually_all]
    intro i
    exact (hG x (b i)).eventually_lt_const (hBi i)
  let U := (extChartAt I x).target ∩
    {z | ∀ i, coordMetric1 G x z (b i) (b i) < B}
  have hU : U ∈ 𝓝 (extChartAt I x x) :=
    inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)) hloc
  refine ⟨U, hU, A * B, mul_nonneg hA.le (by linarith), ?_⟩
  intro t ht z hz
  have hwB : 0 ≤ B * w t := mul_nonneg (by linarith) (hw t ht)
  have hbnd : ∀ i, ‖fderiv ℝ (fun y => f t ((extChartAt I x).symm y)) z (b i)‖ ≤ B * w t := by
    intro i
    rw [scalar_fderiv_chart_eq (f t) (hf t ht) x hz.1, Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hwB).mp
    rw [sq_abs]
    have hg := hgrad t ht ((extChartAt I x).symm z)
      (frameMap I x ((extChartAt I x).symm z) (b i))
    change _ ≤ (w t) ^ 2 * coordMetric1 G x z (b i) (b i) at hg
    have hle := mul_le_mul_of_nonneg_left (hz.2 i).le (sq_nonneg (w t))
    have hBB : B ≤ B ^ 2 := by nlinarith
    have hle' := mul_le_mul_of_nonneg_left hBB (sq_nonneg (w t))
    nlinarith
  have h := hAop hwB hbnd
  simpa only [mul_assoc] using h

/-- Compactness and connectedness promote an intrinsic gradient modulus to a
uniform global oscillation modulus. -/
theorem global_oscillation_of_fixed_metric_gradient
    [PreconnectedSpace M] [CompactSpace M]
    (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hG : ∀ x : M, ∀ u : E,
      ContinuousAt (fun z => coordMetric1 G x z u u) (extChartAt I x x))
    (f : J → M → ℝ) (w : J → ℝ) (D : Set J)
    (hf : ∀ t ∈ D, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (f t))
    (hw : ∀ t ∈ D, 0 ≤ w t)
    (hgrad : ∀ t ∈ D, ∀ x (v : TangentSpace I x),
      (mvfderiv I (f t) x v) ^ 2 ≤ (w t) ^ 2 * G.inner x v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ D, ∀ x y, |f t x - f t y| ≤ C * w t :=
  exists_global_oscillation_constant_of_chart_derivatives f w D hf hw
    (chart_gradient_bound_of_fixed_metric G hG f w D hf hw hgrad)

end FixedMetric

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

omit [T2Space M] in
/-- The coordinate coefficients of any time slice are continuous at chart centres. -/
lemma coordMetric_slice_continuousAt
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    {a : ℝ} (ha : a ∈ Ico 0 T) (x : M) (u : E) :
    ContinuousAt (fun z => coordMetric1 (g a) x z u u) (extChartAt I x x) := by
  have hc : ContDiffOn ℝ ∞ (fun z => coordMetric1 (g a) x z u u)
      (extChartAt I x).target :=
    (coordMetric_contDiffOn g (Ico 0 T) hsm x u u).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ha, hz⟩)
  exact (hc.contDiffAt ((isOpen_extChartAt_target x).mem_nhds
    (mem_extChartAt_target x))).continuousAt

/-- Remove the normalization factors from a power comparison of metrics. -/
lemma metric_upper_of_normalized_power
    {T a t p q qa : ℝ} (ha : a < T) (ht : t < T)
    (h : (4 * (T - t))⁻¹ * q ≤
      (T - t) ^ (-p) * (T - a) ^ p * ((4 * (T - a))⁻¹ * qa)) :
    q ≤ (T - a) ^ (p - 1) * (T - t) ^ (1 - p) * qa := by
  have hr : 0 < T - t := sub_pos.mpr ht
  have hd : 0 < T - a := sub_pos.mpr ha
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * (T - t) by positivity)
  have hleft : (4 * (T - t)) * ((4 * (T - t))⁻¹ * q) = q := by
    field_simp
  rw [hleft] at hmul
  have hrpow : (T - t) ^ (1 - p) = (T - t) * (T - t) ^ (-p) := by
    rw [show (1 : ℝ) - p = 1 + (-p) by ring, Real.rpow_add hr, Real.rpow_one]
  rw [Real.rpow_sub_one hd.ne', hrpow]
  convert hmul using 1
  field_simp

/-- An intrinsic scalar-gradient power estimate, together with the qualitative
roundness metric comparison, gives a positive-power global oscillation rate.
The loss in the exponent is explicit: `β` for the squared gradient gives `β/4`
for oscillation. -/
theorem scalar_oscillation_of_intrinsic_gradient
    [PreconnectedSpace M] [CompactSpace M]
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v))
    (S : ℝ → M → ℝ)
    (hS : ∀ t ∈ Ico 0 T, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (S t))
    {a₀ B β : ℝ} (ha₀ : a₀ ∈ Ico 0 T) (hB : 0 ≤ B) (hβ : 0 < β)
    (hgrad : ∀ t ∈ Ico a₀ T, ∀ x (v : TangentSpace I x),
      (mvfderiv I (S t) x v) ^ 2 ≤ B * (T - t) ^ (β - 3) * (g t).inner x v v) :
    ∃ a ∈ Ico 0 T, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ico a T, ∀ x y, |S t x - S t y| ≤ C * (T - t) ^ (β / 4 - 1) := by
  obtain ⟨a₁, ha₁, hcomp⟩ := normalized_metric_power_comparison T g R hdim hflow hsec
    (β / 2) (by positivity)
  let a := max a₀ a₁
  have ha : a ∈ Ico 0 T :=
    ⟨ha₀.1.trans (le_max_left _ _), max_lt ha₀.2 ha₁.2⟩
  let A := (T - a₁) ^ (β / 2 - 1)
  have hA : 0 ≤ A := Real.rpow_nonneg (sub_pos.mpr ha₁.2).le _
  let K := B * A + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKK : B * A ≤ K ^ 2 := by
    have hBA := mul_nonneg hB hA
    dsimp [K]
    nlinarith
  let w : ℝ → ℝ := fun t => K * (T - t) ^ (β / 4 - 1)
  have hw (t : ℝ) (ht : t ∈ Ico a T) : 0 ≤ w t := by
    dsimp [w]
    exact mul_nonneg hK (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  have hfixed : ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
      (mvfderiv I (S t) x v) ^ 2 ≤ (w t) ^ 2 * (g a₁).inner x v v := by
    intro t ht x v
    have ht₀ : t ∈ Ico a₀ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht₁ : t ∈ Ico a₁ T := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    have hr : 0 < T - t := sub_pos.mpr ht.2
    have hup := metric_upper_of_normalized_power ha₁.2 ht.2 (hcomp t ht₁ x v).2
    have hg := hgrad t ht₀ x v
    have hG : 0 ≤ (g a₁).inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((g a₁).pos x v hv).le
    have he : (T - t) ^ (β - 3) * (T - t) ^ (1 - β / 2) =
        ((T - t) ^ (β / 4 - 1)) ^ 2 := by
      rw [← Real.rpow_add hr, ← Real.rpow_natCast ((T - t) ^ (β / 4 - 1)) 2,
        ← Real.rpow_mul hr.le]
      congr 1
      norm_num
      ring
    calc
      _ ≤ B * (T - t) ^ (β - 3) * (g t).inner x v v := hg
      _ ≤ B * (T - t) ^ (β - 3) *
          (A * (T - t) ^ (1 - β / 2) * (g a₁).inner x v v) := by
        exact mul_le_mul_of_nonneg_left hup
          (mul_nonneg hB (Real.rpow_nonneg hr.le _))
      _ = B * A * ((T - t) ^ (β / 4 - 1)) ^ 2 * (g a₁).inner x v v := by
        calc
          _ = B * A * ((T - t) ^ (β - 3) * (T - t) ^ (1 - β / 2)) *
              (g a₁).inner x v v := by ring
          _ = _ := by rw [he]
      _ ≤ K ^ 2 * ((T - t) ^ (β / 4 - 1)) ^ 2 * (g a₁).inner x v v := by
        gcongr
      _ = (w t) ^ 2 * (g a₁).inner x v v := by dsimp [w]; ring
  obtain ⟨C, hC, hosc⟩ := global_oscillation_of_fixed_metric_gradient (g a₁)
    (coordMetric_slice_continuousAt T g hsm ha₁) S w (Ico a T)
    (fun t ht => hS t ⟨ha.1.trans ht.1, ht.2⟩) hw hfixed
  refine ⟨a, ha, C * K, mul_nonneg hC hK, ?_⟩
  intro t ht x y
  simpa only [w, mul_assoc] using hosc t ht x y

end Flow

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
