import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.Schur
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.Scalar
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.SpanningFrame

/-!
# Assembly of the quantitative Schur normalization

`main_core` is the frozen statement of o120 with an explicit metric `h` and connection `A`.
The normalized scalar curvature `p = S / (n (n - 1))` is `ε`-close to every pointwise roundness
center, so its sectional error is at most `2 ε`; `scalar_derivative_small` bounds its
differential; x0281's `conclusion_of_approximation` normalizes it at the curvature-one point.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open LeanEval.Geometry.SphereTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The second covariant derivative of curvature in the frozen statement, for the metric `h`. -/
noncomputable def frozenDDR (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V X Y Z W : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  plainDDR A U V X Y Z W x

/-- The normalized scalar trace is as close to a roundness center as the sectional
curvatures at the point. -/
lemma trace_center_bound [Nonempty M] (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hn : 2 ≤ Module.finrank ℝ E) (S : M → ℝ)
    (htrace : ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, SmoothField (e i)) → ∀ x : M,
      (∀ i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) →
      S x = ∑ i, ∑ j, h.inner x (curv A (e i) (e j) (e j) x) (e i x))
    (x : M) (κ ε : ℝ)
    (hround : ∀ X Y : (y : M) → TangentSpace I y,
      SmoothField X → SmoothField Y →
      h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (curv A X Y Y x) (X x) - κ| ≤ ε) :
    |S x / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)) - κ| ≤ ε := by
  classical
  obtain ⟨e, he, horth⟩ := exists_smooth_orthonormal_frame h x
  rw [htrace e he x horth]
  apply average_error _ hn _ κ ε
  · intro i
    simp [curv, VectorField.mlieBracket_self]
  · intro i j hij
    apply hround (e i) (e j) (he i) (he j)
    · simpa using horth i i
    · simpa using horth j j
    · simpa [hij] using horth i j

/-- The frozen statement of o120, for an explicit metric and connection. -/
theorem main_core (hn : 3 ≤ Module.finrank ℝ E) (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
      (A : CovariantDerivative I E (TangentSpace I : M → Type _)),
      (∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => h.inner x (X x) (Y x))) →
      A.torsion = 0 →
      @IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A →
      (∃ x : M, ∃ X Y : (x : M) → TangentSpace I x, SmoothField X ∧ SmoothField Y ∧
        h.inner x (X x) (X x) = 1 ∧ h.inner x (Y x) (Y x) = 1 ∧ h.inner x (X x) (Y x) = 0 ∧
        |h.inner x (curv A X Y Y x) (X x)| = 1) →
      (∀ U V X Y Z W : (x : M) → TangentSpace I x, SmoothField U → SmoothField V →
        SmoothField X → SmoothField Y → SmoothField Z → SmoothField W → ∀ x : M,
        h.inner x (U x) (U x) = 1 → h.inner x (V x) (V x) = 1 →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (Z x) (Z x) = 1 → h.inner x (W x) (W x) = 1 →
        |frozenDDR h A U V X Y Z W x| ≤ C) →
      (∀ x : M, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ X Y : (x : M) → TangentSpace I x,
        SmoothField X → SmoothField Y →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 →
        |h.inner x (curv A X Y Y x) (X x) - κ| ≤ ε) →
      ∃ c : ℝ, 0 < c ∧
        ∃ (hnew : RiemannianMetric (TangentSpace I : M → Type _)) (q : M → ℝ),
        (∀ (x : M) (v w : TangentSpace I x), hnew.inner x v w = c * h.inner x v w) ∧
        (∀ X Y : (x : M) → TangentSpace I x,
          SmoothField X → SmoothField Y →
          ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => hnew.inner x (X x) (Y x))) ∧
        A.torsion = 0 ∧
        @IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk hnew) A ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ (∃ x : M, q x = 1) ∧
        (∀ X Y : (x : M) → TangentSpace I x,
          SmoothField X → SmoothField Y → ∀ x : M,
          hnew.inner x (X x) (X x) = 1 → hnew.inner x (Y x) (Y x) = 1 →
          hnew.inner x (X x) (Y x) = 0 →
          |hnew.inner x (curv A X Y Y x) (X x) - q x| ≤ δ) ∧
        (∀ (x : M) (v : TangentSpace I x), hnew.inner x v v = 1 →
          |mvfderiv I q x v| ≤ δ) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set η : ℝ := δ / (3 * (n : ℝ) ^ 2) with hη_def
  have hη0 : 0 < η := by positivity
  obtain ⟨a, r, ha, hr, har⟩ := interpolation_parameters (4 * C) η (by positivity) hη0
  set ε : ℝ := min (a / 32) (min (δ / 4) (1 / 2)) with hε_def
  have hε0 : 0 < ε := by positivity
  have hεa : ε ≤ a / 32 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, ?_⟩
  intro h A hsm htor hmet hmax hddR hround
  have : Nonempty M := ⟨hmax.choose⟩
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    Submission.Obl.constant_curvature_sphere.smooth_tangentMetric_of_weak h hsm
  letI : A.ContMDiffCovariantDerivative ∞ :=
    Submission.Obl.SphereFlow__connection_regularity.contMDiffCovariantDerivative_of_leviCivita
      (Submission.Seed.SphereBridge.isLeviCivitaConnection A htor hmet)
  obtain ⟨κt, _, ⟨F⟩⟩ := exists_smoothSpanningFrame (I := I) (M := M)
  obtain ⟨S, hS, htrace⟩ := exists_smooth_scalar_trace h A hsm htor hmet
  -- the interpolation inequality at the chosen scales
  have hη : 4 * C / r + 2 * r * (32 * ε) ≤ η := by
    have h32 : 32 * ε ≤ a := by linarith
    have : 2 * r * (32 * ε) ≤ 2 * r * a := by
      apply mul_le_mul_of_nonneg_left h32
      positivity
    linarith
  -- the second derivative bound on smooth fields
  have hddA : ∀ (X : Fin (4 + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative A (covariantTensorDerivative A (curvatureTensor A htor))
        X x| ≤ C := by
    intro X x hX
    have hXeq : X = Fin.cons (X 0) (Fin.cons (X 1) ![X 2, X 3, X 4, X 5]) := by
      funext i
      fin_cases i <;> rfl
    rw [hXeq, ← plainDDR_eq A htor]
    exact hddR (X 0) (X 1) (X 2) (X 3) (X 5) (X 4) (X 0).contMDiff (X 1).contMDiff
      (X 2).contMDiff (X 3).contMDiff (X 5).contMDiff (X 4).contMDiff x
      (hX 0) (hX 1) (hX 2) (hX 3) (hX 5) (hX 4)
  -- pointwise roundness of the curvature form
  have hround' : ∀ x : M, ∃ k : ℝ, ∀ a b : TangentSpace I x, inner ℝ a a = 1 →
      inner ℝ b b = 1 → inner ℝ a b = 0 →
      |Submission.Obl.constant_curvature_sphere.curvatureForm A htor x a b b a - k| ≤ ε := by
    intro x
    obtain ⟨k, -, hk⟩ := hround x
    refine ⟨k, fun a b ha hb hab => ?_⟩
    let L := Submission.Obl.constant_curvature_sphere.linearSmoothExtension (I := I) x
    have hL (v : TangentSpace I x) :=
      Submission.Obl.constant_curvature_sphere.contMDiff_linearSmoothExtension (I := I) x v
    have heL (v : TangentSpace I x) : L v x = v :=
      Submission.Obl.constant_curvature_sphere.linearSmoothExtension_self x v
    change |inner ℝ (curv A (L a) (L b) (L b) x) a - k| ≤ ε
    have h1 := hk (L a) (L b) (hL a) (hL b)
      (by change inner ℝ (L a x) (L a x) = 1; rw [heL]; exact ha)
      (by change inner ℝ (L b x) (L b x) = 1; rw [heL]; exact hb)
      (by change inner ℝ (L a x) (L b x) = 0; rw [heL, heL]; exact hab)
    change |inner ℝ (curv A (L a) (L b) (L b) x) (L a x) - k| ≤ ε at h1
    rwa [heL] at h1
  -- the gradient of the scalar curvature
  have hgradS : ∀ (x : M) (v : TangentSpace I x), inner ℝ v v = 1 →
      |mvfderiv I S x v| ≤ (n : ℝ) ^ 2 * (3 * η) :=
    scalar_derivative_small A F htor hmet hn C ε r η hr hε0.le hη hddA hround' S
      htrace
  -- the normalized scalar curvature
  set d : ℝ := (n : ℝ) * ((n : ℝ) - 1) with hd_def
  have hd1 : 1 ≤ d := by nlinarith
  have hd0 : 0 < d := by linarith
  let p : M → ℝ := fun x => d⁻¹ * S x
  have hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p := contMDiff_const.mul hS
  have hpS (x : M) : p x = S x / d := by
    simp only [p]
    field_simp
  have hcenter : ∀ (x : M) (κ ε' : ℝ),
      (∀ X Y : (y : M) → TangentSpace I y,
        SmoothField X → SmoothField Y →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (X x) (Y x) = 0 →
        |h.inner x (curv A X Y Y x) (X x) - κ| ≤ ε') → |p x - κ| ≤ ε' := by
    intro x κ ε' hk
    rw [hpS]
    exact trace_center_bound h A (by omega) S htrace x κ ε' hk
  have hsec : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y → ∀ x : M,
      h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (curv A X Y Y x) (X x) - p x| ≤ 2 * ε := by
    intro X Y hX hY x hXX hYY hXY
    obtain ⟨κ, -, hk⟩ := hround x
    have h1 := hk X Y hX hY hXX hYY hXY
    have h2 := hcenter x κ ε hk
    calc
      _ = |(h.inner x (curv A X Y Y x) (X x) - κ) - (p x - κ)| := by ring_nf
      _ ≤ |h.inner x (curv A X Y Y x) (X x) - κ| + |p x - κ| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have hgrad : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I p x v| ≤ δ := by
    intro x v hv
    have hdp : mvfderiv I p x v = d⁻¹ * mvfderiv I S x v := by
      have hSd := (hS x).mdifferentiableAt (by simp)
      rw [show p = fun y => (fun _ => d⁻¹) y * S y from rfl,
        mvfderiv_fun_mul mdifferentiableAt_const hSd, mvfderiv_const]
      simp
    rw [hdp, abs_mul, abs_of_pos (inv_pos.mpr hd0)]
    have h1 := hgradS x v hv
    have h2 : (n : ℝ) ^ 2 * (3 * η) = δ := by
      rw [hη_def]
      field_simp
    have h3 : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
    calc
      d⁻¹ * |mvfderiv I S x v| ≤ 1 * |mvfderiv I S x v| :=
        mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ ≤ δ := by linarith
  exact conclusion_of_approximation h A hsm htor hmet ε (2 * ε) δ (by linarith)
    (by linarith) hmax hround p hp hsec hgrad

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
