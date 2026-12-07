import Submission.Obl.SphereFlow__surface_rounding.Complex.FlatFrame
import Submission.Obl.SphereFlow__conformal_surface_rounding
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

/-!
# Flatness of a conformal metric

If `Δ₀ λ = K₀` on an open set `U` of a surface (written with the frame expressions of the frozen
statements), then the conformal metric `e^{2λ} g₀` (o025's `confMetric`) has vanishing curvature
on `U`, as tested by o025's conformal connection `confCov`. The argument is the pointwise version
of o025's `conformal_sectional` (with `k = 0`) followed by o002's algebraic fact that an algebraic
curvature tensor vanishing on orthonormal pairs vanishes.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__conformal_surface_rounding

section ZeroCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Vanishing sectional curvature at one point identifies the pointwise curvature form as zero. -/
theorem curvatureForm_eq_zero_at (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (x : M)
    (hK : ∀ (X Y : ∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = 0) :
    curvatureForm cov htor x = 0 := by
  let L := linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x v
  have heL (v : TangentSpace I x) : L v x = v := linearSmoothExtension_self x v
  apply curvature_eq_zero_of_orthonormal_zero
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d =
      -inner ℝ (curv cov (L b) (L a) (L c) x) d
    rw [curv_swap cov (L a) (L b), inner_neg_left]
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d =
      -inner ℝ (curv cov (L a) (L b) (L d) x) c
    simpa only [L, linearSmoothExtension_self] using
      inner_curv_skew_last cov hmet htor (hL a) (hL b) (hL c) (hL d) x
  · intro a b c d
    change inner ℝ (curv cov (L a) (L b) (L c) x) d +
      inner ℝ (curv cov (L b) (L c) (L a) x) d +
      inner ℝ (curv cov (L c) (L a) (L b) x) d = 0
    have h := congrArg (fun v : TangentSpace I x ↦ inner ℝ v d)
      (curv_first_bianchi cov htor (hL a) (hL b) (hL c) x)
    simpa only [inner_add_left, inner_zero_left] using h
  · intro a b ha hb hab
    change inner ℝ (curv cov (L a) (L b) (L b) x) a = 0
    have haa : inner ℝ (L a x) (L a x) = 1 := by simpa only [heL] using ha
    have hbb : inner ℝ (L b x) (L b x) = 1 := by simpa only [heL] using hb
    have habb : inner ℝ (L a x) (L b x) = 0 := by simpa only [heL] using hab
    simpa only [heL] using hK (L a) (L b) (hL a) (hL b) haa hbb habb

/-- Vanishing sectional curvature at one point gives vanishing curvature there. -/
theorem curv_eq_zero_at (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov) (x : M)
    (hK : ∀ (X Y : ∀ y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = 0)
    {X Y Z : ∀ y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
    curv cov X Y Z x = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [← curvatureForm_apply cov htor hX hY hZ x w, curvatureForm_eq_zero_at cov htor hmet x hK,
    inner_zero_left]
  rfl

end ZeroCurvature

section Conformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise version of o025's `conformal_sectional` with target curvature zero. -/
theorem conformal_sectional_zero_at [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    [hc' : CovariantDerivative.ContMDiffCovariantDerivative (confCov I cov u) ∞] (x : M)
    (hLx : ∀ (X Y : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X x) (X x) = (1 : ℝ) → inner ℝ (Y x) (Y x) = (1 : ℝ) →
      inner ℝ (X x) (Y x) = (0 : ℝ) →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x)))
        + (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))
        = inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hXX : (confMetric I u).inner x (X x) (X x) = 1)
    (hYY : (confMetric I u).inner x (Y x) (Y x) = 1)
    (hXY : (confMetric I u).inner x (X x) (Y x) = 0) :
    (confMetric I u).inner x (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x)
      (X x) = 0 := by
  rw [confMetric_inner] at hXX hYY hXY ⊢
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.exp (u x) := ⟨_, rfl⟩
  have hc0 : 0 < c := hcdef ▸ Real.exp_pos _
  have hc2 : Real.exp (2 * u x) = c * c := by
    rw [hcdef, ← Real.exp_add]
    ring_nf
  rw [hc2] at hXX hYY hXY ⊢
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : Π y : M, TangentSpace I y, X₀ = fun y => c • X y := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Π y : M, TangentSpace I y, Y₀ = fun y => c • Y y := ⟨_, rfl⟩
  have hX₀s : ContMDiff I I.tangent ∞ (T% X₀) := by
    rw [hX₀]
    exact hX.const_smul_section
  have hY₀s : ContMDiff I I.tangent ∞ (T% Y₀) := by
    rw [hY₀]
    exact hY.const_smul_section
  have hX₀x : X₀ x = c • X x := by rw [hX₀]
  have hY₀x : Y₀ x = c • Y x := by rw [hY₀]
  have h11 : inner ℝ (X₀ x) (X₀ x) = (1 : ℝ) := by
    rw [hX₀x, real_inner_smul_left, real_inner_smul_right, ← hXX]
    ring
  have h22 : inner ℝ (Y₀ x) (Y₀ x) = (1 : ℝ) := by
    rw [hY₀x, real_inner_smul_left, real_inner_smul_right, ← hYY]
    ring
  have h12 : inner ℝ (X₀ x) (Y₀ x) = (0 : ℝ) := by
    rw [hX₀x, hY₀x, real_inner_smul_left, real_inner_smul_right, ← hXY]
    ring
  have hcore := inner_curv_confCov cov htor hmet hu hX₀s hY₀s x h11 h22 h12
  have hpar := parseval_two hdim (X₀ x) (Y₀ x) (grad I u x) h11 h22 h12
  rw [inner_grad, inner_grad, inner_grad] at hpar
  have hliou := hLx X₀ Y₀ hX₀s hY₀s h11 h22 h12
  have hscale : LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X₀ Y₀ Y₀ x =
      (c * c * c) • LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x := by
    rw [hX₀, hY₀]
    exact curv_const_smul (confCov I cov u) (confCov_torsion cov u htor) hX hY c x
  have hL' : inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X₀ Y₀ Y₀ x) (X₀ x) =
      c * c * c * (c * inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u)
        X Y Y x) (X x)) := by
    rw [hscale, hX₀x, real_inner_smul_left, real_inner_smul_right]
  have h4 : c * c * (c * c * inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u)
      X Y Y x) (X x)) = 0 := by
    linear_combination hcore - hL' - hliou - hpar
  have hcc : c * c ≠ 0 := by positivity
  exact (mul_eq_zero.mp h4).resolve_left hcc

variable [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]

/-- If `Δ₀ u = K₀` on `U` (frame form), the conformal connection of `e^{2u} g₀` is flat on `U`. -/
theorem flatOn_confCov [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M}
    (hLU : ∀ x ∈ U, ∀ (X Y : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X x) (X x) = (1 : ℝ) → inner ℝ (Y x) (Y x) = (1 : ℝ) →
      inner ℝ (X x) (Y x) = (0 : ℝ) →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x)))
        + (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))
        = inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) :
    FlatOn (confCov I cov u) U := by
  let ghat := confMetric I u
  let covhat := confCov I cov u
  have hghat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (ghat.inner x)) :=
    confMetric_contMDiff (I := I) hu
  have htor' : covhat.torsion = 0 := confCov_torsion cov u htor
  have hmet' : @IsMetricCompatible E _ _ H _ I M _ _ _ ⟨ghat⟩ covhat :=
    confCov_compat cov hu hmet
  have hcov' : CovariantDerivative.ContMDiffCovariantDerivative covhat ∞ :=
    Submission.SphereFlow.connection_regularity ghat hghat covhat htor' hmet'
  have hzero : ∀ x ∈ U, ∀ (X Y : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) →
      ghat.inner x (X x) (X x) = 1 → ghat.inner x (Y x) (Y x) = 1 →
      ghat.inner x (X x) (Y x) = 0 →
      ghat.inner x (LeanEval.Geometry.SphereTheorem.curv covhat X Y Y x) (X x) = 0 := by
    intro x hx X Y hX hY hXX hYY hXY
    have := hcov'
    exact conformal_sectional_zero_at hdim cov htor hmet hu x
      (fun X Y hX hY h1 h2 h3 ↦ hLU x hx X Y hX hY h1 h2 h3) hX hY hXX hYY hXY
  change FlatOn covhat U
  clear_value ghat covhat
  intro X Y Z hX hY hZ x hx
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨ghat⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨ghat.inner, hghat, fun _ _ _ ↦ rfl⟩
  have := hcov'
  exact curv_eq_zero_at covhat htor' hmet' x
    (fun X Y hX hY h1 h2 h3 ↦ hzero x hx X Y hX hY h1 h2 h3) hX hY hZ

end Conformal

end Submission.Obl.SphereFlow__surface_rounding.Complex
