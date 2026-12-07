import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Records
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Expanded
import Submission.Obl.SphereFlow__normalize_curvature

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The positive constant multiple of a metric. -/
noncomputable def scaledMetric (g : RiemannianMetric (TangentSpace I : M → Type _))
    (a : ℝ) (ha : 0 < a) : RiemannianMetric (TangentSpace I : M → Type _) :=
  Submission.Obl.SphereFlow__normalize_curvature.rescaleMetric g (fun _ => a) (fun _ => ha)

theorem scaledMetric_inner (g : RiemannianMetric (TangentSpace I : M → Type _))
    (a : ℝ) (ha : 0 < a) (x : M) (v w : TangentSpace I x) :
    (scaledMetric g a ha).inner x v w = a * g.inner x v w := rfl

theorem smooth_pairings_scale
    (g h : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothPairings g)
    (a : ℝ) (hscale : ∀ x v w, h.inner x v w = a * g.inner x v w) : SmoothPairings h := by
  intro X Y
  simp only [hscale]
  exact contMDiff_const.mul (hg X Y)

/-- A constant metric multiple has the same metric-compatible connection. -/
theorem compatible_scale
    (g h : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothPairings g)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) D)
    (a : ℝ) (hscale : ∀ x v w, h.inner x v w = a * g.inner x v w) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk h) D := by
  intro Y Z hY hZ x v
  change mvfderiv I (fun y => h.inner y (Y y) (Z y)) x v =
    h.inner x (D Y x v) (Z x) + h.inner x (Y x) (D Z x v)
  simp only [hscale]
  have hYZ : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y => g.inner y (Y y) (Z y)) x :=
    (hg ⟨Y, hY⟩ ⟨Z, hZ⟩).mdifferentiable (by simp) x
  rw [mvfderiv_fun_mul mdifferentiableAt_const hYZ, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hM := hmet Y Z hY hZ x v
  change mvfderiv I (fun y => g.inner y (Y y) (Z y)) x v =
    g.inner x (D Y x v) (Z x) + g.inner x (Y x) (D Z x v) at hM
  rw [hM]
  ring

variable (g : RiemannianMetric (TangentSpace I : M → Type _))
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [D.ContMDiffCovariantDerivative ∞] (htor : D.torsion = 0)

include htor

/-- Simultaneous constant field scaling has degree four in the lowered sectional expression. -/
theorem sectional_smul_fields (a : ℝ) (X Y : Fields I M) (x : M) :
    g.inner x (LeanEval.Geometry.SphereTheorem.curv D (a • X) (a • Y) (a • Y) x) ((a • X) x) =
      a ^ 4 * g.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x) := by
  erw [← curvature_eq D htor (a • X) (a • Y) (a • Y) x,
    ← curvature_eq D htor X Y Y x]
  simp only [curvature_smul_left, curvature_smul_middle, curvature_smul_right,
    ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Every sectional value rescales by the inverse metric factor, with an actual smooth pair. -/
theorem sectional_value_rescale
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (a : ℝ) (ha : 0 < a) (hscale : ∀ x v w, h.inner x v w = a * g.inner x v w)
    {r : ℝ} (hr : SectionalValue g D r) : SectionalValue h D (r / a) := by
  obtain ⟨x, X, Y, hX, hY, hXX, hYY, hXY, hr⟩ := hr
  let X' : Fields I M := ⟨X, hX⟩
  let Y' : Fields I M := ⟨Y, hY⟩
  let k := (Real.sqrt a)⁻¹
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hk : 0 < k := inv_pos.mpr hs
  have hk2 : a * k ^ 2 = 1 := by
    dsimp only [k]
    rw [inv_pow, hs2, mul_inv_cancel₀ ha.ne']
  refine ⟨x, k • X', k • Y', (k • X').contMDiff, (k • Y').contMDiff, ?_, ?_, ?_, ?_⟩
  · rw [hscale]
    change a * g.inner x (k • X x) (k • X x) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hXX]
    nlinarith [hk2]
  · rw [hscale]
    change a * g.inner x (k • Y x) (k • Y x) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hYY]
    nlinarith [hk2]
  · rw [hscale]
    change a * g.inner x (k • X x) (k • Y x) = 0
    simp only [map_smul, smul_apply, smul_eq_mul, hXY, mul_zero]
  · rw [hscale]
    erw [sectional_smul_fields g D htor k X' Y' x]
    rw [abs_mul, abs_of_pos ha, abs_mul, abs_of_nonneg (pow_nonneg hk.le 4)]
    change a * (k ^ 4 * |g.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x)|) = r / a
    rw [hr]
    apply (eq_div_iff ha.ne').mpr
    calc a * (k ^ 4 * r) * a = (a * k ^ 2) ^ 2 * r := by ring
      _ = r := by rw [hk2]; ring

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
