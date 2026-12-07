import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.ProductTensor
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra

/-!
# Pointwise size of the round defect

If every sectional curvature at `x` is `ε`-close to `κ`, Berger polarization (accepted o077)
bounds the curvature form minus `κ` times the round form by `8 ε` on unit vectors. In the
round defect `Rm ⊗ I - I ⊗ Rm` the number `κ` cancels, so it is at most `32 ε` on unit
vectors.
-/

open Bundle Function
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.constant_curvature_sphere
open LeanEval.Geometry.SphereTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

lemma curvatureForm_swap_first (htor : cov.torsion = 0) (x : M)
    (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x b a c d := by
  let L := linearSmoothExtension (I := I) x
  change inner ℝ (curv cov (L a) (L b) (L c) x) d =
    -inner ℝ (curv cov (L b) (L a) (L c) x) d
  rw [curv_swap cov (L a) (L b), inner_neg_left]

lemma curvatureForm_cyclic' (htor : cov.torsion = 0) (x : M)
    (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d + curvatureForm cov htor x b c a d +
      curvatureForm cov htor x c a b d = 0 := by
  let L := linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x v
  change inner ℝ (curv cov (L a) (L b) (L c) x) d +
    inner ℝ (curv cov (L b) (L c) (L a) x) d +
    inner ℝ (curv cov (L c) (L a) (L b) x) d = 0
  have h := congrArg (fun v : TangentSpace I x ↦ inner ℝ v d)
    (curv_first_bianchi cov htor (hL a) (hL b) (hL c) x)
  simpa only [inner_add_left, inner_zero_left] using h

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma curvatureForm_swap_last (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) (x : M) (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x a b d c := by
  let L := linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) := contMDiff_linearSmoothExtension (I := I) x v
  change inner ℝ (curv cov (L a) (L b) (L c) x) d =
    -inner ℝ (curv cov (L a) (L b) (L d) x) c
  simpa only [L, linearSmoothExtension_self] using
    inner_curv_skew_last cov hmet htor (hL a) (hL b) (hL c) (hL d) x

set_option maxSynthPendingDepth 4 in
/-- Sectional closeness to `κ` controls a whole algebraic curvature form. -/
lemma form_sub_round_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (κ ε : ℝ) (hε : 0 ≤ ε)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ ε)
    (a b c d : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    |R a b c d - κ * roundCurvatureForm a b c d| ≤ 8 * ε := by
  let D := R - κ • (roundCurvatureForm (V := V))
  have hD (a b c d : V) : D a b c d = R a b c d - κ * roundCurvatureForm a b c d := rfl
  have hfirst' (a b c d : V) : D a b c d = -D b a c d := by
    rw [hD, hD, hfirst a b c d, roundCurvatureForm_apply, roundCurvatureForm_apply]
    ring
  have hlast' (a b c d : V) : D a b c d = -D a b d c := by
    rw [hD, hD, hlast a b c d, roundCurvatureForm_apply, roundCurvatureForm_apply]
    ring
  have hcyc' (a b c d : V) : D a b c d + D b c a d + D c a b d = 0 := by
    rw [hD, hD, hD]
    have h := hcyc a b c d
    simp only [roundCurvatureForm_apply]
    rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b] at *
    linarith
  have hsec' : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |D a b b a| ≤ ε := by
    intro a b ha hb hab
    rw [hD, roundCurvatureForm_apply, hb, ha, hab]
    simpa using hsec a b ha hb hab
  simpa only [hD] using
    Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.unit_curvature_bound D
      hfirst' hlast' hcyc' ε hε hsec' a b c d ha hb hc hd

/-- Sectional closeness to `κ` controls the whole curvature form. -/
lemma curvatureForm_sub_round_bound (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) (x : M) (κ ε : ℝ) (hε : 0 ≤ ε)
    (hsec : ∀ a b : TangentSpace I x, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |curvatureForm cov htor x a b b a - κ| ≤ ε)
    (a b c d : TangentSpace I x) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    |curvatureForm cov htor x a b c d - κ * roundCurvatureForm a b c d| ≤ 8 * ε :=
  form_sub_round_bound (curvatureForm cov htor x) (curvatureForm_swap_first cov htor x)
    (curvatureForm_swap_last cov htor hmet x) (curvatureForm_cyclic' cov htor x) κ ε hε hsec
    a b c d ha hb hc hd

lemma abs_roundCurvatureForm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c d : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    |inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d| ≤ 2 := by
  have h1 (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |inner ℝ u v| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have hbc := h1 b c hb hc
  have had := h1 a d ha hd
  have hac := h1 a c ha hc
  have hbd := h1 b d hb hd
  calc
    _ ≤ |inner ℝ b c * inner ℝ a d| + |inner ℝ a c * inner ℝ b d| := abs_sub _ _
    _ = |inner ℝ b c| * |inner ℝ a d| + |inner ℝ a c| * |inner ℝ b d| := by
      rw [abs_mul, abs_mul]
    _ ≤ 1 * 1 + 1 * 1 := by
      gcongr
    _ = 2 := by norm_num

lemma norm_eq_one_of_inner {x : M} {v : TangentSpace I x} (hv : inner ℝ v v = 1) :
    ‖v‖ = 1 := by
  have h := real_inner_self_eq_norm_sq v
  rw [hv] at h
  have hn := norm_nonneg v
  nlinarith

lemma curvatureTensor_eq_form (htor : cov.torsion = 0) (X : Fin 4 → Fields I M) (x : M) :
    curvatureTensor cov htor X x =
      curvatureForm cov htor x (X 0 x) (X 1 x) (X 2 x) (X 3 x) :=
  rm_pointwise cov htor (X 0) (X 1) (X 2) (X 3) x

lemma unitRoundTensor_eq_form (X : Fin 4 → Fields I M) (x : M) :
    unitRoundTensor (I := I) X x = roundCurvatureForm (X 0 x) (X 1 x) (X 2 x) (X 3 x) := by
  rw [unitRoundTensor_apply, roundCurvatureForm_apply]
  ring

lemma abs_unitRoundTensor_le (X : Fin 4 → Fields I M) (x : M)
    (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) : |unitRoundTensor (I := I) X x| ≤ 2 := by
  rw [unitRoundTensor_eq_form, roundCurvatureForm_apply]
  exact abs_roundCurvatureForm_le _ _ _ _ (norm_eq_one_of_inner (hX 0))
    (norm_eq_one_of_inner (hX 1)) (norm_eq_one_of_inner (hX 2)) (norm_eq_one_of_inner (hX 3))

/-- At a point where the curvature form is `8 ε`-close to `κ` times the round form, the
round defect is at most `32 ε` on unit vectors. -/
lemma abs_roundDefect_le (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (x : M) (κ ε : ℝ) (hε : 0 ≤ ε)
    (hsec : ∀ a b : TangentSpace I x, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |curvatureForm cov htor x a b b a - κ| ≤ ε)
    (X : Fin (4 + 4) → Fields I M) (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) :
    |roundDefect cov htor X x| ≤ 32 * ε := by
  set XL : Fin 4 → Fields I M := fun i => X (Fin.castAdd 4 i)
  set XR : Fin 4 → Fields I M := fun j => X (Fin.natAdd 4 j)
  have hL : ∀ i, inner ℝ (XL i x) (XL i x) = 1 := fun i => hX _
  have hR : ∀ i, inner ℝ (XR i x) (XR i x) = 1 := fun i => hX _
  have hdef (Y : Fin 4 → Fields I M) (hY : ∀ i, inner ℝ (Y i x) (Y i x) = 1) :
      |curvatureTensor cov htor Y x - κ * unitRoundTensor Y x| ≤ 8 * ε := by
    rw [curvatureTensor_eq_form, unitRoundTensor_eq_form]
    exact curvatureForm_sub_round_bound cov htor hmet x κ ε hε hsec _ _ _ _
      (norm_eq_one_of_inner (hY 0)) (norm_eq_one_of_inner (hY 1))
      (norm_eq_one_of_inner (hY 2)) (norm_eq_one_of_inner (hY 3))
  have h1 := hdef XL hL
  have h2 := hdef XR hR
  have h3 := abs_unitRoundTensor_le XL x hL
  have h4 := abs_unitRoundTensor_le XR x hR
  rw [roundDefect_apply]
  have hid : curvatureTensor cov htor XL x * unitRoundTensor XR x -
      unitRoundTensor XL x * curvatureTensor cov htor XR x =
      (curvatureTensor cov htor XL x - κ * unitRoundTensor XL x) * unitRoundTensor XR x -
        unitRoundTensor XL x * (curvatureTensor cov htor XR x - κ * unitRoundTensor XR x) := by
    ring
  rw [hid]
  calc
    _ ≤ |(curvatureTensor cov htor XL x - κ * unitRoundTensor XL x) * unitRoundTensor XR x| +
        |unitRoundTensor XL x * (curvatureTensor cov htor XR x - κ * unitRoundTensor XR x)| :=
      abs_sub _ _
    _ = |curvatureTensor cov htor XL x - κ * unitRoundTensor XL x| * |unitRoundTensor XR x| +
        |unitRoundTensor XL x| * |curvatureTensor cov htor XR x - κ * unitRoundTensor XR x| := by
      rw [abs_mul, abs_mul]
    _ ≤ (8 * ε) * 2 + 2 * (8 * ε) := by
      gcongr
    _ = 32 * ε := by ring

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
