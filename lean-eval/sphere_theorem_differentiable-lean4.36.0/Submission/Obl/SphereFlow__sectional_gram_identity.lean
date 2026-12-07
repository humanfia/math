import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__quarter_pinched_pic2
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.sectional_gram_identity`

Orthonormal sectional curvature `κ x` gives the Gram-determinant numerator identity
`⟨R(X,Y)Y, X⟩ = κ x * (⟨X,X⟩⟨Y,Y⟩ - ⟨X,Y⟩²)` at every point, for all smooth fields.

No tensoriality is needed. At a point `x` with `X x ≠ 0` put `a = ⟨X,Y⟩/⟨X,X⟩` (a real
constant) and `W = Y - a • X`, a smooth field orthogonal to `X` at `x`. Constant-coefficient
multilinearity and the curvature symmetries of the accepted o006 module give
`⟨R(X,Y)Y,X⟩ = ⟨R(X,W)W,X⟩`. If `W x = 0` this vanishes by pair symmetry; otherwise rescaling
`X` and `W` by constants gives an orthonormal pair of smooth fields at `x`, where the
hypothesis applies. If `X x = 0` both sides vanish.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__sectional_gram_identity

open Submission.Obl.SphereFlow__quarter_pinched_pic2

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For an algebraic curvature form `R` and a positive semidefinite symmetric form `q` whose
null vectors are killed by `R`, the value `k` of `R` on `q`-orthonormal pairs gives the
Gram-determinant identity at every `u` with `q u u ≠ 0`. -/
lemma gram_of_orthonormal
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ u v w z, R u v w z = -R v u w z)
    (hlast : ∀ u v w z, R u v w z = -R u v z w)
    (hcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, q u v = q v u) (hpos : ∀ u, 0 ≤ q u u)
    (hdeg : ∀ w, q w w = 0 → ∀ a b c, R a b c w = 0)
    (k : ℝ) (hsec : ∀ u v, q u u = 1 → q v v = 1 → q u v = 0 → R u v v u = k)
    (u v : V) (hu : q u u ≠ 0) :
    R u v v u = k * (q u u * q v v - q u v ^ 2) := by
  have hu' : 0 < q u u := lt_of_le_of_ne (hpos u) (Ne.symm hu)
  obtain ⟨a, hau⟩ : ∃ a : ℝ, a * q u u = q u v := ⟨q u v / q u u, by field_simp⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = v - a • u := ⟨_, rfl⟩
  have hv : v = w + a • u := by rw [hw]; abel
  have huw : q u w = 0 := by
    rw [hw, map_sub, map_smul, smul_eq_mul, hau, sub_self]
  have hgram : q u u * q v v - q u v ^ 2 = q u u * q w w := by
    have hvu : q v u = q u v := hsymm v u
    rw [hw]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hvu]
    linear_combination (q u v - a * q u u) * hau
  have h1 : ∀ c d, R u u c d = 0 := fun c d => by
    have := hfirst u u c d
    linarith
  have h2 : R u w u u = 0 := by
    have := hlast u w u u
    linarith
  have hR : R u v v u = R u w w u := by
    rw [hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1,
      h2]
    ring
  rw [hR, hgram]
  by_cases hw0 : q w w = 0
  · rw [pair_exchange R hfirst hlast hcyc u w w u, hdeg w hw0, hw0]
    ring
  · have hw' : 0 < q w w := lt_of_le_of_ne (hpos w) (Ne.symm hw0)
    obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = q u u :=
      ⟨Real.sqrt (q u u), Real.sqrt_pos.mpr hu', Real.sq_sqrt hu'.le⟩
    obtain ⟨t, ht0, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = q w w :=
      ⟨Real.sqrt (q w w), Real.sqrt_pos.mpr hw', Real.sq_sqrt hw'.le⟩
    have hk := hsec (s⁻¹ • u) (t⁻¹ • w)
      (by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← hs2]
        field_simp)
      (by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← ht2]
        field_simp)
      (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, huw, mul_zero])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
    rw [← hs2, ← ht2, ← hk]
    field_simp

end Algebra

/-- The frozen statement, proved inside the helper namespace so that the metric and
connection instances stay local to it. -/
theorem gram_identity : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x) → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ g hg cov κ hc htor hmet hsec X Y hX hY x
  by_cases hx0 : X x = 0
  · rw [hx0]
    simp
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let X' : Fields I M := ⟨X, hX⟩
  let Y' : Fields I M := ⟨Y, hY⟩
  have hX' : X' x ≠ 0 := hx0
  have key := gram_of_orthonormal (curvatureForm cov x) (curvatureForm_first cov x)
    (curvatureForm_last cov htor hmet X' x hX') (curvatureForm_cyclic cov htor x)
    (metricForm x)
    (fun U V => by simp only [metricForm_apply]; exact real_inner_comm _ _)
    (fun U => by simp only [metricForm_apply]; exact real_inner_self_nonneg)
    (fun W hW A B C => by
      simp only [metricForm_apply] at hW
      simp only [curvatureForm_apply, inner_self_eq_zero.mp hW, inner_zero_right])
    (κ x)
    (fun U V hU hV hUV => by
      have h := hsec U V U.contMDiff V.contMDiff x hU hV hUV
      rw [curvatureForm_apply, curvature_eq cov htor]
      exact h)
    X' Y'
    (by simp only [metricForm_apply]; exact fun h => hX' (inner_self_eq_zero.mp h))
  rw [curvatureForm_apply, curvature_eq cov htor] at key
  exact key

end Submission.Obl.SphereFlow__sectional_gram_identity

theorem Submission.SphereFlow.sectional_gram_identity : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x) → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) :=
  Submission.Obl.SphereFlow__sectional_gram_identity.gram_identity
