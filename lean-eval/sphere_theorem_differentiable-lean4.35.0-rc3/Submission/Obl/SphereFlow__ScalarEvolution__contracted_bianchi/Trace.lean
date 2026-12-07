import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.Frame

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

lemma scalar_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Scalars I M) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (ContMDiffMap.evalRingHom x) f s

lemma rm_congr (htor : cov.torsion = 0) (x : M)
    {U V W Z U' V' W' Z' : Fields I M}
    (hU : U x = U' x) (hV : V x = V' x) (hW : W x = W' x) (hZ : Z x = Z' x) :
    rm cov U V W Z x = rm cov U' V' W' Z' x := by
  simp only [rm_apply, curvatureForm_apply, curvature_eq cov htor]
  rw [hZ, Submission.Obl.constant_curvature_sphere.curv_congr cov htor
    U.contMDiff U'.contMDiff V.contMDiff V'.contMDiff W.contMDiff W'.contMDiff hU hV hW]

/-- The first and fourth curvature slots as a bilinear form on smooth fields. -/
noncomputable def outerForm (x : M) (B C : Fields I M) :
    Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun U := curvatureForm cov x U B C
  map_add' := by
    intro U V
    ext W
    simp only [map_add, LinearMap.add_apply]
  map_smul' := by
    intro c U
    ext W
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

noncomputable def ric {ι : Type*} [Fintype ι] (e : ι → Fields I M)
    (A B : Fields I M) : Scalars I M := ∑ k, rm cov (e k) A B (e k)

lemma ric_apply {ι : Type*} [Fintype ι] (e : ι → Fields I M)
    (A B : Fields I M) (x : M) :
    ric cov e A B x = ∑ k, rm cov (e k) A B (e k) x :=
  scalar_sum_apply _ _ x

/-- The Ricci trace as a bilinear form at the evaluation point. -/
noncomputable def ricForm {ι : Type*} [Fintype ι] (e : ι → Fields I M) (x : M) :
    Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun B := ric cov e A B x
      map_add' := by
        intro B C
        simp only [ric_apply, rm_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib,
          LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := by
        intro c B
        simp only [ric_apply, rm_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, LinearMap.coe_mk, AddHom.coe_mk] }
  map_add' := by
    intro A B
    ext C
    simp only [ric_apply, rm_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib,
          LinearMap.coe_mk, AddHom.coe_mk]
  map_smul' := by
    intro c A
    ext B
    simp only [ric_apply, rm_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum, LinearMap.coe_mk, AddHom.coe_mk]

lemma ric_congr (htor : cov.torsion = 0) {ι : Type*} [Fintype ι]
    (e : ι → Fields I M) (x : M) {U V U' V' : Fields I M}
    (hU : U x = U' x) (hV : V x = V' x) :
    ric cov e U V x = ric cov e U' V' x := by
  simp only [ric_apply]
  exact Finset.sum_congr rfl fun k _ => rm_congr cov htor x rfl hU hV rfl

/-- Covariant differentiation commutes with the Ricci contraction. -/
lemma trace_drm (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A B C : Fields I M) :
    ∑ k, drm cov A (e k) B C (e k) x =
      dir A (ric cov e B C) x - ric cov e (nabla cov A B) C x -
        ric cov e B (nabla cov A C) x := by
  have hc := frame_correction cov hmet e x he A (outerForm cov x B C)
    (fun U V U' V' hU hV => rm_congr cov htor x hU rfl rfl hV)
  change (∑ k, (rm cov (nabla cov A (e k)) B C (e k) x +
    rm cov (e k) B C (nabla cov A (e k)) x)) = 0 at hc
  have hx : (∑ k, drm cov A (e k) B C (e k) x) =
      dir A (ric cov e B C) x - ric cov e (nabla cov A B) C x -
        ric cov e B (nabla cov A C) x -
      ∑ k, (rm cov (nabla cov A (e k)) B C (e k) x +
        rm cov (e k) B C (nabla cov A (e k)) x) := by
    simp only [drm_eq cov hmet, ric, map_sum, scalar_sum_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hc, sub_zero] at hx
  exact hx

/-- The double trace of the covariant curvature derivative is the scalar differential. -/
lemma double_trace_drm (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (A : Fields I M) :
    ∑ i, ∑ k, drm cov A (e k) (e i) (e i) (e k) x =
      dir A (∑ i, ric cov e (e i) (e i)) x := by
  have hc := frame_correction cov hmet e x he A (ricForm cov e x)
    (fun U V U' V' hU hV => ric_congr cov htor e x hU hV)
  change (∑ i, (ric cov e (nabla cov A (e i)) (e i) x +
    ric cov e (e i) (nabla cov A (e i)) x)) = 0 at hc
  simp only [trace_drm cov htor hmet e x he, map_sum, scalar_sum_apply,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at hc
  linarith

/-- Twice contracting the differential Bianchi identity. -/
lemma contracted_drm (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {ι : Type*} [Fintype ι] (e : ι → Fields I M) (X : Fields I M) (x : M) :
    2 * (∑ i, ∑ k, drm cov (e i) (e k) (e i) X (e k) x) =
      ∑ i, ∑ k, drm cov X (e k) (e i) (e i) (e k) x := by
  have h1 (i k : ι) : drm cov (e i) (e k) X (e k) (e i) x =
      -drm cov (e i) (e k) (e i) X (e k) x := by
    rw [drm_pair cov htor hmet, drm_last cov htor hmet]
  have h2 (i k : ι) : drm cov (e k) X (e i) (e k) (e i) x =
      -drm cov (e k) (e i) (e k) X (e i) x := by
    rw [drm_pair cov htor hmet, drm_first cov hmet]
  have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ =>
    Finset.sum_eq_zero (s := Finset.univ) (fun k _ =>
      drm_bianchi cov htor X (e i) (e k) (e k) (e i) x))
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  have hs : (∑ i, ∑ k, drm cov (e k) (e i) (e k) X (e i) x) =
      ∑ i, ∑ k, drm cov (e i) (e k) (e i) X (e k) x := Finset.sum_comm
  have ht : (∑ i, ∑ k, drm cov X (e i) (e k) (e k) (e i) x) =
      ∑ i, ∑ k, drm cov X (e k) (e i) (e i) (e k) x := Finset.sum_comm
  rw [hs, ht] at h
  linarith

lemma coe_ric (htor : cov.torsion = 0) {ι : Type*} [Fintype ι]
    (e : ι → Fields I M) (A B : Fields I M) :
    ⇑(ric cov e A B) = (fun y => ∑ k,
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov (e k) A B y) (e k y)) := by
  funext y
  simp only [ric_apply, rm_apply, curvatureForm_apply, curvature_eq cov htor]

/-- The contracted identity for a supplied smooth orthonormal frame. -/
lemma bianchi_fields (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0)
    (X : Fields I M) :
    ∑ i, (dir (e i) (ric cov e (e i) X) x -
      ric cov e (nabla cov (e i) (e i)) X x - ric cov e (e i) (nabla cov (e i) X) x) =
      (1 / 2 : ℝ) * dir X (∑ i, ric cov e (e i) (e i)) x := by
  have h := contracted_drm cov htor hmet e X x
  rw [double_trace_drm cov htor hmet e x he X] at h
  simp only [trace_drm cov htor hmet e x he] at h
  linarith

end Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
