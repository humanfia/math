import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Algebra
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative D ∞]

/-- The Ricci contraction of the test-field curvature has the same decaying
error as its sectional values, up to a dimension factor. -/
lemma ricci_defect_fields (htor : D.torsion = 0) (hmet : IsMetricCompatible D)
    {κ ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → |inner ℝ (curv D X Y Y x) (X x) - κ| ≤ ε)
    (x : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (e : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y)
    (he : ∀ i, ContMDiff I I.tangent ∞ (T% (e i)))
    (heb : ∀ i, e i x = b i)
    (X : (y : M) → TangentSpace I y) (hX : ContMDiff I I.tangent ∞ (T% X)) :
    |(∑ i, inner ℝ (curv D (e i) X X x) (e i x)) -
      ((Module.finrank ℝ E : ℝ) - 1) * κ * inner ℝ (X x) (X x)| ≤
      (Module.finrank ℝ E : ℝ) * ε * inner ℝ (X x) (X x) := by
  let R := Submission.Obl.constant_curvature_sphere.curvatureForm D htor x
  have hR {A B C : (y : M) → TangentSpace I y}
      (hA : ContMDiff I I.tangent ∞ (T% A))
      (hB : ContMDiff I I.tangent ∞ (T% B))
      (hC : ContMDiff I I.tangent ∞ (T% C)) (w : TangentSpace I x) :
      R (A x) (B x) (C x) w = inner ℝ (curv D A B C x) w :=
    Submission.Obl.constant_curvature_sphere.curvatureForm_apply D htor hA hB hC x w
  have hf (a b c d : TangentSpace I x) : R a b c d = -R b a c d := by
    obtain ⟨A, hA, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨B, hB, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    obtain ⟨C, hC, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    rw [hR hA hB hC, hR hB hA hC,
      Submission.Obl.constant_curvature_sphere.curv_swap, inner_neg_left]
  have hl (a b c d : TangentSpace I x) : R a b c d = -R a b d c := by
    obtain ⟨A, hA, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨B, hB, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    obtain ⟨C, hC, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    obtain ⟨F, hF, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq d
    rw [hR hA hB hC, hR hA hB hF]
    exact Submission.Obl.constant_curvature_sphere.inner_curv_skew_last D hmet htor hA hB hC hF x
  have hs (a b : TangentSpace I x)
      (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1) (hab : inner ℝ a b = 0) :
      |R a b b a - κ| ≤ ε := by
    obtain ⟨A, hA, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨B, hB, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    rw [hR hA hB hB]
    exact hsec A B hA hB x ha hb hab
  have h := ricci_defect_bound R hf hl hε hs b (X x)
  have hid (i : Fin (Module.finrank ℝ E)) :
      R (b i) (X x) (X x) (b i) = inner ℝ (curv D (e i) X X x) (e i x) := by
    rw [← heb i, hR (he i) hX hX]
  simpa only [hid, Fintype.card_fin] using h

/-- The sectional test on smooth fields bounds every component of the full
pointwise curvature defect, with the dimension-independent factor eight. -/
lemma curvature_form_defect_bound (htor : D.torsion = 0) (hmet : IsMetricCompatible D)
    {κ ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → |inner ℝ (curv D X Y Y x) (X x) - κ| ≤ ε)
    (x : M) (a b c d : TangentSpace I x) :
    |Submission.Obl.constant_curvature_sphere.curvatureForm D htor x a b c d -
      κ*(inner ℝ b c*inner ℝ a d - inner ℝ a c*inner ℝ b d)| ≤
        (8*ε)*‖a‖*‖b‖*‖c‖*‖d‖ := by
  let R := Submission.Obl.constant_curvature_sphere.curvatureForm D htor x
  let L := Submission.Obl.constant_curvature_sphere.linearSmoothExtension (I := I) x
  have hL (v : TangentSpace I x) : ContMDiff I I.tangent ∞ (T% (L v)) :=
    Submission.Obl.constant_curvature_sphere.contMDiff_linearSmoothExtension x v
  have heL (v : TangentSpace I x) : L v x = v :=
    Submission.Obl.constant_curvature_sphere.linearSmoothExtension_self x v
  apply curvature_defect_bound R ?_ ?_ ?_ hε ?_ a b c d
  · intro a b c d
    change inner ℝ (curv D (L a) (L b) (L c) x) d =
      -inner ℝ (curv D (L b) (L a) (L c) x) d
    rw [Submission.Obl.constant_curvature_sphere.curv_swap, inner_neg_left]
  · intro a b c d
    change inner ℝ (curv D (L a) (L b) (L c) x) d =
      -inner ℝ (curv D (L a) (L b) (L d) x) c
    simpa only [heL] using Submission.Obl.constant_curvature_sphere.inner_curv_skew_last
      D hmet htor (hL a) (hL b) (hL c) (hL d) x
  · intro a b c d
    change inner ℝ (curv D (L a) (L b) (L c) x) d +
      inner ℝ (curv D (L b) (L c) (L a) x) d +
      inner ℝ (curv D (L c) (L a) (L b) x) d = 0
    have h := congrArg (fun v : TangentSpace I x => inner ℝ v d)
      (Submission.Obl.constant_curvature_sphere.curv_first_bianchi D htor (hL a) (hL b) (hL c) x)
    simpa only [inner_add_left, inner_zero_left] using h
  · intro a b ha hb hab
    change |inner ℝ (curv D (L a) (L b) (L b) x) a - κ| ≤ ε
    simpa only [heL] using hsec (L a) (L b) (hL a) (hL b) x
      (by simpa only [heL] using ha) (by simpa only [heL] using hb)
      (by simpa only [heL] using hab)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
