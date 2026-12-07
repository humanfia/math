import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureDefect

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi Shi.Intr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

lemma tensorNormSq_le_of_bound {k : ℕ}
    (G : RiemannianMetric (TangentSpace I : M → Type _))
    (A : M → TensorNorm.Covariant (E := E) k) (x : M) (K : ℝ)
    (hA : ∀ v : Fin k → E, |A x v| ≤ K*∏ i, Real.sqrt (G.inner x (v i) (v i))) :
    tensorNormSq b G A x ≤ (n : ℝ)^k*K^2 := by
  rw [tensorNormSq, TensorNorm.pair_eq_inner]
  exact inner_le_of_bound (bil (E := E) (G.inner x)) (fun v w => G.symm x v w)
    (fun v hv => G.pos x v hv) (A x) b K hA

variable (hF : NormalizedFlow g D R ρ)

include hF in
lemma curvatureDefect_bound {t κ ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)-κ| ≤ ε)
    (x : M) (v : Fin 4 → TangentSpace I x) :
    |curvatureDefect (g := g) (D := D) (R := R) κ t x v| ≤
      (8*ε)*∏ i, Real.sqrt ((g t).inner x (v i) (v i)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ := hF.cs t ht
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, slice_contMDiff g (Ici 0) hF.sm ht, fun _ _ _ => rfl⟩
  have he (a c d w : TangentSpace I x) :
      Submission.Obl.constant_curvature_sphere.curvatureForm (D t) (hF.tor t ht) x a c d w =
        (g t).inner x (R t x a c d) w := by
    obtain ⟨A,hA,rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨C,hC,rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    obtain ⟨F,hG,rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq d
    rw [Submission.Obl.constant_curvature_sphere.curvatureForm_apply (D t) (hF.tor t ht)
      hA hC hG x w, ← hF.curv t ht A C F hA hC hG x]
    rfl
  have hb := curvature_form_defect_bound (D t) (hF.tor t ht) (hF.met t ht)
    hε hsec x (v 0) (v 1) (v 2) (v 3)
  rw [he] at hb
  have hn (w : TangentSpace I x) : Real.sqrt ((g t).inner x w w) = ‖w‖ := by
    change Real.sqrt (inner ℝ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change |(g t).inner x (R t x (v 0) (v 1) (v 2)) (v 3)-
    κ*((g t).inner x (v 1) (v 2)*(g t).inner x (v 0) (v 3)-
      (g t).inner x (v 0) (v 2)*(g t).inner x (v 1) (v 3))| ≤ _
  simp only [hn, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue, Fin.reduceSucc]
  convert hb using 1 <;> ring

include hF in
lemma curvature_energy_base_bounds {t κ ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)-κ| ≤ ε)
    (x : M) :
    curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x ≤ (n : ℝ)^4*(8*ε)^2 ∧
      curvatureEnergy b (g := g) (D := D) (R := R) 0 t x ≤
        (n : ℝ)^4*(8*ε+2*|κ|)^2 := by
  constructor
  · exact tensorNormSq_le_of_bound b (g t) _ x (8*ε)
      (curvatureDefect_bound hF ht hε hsec x)
  · apply tensorNormSq_le_of_bound b (g t) _ x (8*ε+2*|κ|)
    intro v
    have hd := curvatureDefect_bound hF ht hε hsec x v
    have hr := roundMultilinear_metric_bound (g t) x v
    have hmul := mul_le_mul_of_nonneg_left hr (abs_nonneg κ)
    have hid : curvatureJet (g := g) (D := D) (R := R) 0 t x v =
        curvatureDefect (g := g) (D := D) (R := R) κ t x v +
          κ*roundMultilinear (bil (E := E) ((g t).inner x)) v := by
      change _ = (_-κ*_)+κ*_
      exact (sub_add_cancel _ _).symm
    have htri := abs_add_le (curvatureDefect (g := g) (D := D) (R := R) κ t x v)
      (κ*roundMultilinear (bil (E := E) ((g t).inner x)) v)
    rw [← hid,abs_mul] at htri
    change |curvatureJet (g := g) (D := D) (R := R) 0 t x v| ≤ _
    nlinarith

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
