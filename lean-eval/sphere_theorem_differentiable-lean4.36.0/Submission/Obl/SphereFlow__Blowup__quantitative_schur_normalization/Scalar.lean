import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.Normalization
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.Averaging

set_option linter.unusedSectionVars false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]

/-- The accepted time-dependent scalar-trace theorem applied to a constant family. -/
theorem exists_smooth_scalar_trace
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => h.inner x (X x) (Y x)))
    (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk h) A) :
    ∃ S : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ S ∧
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, SmoothField (e i)) → ∀ x : M,
      (∀ i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) →
      S x = ∑ i, ∑ j, h.inner x
        (LeanEval.Geometry.SphereTheorem.curv A (e i) (e j) (e j) x) (e i x) := by
  have hsm : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => h.inner p.2 (X p.2) (Y p.2)) (Ico 0 1 ×ˢ univ) := by
    intro X Y hX hY
    exact ((hsmooth X Y hX hY).comp contMDiff_snd).contMDiffOn
  obtain ⟨R, hR, htrace⟩ := Submission.SphereFlow.RicciFlow.scalar_trace_regular
    (fun _ => h) (fun _ => A) 1 zero_lt_one (fun _ _ => ⟨htor, hmet⟩) hsm
  refine ⟨R 0, ?_, fun e he x hx => htrace 0 (by simp) e he x hx⟩
  have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => R 0 x) univ :=
    hR.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (by
      intro x _
      simp)
  exact contMDiffOn_univ.mp hcomp

/-- An orthonormal frame at one point can be represented by globally smooth fields. -/
theorem exists_smooth_orthonormal_frame
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    ∃ e : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y,
      (∀ i, SmoothField (e i)) ∧
      ∀ i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
  choose e he heq using fun i =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (b i)
  refine ⟨e, he, ?_⟩
  intro i j
  rw [heq i, heq j]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- The normalized scalar curvature approximates every pointwise roundness center. -/
theorem exists_smooth_roundness_center
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hn : 2 ≤ Module.finrank ℝ E)
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x,
      SmoothField X → SmoothField Y →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => h.inner x (X x) (Y x)))
    (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk h) A) :
    ∃ p : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ p ∧
      ∀ (x : M) (κ ε : ℝ),
      (∀ X Y : (y : M) → TangentSpace I y,
        SmoothField X → SmoothField Y →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
        h.inner x (X x) (Y x) = 0 →
        |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ| ≤ ε) →
      |p x - κ| ≤ ε := by
  classical
  obtain ⟨S, hS, htrace⟩ := exists_smooth_scalar_trace h A hsmooth htor hmet
  let d : ℝ := (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)
  refine ⟨fun x => S x / d, ?_, ?_⟩
  · have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (S * fun _ => d⁻¹) := hS.mul contMDiff_const
    convert h1 using 1
    funext y
    simp [div_eq_mul_inv]
  · intro x κ ε hround
    obtain ⟨e, he, horth⟩ := exists_smooth_orthonormal_frame h x
    change |S x / d - κ| ≤ ε
    rw [htrace e he x horth]
    apply average_error _ hn _ κ ε
    · intro i
      simp [LeanEval.Geometry.SphereTheorem.curv, VectorField.mlieBracket_self]
    · intro i j hij
      apply hround (e i) (e j) (he i) (he j)
      · simpa using horth i i
      · simpa using horth j j
      · simpa [hij] using horth i j

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
