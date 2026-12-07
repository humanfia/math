import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CovariantLength
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalFrameCoordinates
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.FrameCircleDerivative
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalLengthAlgebra

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame frameConnection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞}
  {s : SurfaceFrame (I := I) φ.target}

set_option backward.isDefEq.respectTransparency false in
theorem IsSymmetricChartFrame.normal_length_density (hs : IsSymmetricChartFrame φ s)
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source)
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    (hN : ∀ θ : ℝ,
      let p := (Real.cos θ, Real.sin θ)
      let T := (-Real.sin θ, Real.cos θ)
      diskGram (I := I) RiemannianBundle.g φ p (X p) T = 0 ∧
      0 < Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p T T) ∧
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) *
        ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p T T)) (θ : ℝ) :
    quadraticLengthDerivativeDensity (I := I) RiemannianBundle.g (fun _ => 0) φ X θ =
      (frameBoundaryFirst φ s θ * deriv (frameBoundarySecond φ s) θ -
        frameBoundarySecond φ s θ * deriv (frameBoundaryFirst φ s) θ) /
        (frameBoundaryFirst φ s θ ^ 2 + frameBoundarySecond φ s θ ^ 2) +
      frameConnection cov s (φ (Real.cos θ, Real.sin θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)) := by
  let p := fun t : ℝ => (Real.cos t, Real.sin t)
  let τ := fun t : ℝ => (-Real.sin t, Real.cos t)
  let T := fun t : ℝ => mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (p t) (τ t)
  let N := planarChartField φ X
  let a := frameBoundaryFirst φ s
  let b := frameBoundarySecond φ s
  let n1 := fun t : ℝ => inner ℝ (s.first (φ (p t))) (N (φ (p t)))
  let n2 := fun t : ℝ => inner ℝ (s.second (φ (p t))) (N (φ (p t)))
  let l := Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (p θ) (τ θ) (τ θ))
  let om := frameConnection cov s (φ (p θ)) (T θ)
  let c := inner ℝ (s.first (φ (p θ))) (cov N (φ (p θ)) (T θ))
  let d := inner ℝ (s.second (φ (p θ))) (cov N (φ (p θ)) (T θ))
  have hp (t : ℝ) : p t ∈ φ.source := hD (Real.cos_sq_add_sin_sq t).le
  have hNt := contMDiffOn_planarChartField φ hX
  have hd := SurfaceFrame.hasDerivAt_circle_coordinates φ cov s hdim hmet hNt θ (hp θ)
  have hd1 : HasDerivAt n1 (c + om * n2 θ) θ := hd.1
  have hd2 : HasDerivAt n2 (d - om * n1 θ) θ := hd.2
  have hsmooth := hs.boundary_data hD
  have ha : HasDerivAt a (deriv a θ) θ :=
    ((hsmooth.1.differentiable (by simp)) θ).hasDerivAt
  have hb : HasDerivAt b (deriv b θ) θ :=
    ((hsmooth.2.1.differentiable (by simp)) θ).hasDerivAt
  have hncoords : n1 θ = b θ / l ∧ n2 θ = -a θ / l := by
    have h := hs.normal_coordinates hdim (hp θ) (X (p θ))
      (hN θ).1 (hN θ).2.1 (hN θ).2.2
    dsimp only at h
    dsimp only [n1, n2, N]
    rw [planarChartField_apply φ (hp θ)]
    exact h
  have hnort (t : ℝ) : n1 t * a t + n2 t * b t = 0 := by
    have h := (SurfaceFrame.inner_eq (s := s)) hdim (φ.map_source (hp t)) (N (φ (p t))) (T t)
    change inner ℝ (N (φ (p t))) (T t) = n1 t * a t + n2 t * b t at h
    rw [← h]
    dsimp only [N]
    rw [planarChartField_apply φ (hp t)]
    exact (hN t).1
  have hdort := (hd1.mul ha).add (hd2.mul hb)
  have hz : HasDerivAt (fun t => n1 t * a t + n2 t * b t) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hnort)
  have halg := hdort.unique hz
  rw [hncoords.1, hncoords.2] at halg
  have hsq : a θ ^ 2 + b θ ^ 2 = l ^ 2 := by
    have h := (SurfaceFrame.inner_eq (s := s)) hdim (φ.map_source (hp θ)) (T θ) (T θ)
    have hl := Real.sq_sqrt (Real.sqrt_pos.mp (hN θ).2.1).le
    change l ^ 2 = inner ℝ (T θ) (T θ) at hl
    change inner ℝ (T θ) (T θ) = a θ * a θ + b θ * b θ at h
    nlinarith
  rw [quadraticLengthDerivativeDensity_zero_covariant φ cov htor hmet hX θ (hp θ)]
  change inner ℝ (cov N (φ (p θ)) (T θ)) (T θ) / l =
    (a θ * deriv b θ - b θ * deriv a θ) / (a θ ^ 2 + b θ ^ 2) + om
  have he := (SurfaceFrame.inner_eq (s := s)) hdim (φ.map_source (hp θ)) (cov N (φ (p θ)) (T θ)) (T θ)
  change inner ℝ (cov N (φ (p θ)) (T θ)) (T θ) = c * a θ + d * b θ at he
  rw [he]
  exact normal_length_algebra (hN θ).2.1 hsq (by simpa only [add_assoc] using halg)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
