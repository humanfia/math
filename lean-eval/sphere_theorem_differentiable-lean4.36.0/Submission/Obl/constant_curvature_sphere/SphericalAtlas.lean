import Submission.Obl.constant_curvature_sphere.SphericalPairs
import Submission.Obl.constant_curvature_sphere.FlatAtlas
import Submission.Obl.constant_curvature_sphere.DevelopingMap
import Submission.Obl.constant_curvature_sphere.Covering

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Flat fiber coordinates in which constant sections solve the spherical connection. -/
structure SphericalAtlas (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) where
  atlas : FlatAtlas (ℝ × E) (fun x : M ↦ ℝ × TangentSpace I x)
  scalar_smooth : ∀ i v, ContMDiffOn I 𝓘(ℝ) ∞
    (fun y ↦ ((atlas.coord i y).symm v).1) (atlas.baseSet i)
  vector_smooth : ∀ i v, ContMDiffOn I I.tangent ∞
    (fun y ↦ TotalSpace.mk' E y ((atlas.coord i y).symm v).2) (atlas.baseSet i)
  scalar_deriv : ∀ i v x, x ∈ atlas.baseSet i → ∀ w,
    mvfderiv I (fun y ↦ ((atlas.coord i y).symm v).1) x w =
      inner ℝ w ((atlas.coord i x).symm v).2
  vector_deriv : ∀ i v x, x ∈ atlas.baseSet i → ∀ w,
    cov (fun y ↦ ((atlas.coord i y).symm v).2) x w =
      -((atlas.coord i x).symm v).1 • w

namespace SphericalAtlas

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [I.Boundaryless] [SimplyConnectedSpace M]

/-- Continuation in a spherical atlas gives a global parallel pair through any initial value. -/
theorem exists_global_pair (A : SphericalAtlas cov) (x₀ : M) (a : ℝ) (v : TangentSpace I x₀) :
    ∃ p : SphericalPair cov, p.scalar x₀ = a ∧ p.vector x₀ = v := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨s, hs₀, hs⟩ := A.atlas.exists_section x₀ (a, v)
  have hsf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (s y).1) := by
    intro x
    obtain ⟨c, hc⟩ := hs x
    apply ((A.scalar_smooth x c x (A.atlas.mem_baseSet x)).contMDiffAt
      ((A.atlas.open_baseSet x).mem_nhds (A.atlas.mem_baseSet x))).congr_of_eventuallyEq
    filter_upwards [hc] with y hy
    exact congrArg Prod.fst hy
  have hsY : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (s y).2) := by
    intro x
    obtain ⟨c, hc⟩ := hs x
    apply ((A.vector_smooth x c x (A.atlas.mem_baseSet x)).contMDiffAt
      ((A.atlas.open_baseSet x).mem_nhds (A.atlas.mem_baseSet x))).congr_of_eventuallyEq
    filter_upwards [hc] with y hy
    exact congrArg (fun z : ℝ × TangentSpace I y ↦ TotalSpace.mk' E y z.2) hy
  let p : SphericalPair cov :=
    { scalar := fun y ↦ (s y).1
      vector := fun y ↦ (s y).2
      scalar_smooth := hsf
      vector_smooth := hsY
      scalar_deriv := by
        intro x w
        obtain ⟨c, hc⟩ := hs x
        have he : (fun y ↦ (s y).1) =ᶠ[𝓝 x] (fun y ↦ ((A.atlas.coord x y).symm c).1) :=
          hc.mono (fun y hy ↦ congrArg Prod.fst hy)
        have hd : mvfderiv I (fun y ↦ (s y).1) x =
            mvfderiv I (fun y ↦ ((A.atlas.coord x y).symm c).1) x := by
          unfold mvfderiv
          rw [he.mfderiv_eq]
          rfl
        rw [hd, A.scalar_deriv x c x (A.atlas.mem_baseSet x)]
        rw [hc.self_of_nhds]
      vector_deriv := by
        intro x w
        obtain ⟨c, hc⟩ := hs x
        have he : (fun y ↦ (s y).2) =ᶠ[𝓝 x] (fun y ↦ ((A.atlas.coord x y).symm c).2) :=
          hc.mono (fun y hy ↦ congrArg Prod.snd hy)
        have hloc := (A.vector_smooth x c x (A.atlas.mem_baseSet x)).contMDiffAt
          ((A.atlas.open_baseSet x).mem_nhds (A.atlas.mem_baseSet x))
        have hd := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((hsY x).mdifferentiableAt (by simp)) (hloc.mdifferentiableAt (by simp))
          Filter.univ_mem he
        rw [hd, A.vector_deriv x c x (A.atlas.mem_baseSet x)]
        rw [hc.self_of_nhds] }
  exact ⟨p, congrArg Prod.fst hs₀, congrArg Prod.snd hs₀⟩

end SphericalAtlas

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless] [SimplyConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- A spherical atlas supplies the whole geometric conclusion of Killing--Hopf. -/
theorem nonempty_diffeomorph_sphere_of_sphericalAtlas
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hmet : IsMetricCompatible cov) (hn : 2 ≤ Module.finrank ℝ E) (A : SphericalAtlas cov) :
    Nonempty (Diffeomorph I (𝓡 (Module.finrank ℝ E)) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) ∞) := by
  classical
  let x₀ : M := Classical.arbitrary M
  obtain ⟨f, hf, hfinj⟩ := exists_sphere_immersion_of_global_spherical_pairs hmet x₀
    (A.exists_global_pair x₀)
  exact nonempty_diffeomorph_sphere_of_immersion hn f hf hfinj

end Submission.Obl.constant_curvature_sphere
