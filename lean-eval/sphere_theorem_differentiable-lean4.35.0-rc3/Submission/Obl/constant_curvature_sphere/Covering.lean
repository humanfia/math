import Mathlib
import Submission.Obl.constant_curvature_sphere.SphereTopology
import Submission.Obl.constant_curvature_sphere.InverseFunction

open Function
open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

section Covering

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [ConnectedSpace A] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
  {f : A → B}

/-- A connected covering of a simply connected locally path connected space is bijective. -/
theorem bijective_of_isCoveringMap (hf : IsCoveringMap f) : Bijective f := by
  classical
  let a : A := Classical.arbitrary A
  obtain ⟨g, ⟨hga, hgf⟩, -⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id B) (f a) a rfl
  have hfg : (g : B → A) ∘ f = id := by
    refine hf.eq_of_comp_eq (g.continuous.comp hf.continuous) continuous_id
      ?_ a hga
    funext x
    exact congr_fun hgf (f x)
  exact ⟨fun x y hxy ↦ by
    have hx := congr_fun hfg x
    have hy := congr_fun hfg y
    change g (f x) = x at hx
    change g (f y) = y at hy
    rw [← hx, ← hy, hxy],
    fun y ↦ ⟨g y, congr_fun hgf y⟩⟩

end Covering

section Diffeomorphism

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]
  [T2Space M] [T2Space N] [CompactSpace M] [ConnectedSpace M]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  {n : WithTop ℕ∞} {f : M → N}

/-- A local diffeomorphism from a compact connected manifold to a simply connected manifold
is a diffeomorphism. -/
noncomputable def diffeomorphOfCompactLocalDiffeomorph
    (hf : IsLocalDiffeomorph I J n f) : Diffeomorph I J M N n :=
  hf.diffeomorphOfBijective
    (bijective_of_isCoveringMap (isLocalHomeomorph_iff_isCoveringMap.mp hf.isLocalHomeomorph))

end Diffeomorphism

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [T2Space M] [SimplyConnectedSpace M]

/-- A smooth local diffeomorphism from the standard sphere to the target already gives the
conclusion of the constant curvature sphere theorem. -/
theorem nonempty_diffeomorph_sphere_of_localDiffeomorph
    {n : ℕ} (hn : 1 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M)
    (hf : IsLocalDiffeomorph (𝓡 n) I ∞ f) :
    Nonempty (Diffeomorph I (𝓡 n) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞) := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp only [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show 1 < n + 1 by omega)
  let : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr _ (by norm_num))
  exact ⟨(diffeomorphOfCompactLocalDiffeomorph hf).symm⟩

end Sphere

section DevelopingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A local diffeomorphism from a compact connected manifold to a sphere of dimension at
least two gives a global diffeomorphism. -/
theorem nonempty_diffeomorph_sphere_of_developing_map {n : ℕ} (hn : 2 ≤ n)
    (f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hf : IsLocalDiffeomorph I (𝓡 n) ∞ f) :
    Nonempty (Diffeomorph I (𝓡 n) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞) := by
  let := simplyConnectedSpace_sphere hn
  let : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  exact ⟨diffeomorphOfCompactLocalDiffeomorph hf⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]

/-- A smooth immersion from a compact connected manifold to the sphere of the same dimension
is a diffeomorphism, provided that dimension is at least two. -/
theorem nonempty_diffeomorph_sphere_of_immersion
    (hn : 2 ≤ Module.finrank ℝ E)
    (f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1)
    (hf : ContMDiff I (𝓡 (Module.finrank ℝ E)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I (𝓡 (Module.finrank ℝ E)) f x)) :
    Nonempty (Diffeomorph I (𝓡 (Module.finrank ℝ E)) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) ∞) := by
  apply nonempty_diffeomorph_sphere_of_developing_map hn f
  exact isLocalDiffeomorph_of_injective_mfderiv (by simp) hf hinj

end DevelopingMap

end Submission.Obl.constant_curvature_sphere
