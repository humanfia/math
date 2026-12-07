-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ParameterTangentMap.lean, DifferentialGeometry/Geometry/Metric/ParameterPullbackPairing.lean, DifferentialGeometry/Geometry/Metric/ParameterPullbackFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Geometry.Metric.FamilySectionPairing
import Submission.DG.Geometry.Metric.Pullback.Basic
import Submission.DG.Geometry.Metric.Family.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ParameterTangentMap.lean ======
section




noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem mfderiv_parameter_slice {A : ℝ × M → N} {t : ℝ} {x : M}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A (t, x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => A (t, y)) x v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A (t, x) (0, v) := by
  have h := mfderiv_comp x hA
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun y : M => (t, y)) x)
  rw [mfderiv_prod_right] at h
  exact congrArg (fun L => L v) h

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem mfderiv_parameter_time {A : ℝ × M → N} {t : ℝ} {x : M}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A (t, x))
    (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun r => A (r, x)) t v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A (t, x) (v, 0) := by
  have h := mfderiv_comp t hA
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun r : ℝ => (r, x)) t)
  dsimp only [id] at h
  rw [mfderiv_prod_left] at h
  exact congrArg (fun L => L v) h

set_option backward.isDefEq.respectTransparency false in


theorem contMDiffOn_parameter_tangentMap {A : ℝ × M → N} {T : Set ℝ}
    (hT : IsOpen T)
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ A (T ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => TotalSpace.mk' F (A (q.1, q.2.proj))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => A (q.1, y)) q.2.proj q.2.2)) (T ×ˢ univ) := by
  let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)
  let lift : ℝ × TangentBundle 𝓘(ℝ, E) M → TangentBundle J (ℝ × M) := fun q =>
    TotalSpace.mk' (ℝ × E) (q.1, q.2.proj) (0, q.2.2)
  have hzero : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M =>
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) q.1 0) :=
    (contMDiff_zeroSection (F := ℝ) (IB := 𝓘(ℝ, ℝ)) ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_fst
  have hlift : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (J.prod 𝓘(ℝ, ℝ × E)) ∞ lift :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))).comp
      (hzero.prodMk contMDiff_snd)
  have hopen : IsOpen (T ×ˢ (univ : Set M)) := hT.prod isOpen_univ
  have htan := hA.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn
  apply (htan.comp (hlift.contMDiffOn (s := T ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) M))))
    (fun q hq => ⟨hq.1, mem_univ _⟩)).congr
  intro q hq
  dsimp only [Function.comp_apply, tangentMapWithin, lift]
  rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds ⟨hq.1, mem_univ _⟩)]
  congr 1
  exact mfderiv_parameter_slice
    (((hA _ ⟨hq.1, mem_univ _⟩).contMDiffAt (hopen.mem_nhds ⟨hq.1, mem_univ _⟩)).mdifferentiableAt (by simp)) q.2.2

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem mfderivWithin_parameter_slice {A : ℝ × M → N} {T : Set ℝ} {t : ℝ} {x : M}
    (ht : t ∈ T)
    (hA : MDifferentiableWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A
      (T ×ˢ univ) (t, x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => A (t, y)) x v =
      mfderivWithin (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) A
        (T ×ˢ univ) (t, x) (0, v) := by
  have h := mfderivWithin_comp x hA
    ((mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
        (fun y : M => (t, y)) x).mdifferentiableWithinAt (s := univ))
    (show MapsTo (fun y : M => (t, y)) univ (T ×ˢ univ) from fun _ _ => ⟨ht, trivial⟩)
    (uniqueMDiffWithinAt_univ 𝓘(ℝ, E))
  simp only [mfderivWithin_univ, mfderiv_prod_right] at h
  exact congrArg (fun L => L v) h

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_parameter_tangentMap_of_uniqueDiffOn {A : ℝ × M → N} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T)
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ A (T ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => TotalSpace.mk' F (A (q.1, q.2.proj))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => A (q.1, y)) q.2.proj q.2.2)) (T ×ˢ univ) := by
  let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)
  let lift : ℝ × TangentBundle 𝓘(ℝ, E) M → TangentBundle J (ℝ × M) := fun q =>
    TotalSpace.mk' (ℝ × E) (q.1, q.2.proj) (0, q.2.2)
  have hzero : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M =>
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) q.1 0) :=
    (contMDiff_zeroSection (F := ℝ) (IB := 𝓘(ℝ, ℝ)) ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_fst
  have hlift : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (J.prod 𝓘(ℝ, ℝ × E)) ∞ lift :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))).comp
      (hzero.prodMk contMDiff_snd)
  have hprod : UniqueMDiffOn J (T ×ˢ (univ : Set M)) :=
    hT.uniqueMDiffOn.prod uniqueMDiffOn_univ
  have htan := hA.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hprod
  apply (htan.comp (hlift.contMDiffOn (s := T ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) M))))
    (fun q hq => ⟨hq.1, mem_univ _⟩)).congr
  intro q hq
  dsimp only [Function.comp_apply, tangentMapWithin, lift]
  congr 1
  exact mfderivWithin_parameter_slice hq.1
    ((hA _ ⟨hq.1, mem_univ _⟩).mdifferentiableWithinAt (by simp)) q.2.2

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ParameterTangentMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ParameterPullbackPairing.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiffWithinAt_parameterPullbackPairing
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ F B}
    {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ} (hT : IsOpen T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    {τ : X → ℝ} {U : X → M} {s : Set X} {x : X}
    (hτ : ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞ τ s x)
    (hU : ContMDiffWithinAt J 𝓘(ℝ, E) ∞ U s x)
    (ht : τ x ∈ T) (hreg : D.regular ∈ 𝓝 (τ x))
    {W Z : ∀ q, TangentSpace 𝓘(ℝ, E) (U q)}
    (hW : ContMDiffWithinAt J (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (W q)) s x)
    (hZ : ContMDiffWithinAt J (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (Z q)) s x) :
    ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞
      (fun q => (Diffeomorph.pullbackMetric (G (τ q)) (Φ (τ q))).inner (U q) (W q) (Z q)) s x := by
  have hbase := ((hΦ _ ⟨ht, mem_univ _⟩).contMDiffAt
    ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).comp_contMDiffWithinAt x (hτ.prodMk hU)
  have htan := contMDiffOn_parameter_tangentMap hT hΦ
  have hw := ((htan (τ x, TotalSpace.mk' E (U x) (W x)) ⟨ht, mem_univ _⟩).contMDiffAt
    ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).comp_contMDiffWithinAt x (hτ.prodMk hW)
  have hz := ((htan (τ x, TotalSpace.mk' E (U x) (Z x)) ⟨ht, mem_univ _⟩).contMDiffAt
    ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).comp_contMDiffWithinAt x (hτ.prodMk hZ)
  have h := contMDiffWithinAt_metricFamilySectionPairing hG hτ hbase hreg hw hz
  convert h using 1
  ext q
  exact Diffeomorph.pullbackMetric_inner (G (τ q)) (Φ (τ q)) (U q) (W q) (Z q)

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiffWithinAt_parameterPullbackPairing_of_uniqueDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ F B}
    {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    {τ : X → ℝ} {U : X → M} {s : Set X} {x : X}
    (hτ : ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞ τ s x)
    (hU : ContMDiffWithinAt J 𝓘(ℝ, E) ∞ U s x)
    (ht : τ x ∈ T) (hτT : MapsTo τ s T) (hreg : D.regular ∈ 𝓝 (τ x))
    {W Z : ∀ q, TangentSpace 𝓘(ℝ, E) (U q)}
    (hW : ContMDiffWithinAt J (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (W q)) s x)
    (hZ : ContMDiffWithinAt J (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (Z q)) s x) :
    ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞
      (fun q => (Diffeomorph.pullbackMetric (G (τ q)) (Φ (τ q))).inner (U q) (W q) (Z q)) s x := by
  have hbase := (hΦ _ ⟨ht, mem_univ _⟩).comp x (hτ.prodMk hU)
    (fun q hq => ⟨hτT hq, trivial⟩)
  have htan := contMDiffOn_parameter_tangentMap_of_uniqueDiffOn hT hΦ
  have hw := (htan (τ x, TotalSpace.mk' E (U x) (W x)) ⟨ht, mem_univ _⟩).comp
    (f := fun q => (τ q, TotalSpace.mk' E (U q) (W q))) x
    (hτ.prodMk hW) (fun q hq => ⟨hτT hq, mem_univ _⟩)
  have hz := (htan (τ x, TotalSpace.mk' E (U x) (Z x)) ⟨ht, mem_univ _⟩).comp
    (f := fun q => (τ q, TotalSpace.mk' E (U q) (Z q))) x
    (hτ.prodMk hZ) (fun q hq => ⟨hτT hq, mem_univ _⟩)
  have h := contMDiffWithinAt_metricFamilySectionPairing hG hτ hbase hreg hw hz
  convert h using 1
  ext q
  exact Diffeomorph.pullbackMetric_inner (G (τ q)) (Φ (τ q)) (U q) (W q) (Z q)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ParameterPullbackPairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ParameterPullbackFamily.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem metricFamilySmoothOn_parameterPullback
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ} (hT : IsOpen T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (D' : RealTimeInterval) (hopen : D'.carrier = D'.regular)
    (hsub : D'.carrier ⊆ T ∩ D.regular) :
    MetricFamilySmoothOn D' (fun t => Diffeomorph.pullbackMetric (G t) (Φ t)) := by
  have hcoeff : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ContDiffOn ℝ ∞ (fun t => (Diffeomorph.pullbackMetric (G t) (Φ t)).inner x v w)
        D'.regular := by
    intro x v w
    rw [← contMDiffOn_iff_contDiffOn]
    intro t ht
    exact contMDiffWithinAt_parameterPullbackPairing hG hT hΦ
      contMDiffWithinAt_id contMDiffWithinAt_const
      (hsub (D'.regular_subset ht)).1
      (D.regular_isOpen.mem_nhds (hsub (D'.regular_subset ht)).2)
      contMDiffWithinAt_const contMDiffWithinAt_const
  have hpair : ∀ {u : Set M} (W Z : ∀ x, TangentSpace 𝓘(ℝ, E) x),
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E x (W x)) u →
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E x (Z x)) u →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => (Diffeomorph.pullbackMetric (G q.1) (Φ q.1)).inner q.2 (W q.2) (Z q.2))
        (D'.regular ×ˢ u) := by
    intro u W Z hW hZ q hq
    exact contMDiffWithinAt_parameterPullbackPairing hG hT hΦ
      contMDiffWithinAt_fst contMDiffWithinAt_snd
      (hsub (D'.regular_subset hq.1)).1
      (D.regular_isOpen.mem_nhds (hsub (D'.regular_subset hq.1)).2)
      ((hW.comp (contMDiffOn_snd (s := D'.regular ×ˢ u)) (fun _ hp => hp.2)) q hq)
      ((hZ.comp (contMDiffOn_snd (s := D'.regular ×ˢ u)) (fun _ hp => hp.2)) q hq)
  refine ⟨hcoeff, ?_, ?_, ?_⟩
  · intro x v w
    rw [hopen]
    exact (hcoeff x v w).continuousOn
  · apply metricTensorCont_of_chartGram
    intro x i j
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    have hp := (hpair
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := 𝓘(ℝ, E)) x i)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := 𝓘(ℝ, E)) x j)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn x i)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn x j)).continuousOn
    have hc : Continuous (fun q : {t : ℝ // t ∈ D'.carrier} × M => (q.1.val, q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo (fun q : {t : ℝ // t ∈ D'.carrier} × M => (q.1.val, q.2))
        {q | q.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet}
        (D'.regular ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet) :=
      fun q hq => ⟨hopen ▸ q.1.property, hq⟩
    exact hp.comp (f := fun q : {t : ℝ // t ∈ D'.carrier} × M => (q.1.val, q.2))
      hc.continuousOn hm
  · intro Idx _ frame u hframe i j
    exact hpair (frame i) (frame j) (hframe.contMDiffOn i) (hframe.contMDiffOn j)

end DifferentialGeometry.Geometry

end

section

noncomputable section
open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

theorem contMDiffOn_parameterPullbackQuadratic_of_uniqueDiffOn
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G)
    {Phi : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) (hTsub : T ⊆ D.regular)
    (hPhi : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Phi p.1 p.2) (T ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M =>
        (Diffeomorph.pullbackMetric (G q.1) (Phi q.1)).inner q.2.proj q.2.2 q.2.2)
      (T ×ˢ univ) := by
  intro q hq
  let tau : ℝ × TangentBundle 𝓘(ℝ, E) M → ℝ := fun p => p.1
  let U : ℝ × TangentBundle 𝓘(ℝ, E) M → M := fun p => p.2.proj
  let W : ℝ × TangentBundle 𝓘(ℝ, E) M → TangentBundle 𝓘(ℝ, E) M := fun p => p.2
  have htau : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      𝓘(ℝ, ℝ) ∞ tau (T ×ˢ univ) q := by
    exact contMDiffWithinAt_fst
  have hU : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      𝓘(ℝ, E) ∞ U (T ×ˢ univ) q := by
    exact (contMDiffAt_proj (IB := 𝓘(ℝ, E)) (TangentSpace 𝓘(ℝ, E))).comp_contMDiffWithinAt q
      contMDiffWithinAt_snd
  have hW : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p => TotalSpace.mk' E (U p) (W p).2) (T ×ˢ univ) q := by
    simpa [U, W] using contMDiffWithinAt_snd
  have hreg : D.regular ∈ 𝓝 (tau q) :=
    D.regular_isOpen.mem_nhds (hTsub hq.1)
  have hh := contMDiffWithinAt_parameterPullbackPairing_of_uniqueDiffOn hG hT hPhi
      htau hU hq.1 (fun p hp => hp.1) hreg
      hW hW
  simpa [tau, U, W] using hh
end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ParameterPullbackFamily.lean ======
