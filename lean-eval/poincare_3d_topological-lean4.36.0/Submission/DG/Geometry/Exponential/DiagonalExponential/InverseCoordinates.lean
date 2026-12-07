-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/NormalBall/Homeomorphism.lean, DifferentialGeometry/Geometry/Exponential/DiagonalExponential/InverseCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Tangent
import Submission.DG.Geometry.Exponential.NormalBall.Chart
import Submission.DG.Geometry.Metric.TensorInner.Tangent.NormDiamond
import Submission.DG.Geometry.Exponential.DiagonalExponential.InverseBranch

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/Homeomorphism.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

namespace NormalBallChart

noncomputable def tangentHome {p : M}
    (c : NormalBallChart (I := I) p) :
    OpenPartialHomeomorph (E × E) (TangentBundle I M) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm.toOpenPartialHomeomorph.trans
    (PartialDiffeomorph.tangentHome c.restrictBall (by simp))

noncomputable def pairHome {p : M}
    (c : NormalBallChart (I := I) p) :
    OpenPartialHomeomorph (E × E) (M × M) :=
  c.restrictBall.toOpenPartialHomeomorph.prod
    c.restrictBall.toOpenPartialHomeomorph

theorem tangentHome_apply {p : M}
    (c : NormalBallChart (I := I) p) (z : E × E)
    (hz : z.1 ∈ Metric.ball (0 : E) c.radius) :
    c.tangentHome z = c.tangent z := by
  change tangentMapWithin 𝓘(Real, E) I
      (c.restrictBall : E → M) c.restrictBall.source
      ((tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm z) =
    c.tangent z
  have huniq : UniqueMDiffWithinAt 𝓘(Real, E)
      c.restrictBall.source z.1 :=
    c.restrictBall.open_source.uniqueMDiffOn z.1 (by
      simpa only [restrict_ball_source] using hz)
  have hdiff : MDifferentiableAt 𝓘(Real, E) I
      (c.restrictBall : E → M) z.1 :=
    c.restrictBall.mdifferentiableAt (by simp) (by
      simpa only [restrict_ball_source] using hz)
  rw [tangentMapWithin_eq_tangentMap huniq hdiff]
  rfl

omit [IsManifold I ∞ M] in
@[simp] theorem pairHome_apply {p : M}
    (c : NormalBallChart (I := I) p) (z : E × E) :
    c.pairHome z = c.pair z :=
  rfl

theorem tangentHome_source {p : M}
    (c : NormalBallChart (I := I) p) :
    c.tangentHome.source =
      Prod.fst ⁻¹' Metric.ball (0 : E) c.radius := by
  ext z
  simp only [tangentHome, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,
    PartialDiffeomorph.tangentHome]
  constructor
  · rintro ⟨_, hz⟩
    exact hz
  · intro hz
    exact ⟨mem_univ z, hz⟩

theorem tangentHome_target {p : M}
    (c : NormalBallChart (I := I) p) :
    c.tangentHome.target =
      Bundle.TotalSpace.proj ⁻¹' c.restrictBall.target := by
  ext v
  simp only [tangentHome, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target,
    PartialDiffeomorph.tangentHome, Set.mem_inter_iff, Set.mem_preimage]
  simp

theorem tangentHome_symm_apply {p : M}
    (c : NormalBallChart (I := I) p) {y : M}
    (hy : y ∈ c.restrictBall.target) (v : TangentSpace I y) :
    c.tangentHome.symm
        (⟨y, v⟩ : TangentBundle I M) =
      (c.inv y,
        mfderiv I (modelWithCornersSelf Real E) c.inv y v) := by
  change
    tangentBundleModelSpaceHomeomorph (modelWithCornersSelf Real E)
        (tangentMapWithin I (modelWithCornersSelf Real E)
          (c.restrictBall.symm : M → E) c.restrictBall.target
          (⟨y, v⟩ : TangentBundle I M)) =
      (c.inv y,
        mfderiv I (modelWithCornersSelf Real E) c.inv y v)
  simp only [tangentMapWithin,
    tangentBundleModelSpaceHomeomorph_coe]
  rw [mfderivWithin_of_isOpen c.restrictBall.open_target hy]
  rfl

omit [IsManifold I ∞ M] in
@[simp] theorem pairHome_source {p : M}
    (c : NormalBallChart (I := I) p) :
    c.pairHome.source =
      Metric.ball (0 : E) c.radius ×ˢ Metric.ball (0 : E) c.radius :=
  rfl

theorem tangentHome_contMDiffOn {p : M}
    (c : NormalBallChart (I := I) p) :
    ContMDiffOn 𝓘(Real, E × E) I.tangent ∞
      c.tangentHome c.tangentHome.source := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let Φ := c.restrictBall
  let m : OpenPartialHomeomorph (E × E) (TangentBundle 𝓘(Real, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm.toOpenPartialHomeomorph
  let t := PartialDiffeomorph.tangentHome Φ (by simp)
  have hm : ContMDiff (𝓘(Real, E).prod 𝓘(Real, E)) 𝓘(Real, E).tangent ∞
      (m : E × E → TangentBundle 𝓘(Real, E) E) := by
    have hm0 := contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(Real, E)) (n := (∞ : WithTop ℕ∞))
    unfold ModelProd at hm0
    rw [← chartedSpaceSelf_prod] at hm0
    convert! hm0 using 1
  have ht : ContMDiffOn 𝓘(Real, E).tangent I.tangent ∞
      (t : TangentBundle 𝓘(Real, E) E → TangentBundle I M) t.source := by
    convert! Φ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin
      (m := (∞ : WithTop ℕ∞)) (by simp) Φ.open_source.uniqueMDiffOn using 1
  have hmOn : ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, E))
      𝓘(Real, E).tangent ∞
      (m : E × E → TangentBundle 𝓘(Real, E) E) m.source :=
    hm.contMDiffOn
  change ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, E)) I.tangent ∞
    ((t : TangentBundle 𝓘(Real, E) E → TangentBundle I M) ∘
      (m : E × E → TangentBundle 𝓘(Real, E) E))
    (m.source ∩
      (m : E × E → TangentBundle 𝓘(Real, E) E) ⁻¹' t.source)
  exact ht.comp' hmOn

theorem tangentHome_symm_contMDiffOn {p : M}
    (c : NormalBallChart (I := I) p) :
    ContMDiffOn I.tangent 𝓘(Real, E × E) ∞
      c.tangentHome.symm c.tangentHome.target := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let Φ := c.restrictBall
  let m : OpenPartialHomeomorph (E × E) (TangentBundle 𝓘(Real, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm.toOpenPartialHomeomorph
  let t := PartialDiffeomorph.tangentHome Φ (by simp)
  have hm : ContMDiff 𝓘(Real, E).tangent
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (m.symm : TangentBundle 𝓘(Real, E) E → E × E) := by
    have hm0 := contMDiff_tangentBundleModelSpaceHomeomorph
      (I := 𝓘(Real, E)) (n := (∞ : WithTop ℕ∞))
    unfold ModelProd at hm0
    rw [← chartedSpaceSelf_prod] at hm0
    convert! hm0 using 1
  have ht : ContMDiffOn I.tangent 𝓘(Real, E).tangent ∞
      (t.symm : TangentBundle I M → TangentBundle 𝓘(Real, E) E) t.target := by
    convert! Φ.contMDiffOn_invFun.contMDiffOn_tangentMapWithin
      (m := (∞ : WithTop ℕ∞)) (by simp) Φ.open_target.uniqueMDiffOn using 1
  have hmOn : ContMDiffOn 𝓘(Real, E).tangent
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (m.symm : TangentBundle 𝓘(Real, E) E → E × E) m.target :=
    hm.contMDiffOn
  change ContMDiffOn I.tangent (𝓘(Real, E).prod 𝓘(Real, E)) ∞
    ((m.symm : TangentBundle 𝓘(Real, E) E → E × E) ∘
      (t.symm : TangentBundle I M → TangentBundle 𝓘(Real, E) E))
    (t.target ∩
      (t.symm : TangentBundle I M → TangentBundle 𝓘(Real, E) E) ⁻¹' m.target)
  exact hmOn.comp' ht

omit [IsManifold I ∞ M] in
theorem pairHome_contMDiffOn {p : M}
    (c : NormalBallChart (I := I) p) :
    ContMDiffOn 𝓘(Real, E × E) (I.prod I) ∞
      c.pairHome c.pairHome.source := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h := c.restrictBall.contMDiffOn_toFun.prodMap
    c.restrictBall.contMDiffOn_toFun
  convert! h using 1

omit [IsManifold I ∞ M] in
theorem pairHome_symm_contMDiffOn {p : M}
    (c : NormalBallChart (I := I) p) :
    ContMDiffOn (I.prod I) 𝓘(Real, E × E) ∞
      c.pairHome.symm c.pairHome.target := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h := c.restrictBall.contMDiffOn_invFun.prodMap
    c.restrictBall.contMDiffOn_invFun
  convert! h using 1

end NormalBallChart
end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/Homeomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/DiagonalExponential/InverseCoordinates.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
open NormalCoordinates
namespace Exponential
namespace DiagonalInverseBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

noncomputable def diagonalInverseCoordinates
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p)
    (y : M × M) : E :=
  (trivializationAt E (TangentSpace I) p (B.inv y)).2

def coordinateDomain
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) : Set (M × M) :=
  B.dom ∩ Prod.fst ⁻¹' (trivializationAt E (TangentSpace I) p).baseSet

omit [ConnectedSpace M] in
theorem diagonalInverseCoordinates_properties
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalInverseBranch (I := I) g hEnorm p) :
    IsOpen B.coordinateDomain ∧
      (p, p) ∈ B.coordinateDomain ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (diagonalInverseCoordinates B) B.coordinateDomain ∧
      ∀ y ∈ B.coordinateDomain,
        diagExp (I := I) g hEnorm (B.inv y) = y ∧
        (B.inv y).proj = y.1 ∧
        expMapIntrinsic (I := I) g hEnorm y.1 (B.inv y).snd = y.2 := by
  let e := trivializationAt E (TangentSpace I) p
  have hopen : IsOpen B.coordinateDomain :=
    B.hom.open_target.inter (e.open_baseSet.preimage continuous_fst)
  have hp : (p, p) ∈ B.coordinateDomain :=
    ⟨B.center_mem, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  have hsmooth : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
      (diagonalInverseCoordinates B) B.coordinateDomain := by
    intro y hy
    have hbranchAt : ContMDiffAt (I.prod I) I.tangent ∞ B.inv y :=
      (B.inv_contMDiffOn y hy.1).contMDiffAt (B.hom.open_target.mem_nhds hy.1)
    have hbase : (B.inv y).proj ∈ e.baseSet := by
      rw [B.proj_eq hy.1]
      exact hy.2
    have hreadAt : ContMDiffAt (I.prod I) 𝓘(ℝ, E) ∞
        (diagonalInverseCoordinates B) y := by
      have hreadAt' := ((e.contMDiffAt_iff (e.mem_source.2 hbase)).mp hbranchAt).2
      refine hreadAt'.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun _ => rfl
    exact hreadAt.contMDiffWithinAt
  refine ⟨hopen, hp, hsmooth, ?_⟩
  intro y hy
  exact ⟨B.right_inv hy.1, B.proj_eq hy.1, B.exp_eq hy.1⟩

section ChartCoordinates

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NeZero (Module.finrank ℝ E')]
variable {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M'] [ConnectedSpace M']
variable [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
variable [PseudoEMetricSpace M'] [IsRiemannianManifold I' M'] [CompleteSpace M']
  [IsContinuousRiemannianBundle E' (fun x : M' ↦ TangentSpace I' x)]

noncomputable def chartDiagonalInverseCoordinates
    {g : SmoothRiemannianMetric I' M'}
    {hEnorm : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖₊ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M'} (B : DiagonalInverseBranch (I := I') g hEnorm p)
    (c : NormalBallChart (I := I') p) (y : M' × M') : E' :=
  (c.tangentHome.symm (B.inv y)).2

def chartCoordinateDomain
    {g : SmoothRiemannianMetric I' M'}
    {hEnorm : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖₊ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M'} (B : DiagonalInverseBranch (I := I') g hEnorm p)
    (c : NormalBallChart (I := I') p) : Set (M' × M') :=
  B.dom ∩ Prod.fst ⁻¹' c.restrictBall.target

omit [ConnectedSpace M'] in
theorem chartDiagonalInverseCoordinates_properties
    {g : SmoothRiemannianMetric I' M'}
    {hEnorm : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖₊ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M'} (B : DiagonalInverseBranch (I := I') g hEnorm p)
    (c : NormalBallChart (I := I') p) :
    IsOpen (B.chartCoordinateDomain c) ∧
      (p, p) ∈ B.chartCoordinateDomain c ∧
      ContMDiffOn (I'.prod I') 𝓘(ℝ, E') ∞
        (B.chartDiagonalInverseCoordinates c) (B.chartCoordinateDomain c) ∧
      ∀ y ∈ B.chartCoordinateDomain c,
        diagExp (I := I') g hEnorm (B.inv y) = y ∧
        (B.inv y).proj = y.1 ∧
        expMapIntrinsic (I := I') g hEnorm y.1 (B.inv y).snd = y.2 := by
  have hopen : IsOpen (B.chartCoordinateDomain c) :=
    B.hom.open_target.inter (c.restrictBall.open_target.preimage continuous_fst)
  have hpTarget : p ∈ c.restrictBall.target := by
    refine ⟨0, ?_, ?_⟩
    · change (0 : E') ∈ Metric.ball 0 c.radius
      simpa only [Metric.mem_ball, dist_self] using c.radius_pos
    · simpa only [NormalBallChart.restrict_ball_apply] using c.map_zero
  have hp : (p, p) ∈ B.chartCoordinateDomain c :=
    ⟨B.center_mem, hpTarget⟩
  have hsmooth : ContMDiffOn (I'.prod I') 𝓘(ℝ, E') ∞
      (B.chartDiagonalInverseCoordinates c) (B.chartCoordinateDomain c) := by
    intro y hy
    have hbranchAt : ContMDiffAt (I'.prod I') I'.tangent ∞ B.inv y :=
      (B.inv_contMDiffOn y hy.1).contMDiffAt (B.hom.open_target.mem_nhds hy.1)
    have hinTarget : B.inv y ∈ c.tangentHome.target := by
      rw [c.tangentHome_target]
      change (B.inv y).proj ∈ c.restrictBall.target
      rw [B.proj_eq hy.1]
      exact hy.2
    have hcoordsAt : ContMDiffAt (I'.prod I') 𝓘(ℝ, E' × E') ∞
        (fun z => c.tangentHome.symm (B.inv z)) y :=
      (c.tangentHome_symm_contMDiffOn (B.inv y) hinTarget).contMDiffAt
        (c.tangentHome.open_target.mem_nhds hinTarget) |>.comp y hbranchAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcoordsAt
    have hreadAt : ContMDiffAt (I'.prod I') 𝓘(ℝ, E') ∞
        (B.chartDiagonalInverseCoordinates c) y := by
      have hreadAt' := contMDiffAt_snd.comp y hcoordsAt
      refine hreadAt'.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun _ => rfl
    exact hreadAt.contMDiffWithinAt
  refine ⟨hopen, hp, hsmooth, ?_⟩
  intro y hy
  exact ⟨B.right_inv hy.1, B.proj_eq hy.1, B.exp_eq hy.1⟩

end ChartCoordinates

end DiagonalInverseBranch
end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/DiagonalExponential/InverseCoordinates.lean ======
