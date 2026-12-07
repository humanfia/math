-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/LocalOrientationGenerator.lean, DifferentialGeometry/Topology/ThreeManifold/OrientedChartNeighborhood.lean, DifferentialGeometry/Topology/Homology/PositiveAffineNormalization.lean, DifferentialGeometry/Topology/ThreeManifold/ChartLocalOrientation.lean, DifferentialGeometry/Topology/ThreeManifold/LocalOrientationRealization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Homology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.EuclideanSimplexGenerator
import Submission.DG.Topology.ThreeManifold.LocalOrientation
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChartSimplexBlend
import Submission.DG.Topology.Manifold.Orientation
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeZero
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.Topology.Homology.SimplexDegreeNaturality
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/LocalOrientationGenerator.lean ======
section


noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem localOrientationClass_generator (o : TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • localOrientationClass o x) :=
  localOrientationClass_generator_of_euclideanStandardSimplex o x
    DifferentialGeometry.Topology.SimplexDegree.euclideanStandardSimplexClass_generator

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/LocalOrientationGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/OrientedChartNeighborhood.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

private theorem exists_orientation_adjustment (o : Orientation ℝ ThreeSpace (Fin 3)) :
    ∃ L : ThreeSpace ≃L[ℝ] ThreeSpace,
      Orientation.map (Fin 3) L.toLinearEquiv o = standardThreeOrientation := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b := b₀.adjustToOrientation o
  let L := (b.equiv b₀ (Equiv.refl (Fin 3))).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  have hb : b.orientation = o := b₀.orientation_adjustToOrientation o
  have he : b.map L.toLinearEquiv = b₀ := by
    change b.map (b.equiv b₀ (Equiv.refl (Fin 3))) = b₀
    simp
  rw [← hb, ← Module.Basis.orientation_map, he]
  rfl


theorem exists_open_orientedChartSimplex (o : TangentOrientationSection M) (p : M) :
    ∃ (e : OpenPartialHomeomorph M ThreeSpace) (U : Set M),
      IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, ∃ T : OrientedChartSimplex o y, T.chart = e := by
  have hp : p ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeModel) p
  obtain ⟨L, hL⟩ := exists_orientation_adjustment
    (Orientation.map (Fin 3) (tangentChartEquiv M p p hp) (o.orientation p))
  obtain ⟨U, hUopen, hpU, hU, hconst⟩ := o.locally_constant p p hp
  let e₀ := chartAt ThreeSpace p
  let e : OpenPartialHomeomorph M ThreeSpace :=
    e₀.trans L.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e, U, hUopen, hpU, fun y hy => ?_⟩
  have hy₀ : y ∈ e₀.source := hU hy
  have hyE : y ∈ e.source := by
    change y ∈ e₀.source ∩ e₀ ⁻¹' Set.univ
    exact ⟨hy₀, Set.mem_univ _⟩
  have hd₀ : MDifferentiableAt ThreeModel ThreeModel e₀ y :=
    mdifferentiableAt_extChartAt (I := ThreeModel) hy₀
  have hLd : HasMFDerivAt ThreeModel ThreeModel L (e₀ y)
      (L : ThreeSpace →L[ℝ] ThreeSpace) :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hd : MDifferentiableAt ThreeModel ThreeModel e y :=
    hLd.mdifferentiableAt.comp y hd₀
  have hD : (mfderiv ThreeModel ThreeModel e₀ y).toLinearMap =
      (tangentChartEquiv M p y (hU hy)).toLinearMap := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hy₀]
    rfl
  have hderiv : mfderiv ThreeModel ThreeModel e y =
      (L : ThreeSpace →L[ℝ] ThreeSpace).comp
        (mfderiv ThreeModel ThreeModel e₀ y) := by
    have h := mfderiv_comp y hLd.mdifferentiableAt hd₀
    change mfderiv ThreeModel ThreeModel e y = _ at h
    rw [hLd.mfderiv] at h
    exact h
  have hbij₀ : Function.Bijective (mfderiv ThreeModel ThreeModel e₀ y) := by
    change Function.Bijective (mfderiv ThreeModel ThreeModel e₀ y).toLinearMap
    rw [hD]
    exact (tangentChartEquiv M p y (hU hy)).bijective
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel e y) := by
    rw [hderiv]
    exact L.bijective.comp hbij₀
  have hlinear :
      LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e y).toLinearMap hbij =
        (tangentChartEquiv M p y (hU hy)).trans L.toLinearEquiv := by
    ext v
    change mfderiv ThreeModel ThreeModel e y v = L (tangentChartEquiv M p y (hU hy) v)
    rw [hderiv]
    exact congrArg L (DFunLike.congr_fun hD v)
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e y).toLinearMap hbij)
        (o.orientation y) = standardThreeOrientation := by
    refine (congrArg (fun f => Orientation.map (Fin 3) f (o.orientation y)) hlinear).trans ?_
    exact (DifferentialGeometry.VectorBundle.map_orientation_trans_between
      (tangentChartEquiv M p y (hU hy)) L.toLinearEquiv (o.orientation y)).symm.trans
        ((congrArg (Orientation.map (Fin 3) L.toLinearEquiv) (hconst y hy)).trans hL)
  obtain ⟨r, hr, hins⟩ := compact_family_small_scaling positiveTetrahedron
    e.open_target (e.map_source hyE)
  have hins' : ∀ q : Convexity.StdSimplex ℝ (Fin 4),
      e y + r • positiveTetrahedron q ∈ e.target :=
    hins r ⟨hr.le, le_rfl⟩
  exact ⟨{
    chart := e
    center_mem := hyE
    differentiableAt := hd
    derivative_bijective := hbij
    positive := hpositive
    radius := r
    radius_pos := hr
    simplex_inside := hins' }, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/OrientedChartNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/PositiveAffineNormalization.lean ======
section


noncomputable section

open ContinuousMap Set

namespace DifferentialGeometry.Topology

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

theorem integralRelativeHomologyMap_smul_pos_eq_id (n : ℕ) {r : ℝ} (hr : 0 < r) :
    integralRelativeHomologyMap n
      (⟨fun x : E => r • x, continuous_const.smul continuous_id⟩ : C(E, E))
      (show MapsTo (fun x : E => r • x) ({0}ᶜ : Set E) ({0}ᶜ : Set E) from
        fun _ hx hz => hx ((smul_eq_zero.mp hz).resolve_left hr.ne')) = LinearMap.id := by
  let f : C(E, E) := ⟨fun x => r • x, continuous_const.smul continuous_id⟩
  let U : Set E := {0}ᶜ
  have hp : MapsTo f U U :=
    fun _ hx hz => hx ((smul_eq_zero.mp hz).resolve_left hr.ne')
  have hcoef (t : unitInterval) : 0 < (1 - (t : ℝ)) + (t : ℝ) * r := by
    have h := (show Convex ℝ (Ioi (0 : ℝ)) from convex_Ioi 0)
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)) hr
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    simpa only [smul_eq_mul, mul_one, mem_Ioi] using h
  let H : (singularPairRestriction (ContinuousMap.id E) (fun _ hx => hx)).Homotopy
      (singularPairRestriction f hp) :=
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * r) • (p.2 : E),
        fun hz => p.2.property ((smul_eq_zero.mp hz).resolve_left (hcoef p.1).ne')⟩
      continuous_toFun := by
        exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        simp [singularPairRestriction]
      map_one_left := by
        intro x
        apply Subtype.ext
        simp [singularPairRestriction, f] }
  have heq : integralRelativeHomologyMap n f hp =
      integralRelativeHomologyMap n (ContinuousMap.id E) (fun _ hx => hx) := by
    cases n with
    | zero =>
      exact integralRelativeHomologyMap_zero_eq_of_joined f (ContinuousMap.id E) U U hp
        (fun _ hx => hx) (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
    | succ n =>
      let := integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) E
      exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n
        (ContinuousMap.id E) f U U (fun _ hx => hx) hp ⟨H⟩).symm
  exact heq.trans (integralRelativeHomologyMap_id n U)

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem integralRelativeHomologyMap_smul_sub_eq_sub (n : ℕ) (a : E) {r : ℝ} (hr : 0 < r) :
    integralRelativeHomologyMap n
      (toContinuousMap ((Homeomorph.addRight (-a)).trans (Homeomorph.smulOfNeZero r hr.ne')))
      (show MapsTo (fun x : E => r • (x + -a)) ({a}ᶜ : Set E) ({0}ᶜ : Set E) from
        fun _ hx hz => hx (sub_eq_zero.mp (by
          simpa only [sub_eq_add_neg] using (smul_eq_zero.mp hz).resolve_left hr.ne'))) =
      integralRelativeHomologyMap n (toContinuousMap (Homeomorph.addRight (-a)))
        (show MapsTo (fun x : E => x + -a) ({a}ᶜ : Set E) ({0}ᶜ : Set E) from
          fun _ hx => by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hx) := by
  let f := toContinuousMap (Homeomorph.addRight (-a))
  let g : C(E, E) := ⟨fun x => r • x, continuous_const.smul continuous_id⟩
  have hf : MapsTo f ({a}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx
    simpa [f, sub_eq_add_neg] using sub_ne_zero.mpr hx
  have hg : MapsTo g ({0}ᶜ : Set E) ({0}ᶜ : Set E) :=
    fun _ hx hz => hx ((smul_eq_zero.mp hz).resolve_left hr.ne')
  change integralRelativeHomologyMap n (g.comp f) (hg.comp hf) =
    integralRelativeHomologyMap n f hf
  rw [integralRelativeHomologyMap_comp n f g hf hg]
  rw [show integralRelativeHomologyMap n g hg = LinearMap.id from
    integralRelativeHomologyMap_smul_pos_eq_id n hr]
  exact LinearMap.id_comp _

end

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/PositiveAffineNormalization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ChartLocalOrientation.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Set ContinuousMap
open DifferentialGeometry.Topology
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph coordinateEquiv)
open scoped ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {o : TangentOrientationSection M} {x : M}

def OrientedChartSimplex.localHomologyNormalizationIso
    (S : OrientedChartSimplex o x) :
    integralLocalHomology 3 x ≅ integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have hx : x ∈ e.source := ⟨S.center_mem, Set.mem_univ _⟩
  let N : liftedSphereSpace.{u} 1 ≃ₜ liftedSphereSpace.{u} 1 :=
    (Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))
  have hN : N (e x) = 0 := by
    change S.radius⁻¹ • (e x - e x) = 0
    rw [sub_self, smul_zero]
  exact integralLocalHomologyOpenPartialHomeomorphIso 3 e x hx ≪≫
    integralRelativeHomologyHomeomorphIso 3 N ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
      (fun _ hy heq => hy (N.injective (heq.trans hN.symm)))
      (fun y hy heq => hy ((N.apply_symm_apply y).symm.trans ((congrArg N heq).trans hN)))

theorem OrientedChartSimplex.localHomologyNormalizationIso_localOrientationClass
    (S : OrientedChartSimplex o x) :
    S.localHomologyNormalizationIso.hom.hom (localOrientationClass o x) =
      euclideanStandardSimplexClass.{u} := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have hx : x ∈ e.source := ⟨S.center_mem, Set.mem_univ _⟩
  let σ := S.simplex.comp
    ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩
  have hσsource : ∀ q : coordinateSet ℝ (Fin 4), σ q ∈ e.source :=
    fun q => ⟨S.chart.map_target (S.simplex_inside _), Set.mem_univ _⟩
  have hσ : ∀ (i : Fin 4) (q : coordinateSet ℝ (Fin 3)),
      σ (SimplexDegree.orientedSimplexFace i q) ≠ x := by
    intro i q heq
    let t := (coordinateHomeomorph ℝ _).symm (SimplexDegree.orientedSimplexFace i q)
    have h := congrArg S.chart heq
    change S.chart (S.chart.symm (S.chart x + S.radius • positiveTetrahedron t)) =
      S.chart x at h
    rw [S.chart.right_inv (S.simplex_inside t)] at h
    have hs : S.radius • positiveTetrahedron t = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    apply SimplexDegree.standardTetrahedronSimplex_face_ne_zero.{u} i q
    exact congrArg ULift.up ((smul_eq_zero.mp hs).resolve_left (ne_of_gt S.radius_pos))
  have hσround :
      σ.comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ = S.simplex := by
    ext q
    rfl
  have hclass : localOrientationClass o x = SimplexDegree.simplexLocalClass x σ hσ := by
    rw [← localOrientationClass_spec o x S]
    unfold SimplexDegree.simplexLocalClass SimplexDegree.integralSimplexChain
    simp only [hσround]
    rfl
  let σE : C(coordinateSet ℝ (Fin 4), liftedSphereSpace.{u} 1) :=
    ⟨fun q => e (σ q), e.continuousOn.comp_continuous σ.continuous hσsource⟩
  have hσE : ∀ (i : Fin 4) (q : coordinateSet ℝ (Fin 3)),
      σE (SimplexDegree.orientedSimplexFace i q) ≠ e x :=
    fun i q h => hσ i q (e.injOn (hσsource _) hx h)
  let N : liftedSphereSpace.{u} 1 ≃ₜ liftedSphereSpace.{u} 1 :=
    (Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))
  have hN : N (e x) = 0 := by
    change S.radius⁻¹ • (e x - e x) = 0
    rw [sub_self, smul_zero]
  have hNmap : MapsTo N ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) :=
    fun _ hy heq => hy (N.injective (heq.trans hN.symm))
  have hNinv : MapsTo N.symm ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
      ({e x}ᶜ : Set (liftedSphereSpace.{u} 1)) :=
    fun y hy heq => hy ((N.apply_symm_apply y).symm.trans ((congrArg N heq).trans hN))
  change (integralRelativeHomologyHomeomorphIso 3 N _ _ hNmap hNinv).hom.hom
    ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x hx).hom.hom
      (localOrientationClass o x)) = _
  rw [hclass,
    SimplexDegree.integralLocalHomologyOpenPartialHomeomorphIso_simplexLocalClass
      e x hx σ hσsource hσ]
  change (integralRelativeHomologyHomeomorphIso 3 N _ _ hNmap hNinv).hom.hom
    (SimplexDegree.simplexLocalClass (e x) σE hσE) = _
  change integralRelativeHomologyMap 3 (⟨N, N.continuous⟩ : C(liftedSphereSpace.{u} 1, liftedSphereSpace.{u} 1)) hNmap
    (SimplexDegree.simplexLocalClass (e x) σE hσE) = _
  rw [SimplexDegree.integralRelativeHomologyMap_simplexLocalClass]
  have hσN : (⟨N, N.continuous⟩ : C(liftedSphereSpace.{u} 1, liftedSphereSpace.{u} 1)).comp σE =
      SimplexDegree.standardTetrahedronSimplex := by
    apply ContinuousMap.ext
    intro q
    let t := (coordinateHomeomorph ℝ _).symm q
    change (ULift.up (S.radius⁻¹ •
      (S.chart (S.chart.symm (S.chart x + S.radius • positiveTetrahedron t)) - S.chart x)) :
      liftedSphereSpace.{u} 1) = ULift.up (positiveTetrahedron t)
    rw [S.chart.right_inv (S.simplex_inside t), add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (ne_of_gt S.radius_pos), one_smul]
  simp only [hσN]
  unfold SimplexDegree.simplexLocalClass SimplexDegree.integralSimplexChain
    euclideanStandardSimplexClass simplexLocalClass
  congr 1


theorem OrientedChartSimplex.localOrientationClass_chart_normalization
    (S : OrientedChartSimplex o x) :
    let e := S.chart.trans
      (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
    let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
    integralRelativeHomologyMap 3 (toContinuousMap (Homeomorph.addRight (-(e x))))
      (show MapsTo (Homeomorph.addRight (-(e x))) ({e x}ᶜ : Set (liftedSphereSpace.{u} 1))
        ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x
        (show x ∈ e.source from ⟨S.center_mem, Set.mem_univ _⟩)).hom.hom
        (localOrientationClass o x)) = euclideanStandardSimplexClass.{u} := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let e := S.chart.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  have h := S.localHomologyNormalizationIso_localOrientationClass
  change integralRelativeHomologyMap 3
    (toContinuousMap ((Homeomorph.addRight (-(e x))).trans
      (Homeomorph.smulOfNeZero S.radius⁻¹ (inv_ne_zero (ne_of_gt S.radius_pos)))))
    (show MapsTo (fun y : liftedSphereSpace.{u} 1 => S.radius⁻¹ • (y - e x))
      ({e x}ᶜ : Set (liftedSphereSpace.{u} 1)) ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from
      fun _ hy hz => hy (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
        (inv_ne_zero (ne_of_gt S.radius_pos)))))
    ((integralLocalHomologyOpenPartialHomeomorphIso 3 e x
      (show x ∈ e.source from ⟨S.center_mem, Set.mem_univ _⟩)).hom.hom
      (localOrientationClass o x)) = _ at h
  rw [integralRelativeHomologyMap_smul_sub_eq_sub 3 (e x) (inv_pos.mpr S.radius_pos)] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ChartLocalOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/LocalOrientationRealization.lean ======
section


noncomputable section
open CategoryTheory CategoryTheory.Limits Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

omit [T2Space M] in
private theorem localOrientationClass_chart_normalization_of_chart_eq
    {o : TangentOrientationSection M} {x : M} (S : OrientedChartSimplex o x) (e : OpenPartialHomeomorph M ThreeSpace)
    (he : S.chart = e) (hx : x ∈ e.source) :
    let eU := e.trans
      (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
    let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
    integralRelativeHomologyMap 3 (toContinuousMap (Homeomorph.subRight (eU x)))
      (show MapsTo (Homeomorph.subRight (eU x)) ({eU x}ᶜ : Set (liftedSphereSpace.{u} 1))
        ({0}ᶜ : Set (liftedSphereSpace.{u} 1)) from fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso 3 eU x
        (show x ∈ eU.source from ⟨hx, Set.mem_univ _⟩)).hom.hom
        (localOrientationClass o x)) = euclideanStandardSimplexClass.{u} := by
  subst e
  exact S.localOrientationClass_chart_normalization


private theorem localOrientationClass_locally_realized_of_chart_neighborhood
    (o : TangentOrientationSection M) (p : M)
    (e : OpenPartialHomeomorph M ThreeSpace) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U)
    (hchart : ∀ y ∈ U, ∃ S : OrientedChartSimplex o y, S.chart = e) :
    ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
      ∃ a : integralRelativeHomology 3 Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap 3 (ContinuousMap.id M)
          (show Lᶜ ⊆ ({y}ᶜ : Set M) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = localOrientationClass o y := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  let eU := e.trans
    (Homeomorph.ulift (X := ThreeSpace) : liftedSphereSpace.{u} 1 ≃ₜ ThreeSpace).symm.toOpenPartialHomeomorph
  obtain ⟨S, hS⟩ := hchart p hpU
  have hp : p ∈ eU.source := by
    exact ⟨hS ▸ S.center_mem, Set.mem_univ _⟩
  obtain ⟨K, hKs, hK, hpK, a, ha, _⟩ := exists_compact_chart_neighborhood_class 3 eU p hp
    euclideanStandardSimplexClass.{u}
  obtain ⟨L, hL, hpL, hLU⟩ := exists_compact_between isCompact_singleton
    (isOpen_interior.inter hU) (singleton_subset_iff.mpr ⟨hpK, hpU⟩)
  have hLK : L ⊆ K := hLU.trans (inter_subset_left.trans interior_subset)
  let hKL : MapsTo (ContinuousMap.id M) Kᶜ Lᶜ := compl_subset_compl.mpr hLK
  let b := integralRelativeHomologyMap 3 (ContinuousMap.id M) hKL a
  refine ⟨L, hL, hpL (mem_singleton p), b, ?_⟩
  intro y hy
  obtain ⟨T, hT⟩ := hchart y (hLU hy).2
  let J := integralLocalHomologyOpenPartialHomeomorphIso 3 eU y (hKs (hLK hy))
  let Z := integralRelativeHomologyHomeomorphIso 3 (Homeomorph.subRight (eU y))
    ({eU y}ᶜ : Set (liftedSphereSpace.{u} 1)) ({0}ᶜ : Set (liftedSphereSpace.{u} 1))
    (fun _ hz => sub_ne_zero.mpr hz)
    (fun z hz heq => by
      apply hz
      change z + eU y = eU y at heq
      exact add_right_cancel (heq.trans (zero_add _).symm))
  apply (J ≪≫ Z).toLinearEquiv.injective
  change Z.hom.hom (J.hom.hom _) = Z.hom.hom (J.hom.hom (localOrientationClass o y))
  have hpoint := localOrientationClass_chart_normalization_of_chart_eq T e hT
    (show y ∈ e.source from (hKs (hLK hy)).1)
  rw [show Z.hom.hom (J.hom.hom (localOrientationClass o y)) =
    euclideanStandardSimplexClass.{u} from hpoint]
  let hLy : MapsTo (ContinuousMap.id M) Lᶜ ({y}ᶜ : Set M) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hy)
  have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp 3
    (ContinuousMap.id M) (ContinuousMap.id M) hKL hLy) a
  exact (congrArg (fun c => Z.hom.hom (J.hom.hom c)) hcomp.symm).trans (ha y (hLK hy))

theorem localOrientationClass_locally_realized (o : TangentOrientationSection M) (p : M) :
    ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
      ∃ a : integralRelativeHomology 3 Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap 3 (ContinuousMap.id M)
          (show Lᶜ ⊆ ({y}ᶜ : Set M) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = localOrientationClass o y := by
  obtain ⟨e, U, hU, hpU, hchart⟩ := exists_open_orientedChartSimplex o p
  exact localOrientationClass_locally_realized_of_chart_neighborhood o p e U hU hpU hchart


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/LocalOrientationRealization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Homology.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable (X : Type u) [TopologicalSpace X]
variable {X} {Y : Type u} [TopologicalSpace Y]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
variable {o : TangentOrientationSection M} {x : M}

variable [hT2 : T2Space M] [hCompact : CompactSpace M]
include hT2 hCompact

theorem exists_unique_fundamentalClass (o : TangentOrientationSection M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  let uliftChart := (Homeomorph.ulift (X := ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M ThreeSpace => e.trans uliftChart) ''
        atlas ThreeSpace M
      chartAt := fun x => (chartAt ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt ThreeSpace x, chart_mem_atlas ThreeSpace x, rfl⟩ }
  exact DifferentialGeometry.Topology.exists_unique_absolute_class_of_locally_realized_family
    (E := ULift.{u} ThreeSpace) 3
    (by rw [(ULift.moduleEquiv (R := ℝ) (M := ThreeSpace)).finrank_eq]; simp)
    (localOrientationClass o) (localOrientationClass_locally_realized o)

def fundamentalClass (o : TangentOrientationSection M) : IntegralHomology M 3 :=
  Classical.choose (exists_unique_fundamentalClass o)

theorem fundamentalClass_local (o : TangentOrientationSection M) (x : M) :
    absoluteToRelative M ({x}ᶜ) 3 (fundamentalClass o) = localOrientationClass o x :=
  (Classical.choose_spec (exists_unique_fundamentalClass o)).1 x

variable [hConnected : ConnectedSpace M]
include hConnected


theorem fundamentalClass_generator (o : TangentOrientationSection M) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let uliftChart := (Homeomorph.ulift (X := ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M ThreeSpace => e.trans uliftChart) ''
        atlas ThreeSpace M
      chartAt := fun x => (chartAt ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt ThreeSpace x, chart_mem_atlas ThreeSpace x, rfl⟩ }
  obtain ⟨a, _, hu, ha, _⟩ :=
    DifferentialGeometry.Topology.exists_unique_absolute_generator_of_locally_realized_family
      (E := ULift.{u} ThreeSpace) 3
      (by rw [(ULift.moduleEquiv (R := ℝ) (M := ThreeSpace)).finrank_eq]; simp)
      (localOrientationClass o) (localOrientationClass_generator o)
      (localOrientationClass_locally_realized o)
  rw [hu (fundamentalClass o) (fundamentalClass_local o)]
  exact ha

omit hT2 hCompact hConnected in
theorem exists_unique_fundamentalClass_of_exists (o : TangentOrientationSection M)
    (h : ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x)
    (hinj : ∃ x : M, Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  obtain ⟨x, hx⟩ := hinj
  exact hx (by rw [hz, hz'])

omit hConnected in
theorem fundamentalClass_generator_of (o : TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • localOrientationClass o x))
    (hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) := by
  let A : IntegralHomology M 3 →ₗ[ℤ] LocalIntegralHomology M x 3 :=
    (absoluteToRelative M ({x}ᶜ) 3).hom
  have hA : ∀ z : ℤ, A (z • fundamentalClass o) = z • localOrientationClass o x := by
    intro z
    rw [map_zsmul, fundamentalClass_local]
  constructor
  · intro a b hab
    apply hlocal.injective
    have h := congrArg A hab
    rwa [hA, hA] at h
  · intro w
    obtain ⟨z, hz⟩ := hlocal.surjective (A w)
    exact ⟨z, hinj (hA z ▸ hz)⟩

def fundamentalClassEquiv (o : TangentOrientationSection M) :
    ℤ ≃ₗ[ℤ] IntegralHomology M 3 :=
  (AddEquiv.ofBijective
    ({ toFun := fun z : ℤ => z • fundamentalClass o
       map_zero' := zero_zsmul (fundamentalClass o)
       map_add' := fun z w => add_zsmul (fundamentalClass o) z w } :
      ℤ →+ IntegralHomology M 3)
    (fundamentalClass_generator o)).toIntLinearEquiv

@[simp] theorem fundamentalClassEquiv_one (o : TangentOrientationSection M) :
    fundamentalClassEquiv o 1 = fundamentalClass o := by
  change (1 : ℤ) • fundamentalClass o = fundamentalClass o
  exact one_smul ℤ (fundamentalClass o)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

def orientedDegree (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) : ℤ :=
  Classical.choose ((fundamentalClass_generator oN).surjective
    (integralHomologyMap 3 f (fundamentalClass oM)))

omit hConnected in
theorem orientedDegree_spec (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) :
    integralHomologyMap 3 f (fundamentalClass oM) =
      orientedDegree oM oN f • fundamentalClass oN :=
  (Classical.choose_spec ((fundamentalClass_generator oN).surjective
    (integralHomologyMap 3 f (fundamentalClass oM)))).symm

omit hConnected in
theorem orientedDegree_eq_iff (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) (d : ℤ) :
    orientedDegree oM oN f = d ↔
      integralHomologyMap 3 f (fundamentalClass oM) = d • fundamentalClass oN := by
  rw [orientedDegree_spec]
  exact (fundamentalClass_generator oN).injective.eq_iff.symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Homology.lean ======
