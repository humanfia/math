-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/LocalizationTransport.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/OrientationDegree.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealizationCriterion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationLocality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`; compile-time axiom-audit `run_cmd` block(s) replaced by a comment.
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Homology
import Submission.DG.Topology.Manifold.PuncturedConnected
import Submission.DG.Topology.Homology.ChainSupportCompact
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Submission.DG.Topology.Homology.SpherePuncture

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/LocalizationTransport.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Topology unitInterval

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem integralRelativeHomologyMap_absoluteToRelative_eq_of_homotopic_id
    (n : ℕ) (f : C(X, X)) {x y : X}
    (hf : MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set X))
    (hhom : f.Homotopic (.id X)) (w : integralSingularHomology n X) :
    integralRelativeHomologyMap n f hf (integralAbsoluteToRelative n ({x}ᶜ) w) =
      integralAbsoluteToRelative n ({y}ᶜ) w := by
  have h := congrArg
    (fun k : integralSingularHomology n X →ₗ[ℤ] integralRelativeHomology n ({y}ᶜ) => k w)
    (integralAbsoluteToRelative_natural n f hf)
  simp only [LinearMap.comp_apply] at h
  rw [← h, integralSingularHomologyMap_homotopic n hhom, integralSingularHomologyMap_id,
    LinearMap.id_apply]

theorem integralRelativeHomologyMap_id_of_mapsTo (n : ℕ) (A : Set X)
    (h : MapsTo (ContinuousMap.id X) A A) :
    integralRelativeHomologyMap n (ContinuousMap.id X) h = LinearMap.id := by
  unfold integralRelativeHomologyMap
  rw [integralRelativeChainMap_eq_id (ContinuousMap.id X) A h rfl,
    HomologicalComplex.homologyMap_id]
  rfl

theorem injective_integralRelativeHomologyMap_of_homeomorph (n : ℕ) (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (he : MapsTo e A B) (he' : MapsTo e.symm B A) :
    Function.Injective (integralRelativeHomologyMap n (⟨e, e.continuous⟩ : C(X, Y)) he) := by
  rw [← integralRelativeHomologyHomeomorphIso_hom n e A B he he']
  exact (integralRelativeHomologyHomeomorphIso n e A B he he').toLinearEquiv.injective

theorem homotopic_addRight_id (c : EuclideanSpace ℝ (Fin 3)) :
    (Homeomorph.addRight c : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3))).Homotopic
      (ContinuousMap.id _) := by
  let F : C(I × EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => (p.2 : EuclideanSpace ℝ (Fin 3)) + (1 - (p.1 : ℝ)) • c, by fun_prop⟩
  exact ⟨{ toContinuousMap := F
           map_zero_left := fun x => by simp [F]
           map_one_left := fun x => by simp [F] }⟩

theorem mapsTo_addRight_compl (a c : EuclideanSpace ℝ (Fin 3)) :
    MapsTo (Homeomorph.addRight c : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
      ({a}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ({(a + c)}ᶜ) :=
  fun _ hz h => hz (add_right_cancel h)

theorem integralRelativeHomologyMap_addRight_absoluteToRelative
    (n : ℕ) (a c : EuclideanSpace ℝ (Fin 3))
    (w : integralSingularHomology n (EuclideanSpace ℝ (Fin 3))) :
    integralRelativeHomologyMap n
        (Homeomorph.addRight c : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
        (mapsTo_addRight_compl a c)
        (integralAbsoluteToRelative n ({a}ᶜ) w) =
      integralAbsoluteToRelative n ({(a + c)}ᶜ) w :=
  integralRelativeHomologyMap_absoluteToRelative_eq_of_homotopic_id n _ _
    (homotopic_addRight_id c) w

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/LocalizationTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/OrientationDegree.lean ======
section


noncomputable section
open Bundle Manifold Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff Simplicial
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N]

private theorem orientation_map_comp_native
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℝ A] [Module ℝ B] [Module ℝ C]
    (a : A ≃ₗ[ℝ] B) (b : B ≃ₗ[ℝ] C) (o : Orientation ℝ A (Fin 3)) :
    Orientation.map (Fin 3) b (Orientation.map (Fin 3) a o) =
      Orientation.map (Fin 3) (a.trans b) o := by
  induction o using Quotient.inductionOn with
  | h o => rfl

theorem orientedChartSimplex_map
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e)
    (x : M) (S : OrientedChartSimplex oM x) :
    ∃ S' : OrientedChartSimplex oN (e x), S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex := by
  let chart : OpenPartialHomeomorph N ThreeSpace :=
    e.symm.toHomeomorph.toOpenPartialHomeomorph.trans S.chart
  have hchart : MDifferentiableAt ThreeModel ThreeModel chart (e x) := by
    have h := S.differentiableAt.comp_of_eq (e x)
      (e.symm.contMDiff.contMDiffAt.mdifferentiableAt (by decide)) (e.symm_apply_apply x)
    exact h
  obtain ⟨hebij, hepositive⟩ := he.2 x
  have hcomp : mfderiv ThreeModel ThreeModel S.chart x =
      (mfderiv ThreeModel ThreeModel chart (e x)).comp
        (mfderiv ThreeModel ThreeModel e x) := by
    have h := mfderiv_comp x hchart
      (e.contMDiff.contMDiffAt.mdifferentiableAt (by decide))
    have hfun : (fun z : M => chart (e z)) = S.chart := by
      funext z
      change S.chart (e.symm (e z)) = S.chart z
      rw [e.symm_apply_apply]
    change mfderiv ThreeModel ThreeModel (fun z : M => chart (e z)) x = _ at h
    rw [hfun] at h
    exact h
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel chart (e x)) := by
    apply (Function.Bijective.of_comp_iff _ hebij).mp
    change Function.Bijective ((mfderiv ThreeModel ThreeModel chart (e x)).comp
      (mfderiv ThreeModel ThreeModel e x))
    rw [← hcomp]
    exact S.derivative_bijective
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij)
        (oN.orientation (e x)) = standardThreeOrientation := by
    unfold PreservesTangentOrientationAt at hepositive
    have hlinear :
        (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e x).toLinearMap hebij).trans
          (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij) =
        LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel S.chart x).toLinearMap
          S.derivative_bijective := by
      ext v
      exact (DFunLike.congr_fun hcomp v).symm
    let a := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e x).toLinearMap hebij
    let b := LinearEquiv.ofBijective
      (mfderiv ThreeModel ThreeModel chart (e x)).toLinearMap hbij
    exact (congrArg (Orientation.map (Fin 3) b) hepositive.symm).trans
      ((orientation_map_comp_native a b (oM.orientation x)).trans
        ((congrArg (fun f => Orientation.map (Fin 3) f (oM.orientation x)) hlinear).trans
          S.positive))
  let S' : OrientedChartSimplex oN (e x) :=
    { chart := chart
      center_mem := by
        change e x ∈ Set.univ ∩ (fun y => e.symm y) ⁻¹' S.chart.source
        refine ⟨Set.mem_univ _, ?_⟩
        change e.symm (e x) ∈ S.chart.source
        simpa only [e.symm_apply_apply] using S.center_mem
      differentiableAt := hchart
      derivative_bijective := hbij
      positive := hpositive
      radius := S.radius
      radius_pos := S.radius_pos
      simplex_inside := by
        intro q
        change S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q ∈
          S.chart.target ∩ S.chart.symm ⁻¹' Set.univ
        exact ⟨by simpa only [e.symm_apply_apply] using S.simplex_inside q, Set.mem_univ _⟩ }
  refine ⟨S', ?_⟩
  ext q
  change e (S.chart.symm (S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q)) =
    e (S.chart.symm (S.chart x + S.radius • positiveTetrahedron q))
  rw [e.symm_apply_apply]

omit [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N] in
private theorem degree_simplex_chain_map (f : C(M, N)) {n : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), M)) :
    singularSimplexChain s ≫ (integralChainsFunctor.map (TopCat.ofHom f)).f n =
      singularSimplexChain (f.comp s) := by
  exact SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of M))
    (TopCat.toSSet.obj (TopCat.of N)) (TopCat.toSSet.map (TopCat.ofHom f))
    integralCoefficients ((TopCat.toSSetObjEquiv (TopCat.of M) (.op ⦋n⦌)).symm s)

omit [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N] in
private theorem diffeomorph_punctured_mapsTo (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M) :
    Set.MapsTo e ({x}ᶜ) ({e x}ᶜ) := by
  intro z hz
  exact fun h => hz (e.injective h)

private theorem local_simplex_chain_natural
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M)
    (S : OrientedChartSimplex oM x) (S' : OrientedChartSimplex oN (e x))
    (hS : S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex) :
    S.relativeChain ≫ (relativeIntegralChainMap ⟨e, e.continuous⟩ ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x)).f 3 = S'.relativeChain := by
  let F := integralChainsFunctor.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(M, N)))
  let G := relativeIntegralChainMap (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
    (diffeomorph_punctured_mapsTo e x)
  have hc : cokernel.π (subspaceChainInclusion M ({x}ᶜ)) ≫ G =
      F ≫ cokernel.π (subspaceChainInclusion N ({e x}ᶜ)) := cokernel.π_desc _ _ _
  have hc3 := congrArg (fun k => k.f 3) hc
  change (cokernel.π (subspaceChainInclusion M ({x}ᶜ))).f 3 ≫ G.f 3 =
    F.f 3 ≫ (cokernel.π (subspaceChainInclusion N ({e x}ᶜ))).f 3 at hc3
  unfold OrientedChartSimplex.relativeChain
  rw [Category.assoc, hc3, ← Category.assoc]
  change (singularSimplexChain S.simplex ≫
    (integralChainsFunctor.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(M, N)))).f 3) ≫ _ = _
  rw [degree_simplex_chain_map, ← hS]

private theorem local_simplex_class_natural
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M)
    (S : OrientedChartSimplex oM x) (S' : OrientedChartSimplex oN (e x))
    (hS : S'.simplex = (⟨e, e.continuous⟩ : C(M, N)).comp S.simplex) :
    relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x) S.localClass = S'.localClass := by
  let F := relativeIntegralChainMap (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
    (diffeomorph_punctured_mapsTo e x)
  have hc :
      (RelativeIntegralChains M ({x}ᶜ)).liftCycles S.relativeChain 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) S.relativeChain_boundary ≫
        (RelativeIntegralChains M ({x}ᶜ)).homologyπ 3 ≫ HomologicalComplex.homologyMap F 3 =
      (RelativeIntegralChains N ({e x}ᶜ)).liftCycles S'.relativeChain 2
        ((ComplexShape.down ℕ).next_eq' (by rfl)) S'.relativeChain_boundary ≫
        (RelativeIntegralChains N ({e x}ᶜ)).homologyπ 3 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    apply congrArg (fun k : integralCoefficients ⟶ (RelativeIntegralChains N ({e x}ᶜ)).cycles 3 =>
      k ≫ (RelativeIntegralChains N ({e x}ᶜ)).homologyπ 3)
    apply (cancel_mono ((RelativeIntegralChains N ({e x}ᶜ)).iCycles 3)).1
    simp only [HomologicalComplex.liftCycles_i]
    exact local_simplex_chain_natural oM oN e x S S' hS
  exact congrArg (fun k : integralCoefficients ⟶ LocalIntegralHomology N (e x) 3 => k (ULift.up 1)) hc


theorem localOrientationClass_natural_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) (x : M) :
    relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x) (localOrientationClass oM x) =
      localOrientationClass oN (e x) := by
  obtain ⟨S⟩ := exists_orientedChartSimplex oM x
  obtain ⟨S', hS⟩ := orientedChartSimplex_map oM oN e he x S
  rw [← localOrientationClass_spec oM x S, ← localOrientationClass_spec oN (e x) S']
  exact local_simplex_class_natural oM oN e x S S' hS

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]


theorem fundamentalClass_natural_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) :
    integralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) (fundamentalClass oM) =
      fundamentalClass oN := by
  apply (exists_unique_fundamentalClass oN).unique
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hc := absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, N))
      ({x}ᶜ) ({e x}ᶜ) (diffeomorph_punctured_mapsTo e x)
    have hv := congrArg (fun k : IntegralHomology M 3 ⟶ LocalIntegralHomology N (e x) 3 =>
      k (fundamentalClass oM)) hc
    have hn := localOrientationClass_natural_diffeomorph oM oN e he x
    change relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, N)) ({x}ᶜ) ({e x}ᶜ)
      (diffeomorph_punctured_mapsTo e x)
      (absoluteToRelative M ({x}ᶜ) 3 (fundamentalClass oM)) = _ at hv
    rw [fundamentalClass_local] at hv
    exact hv.symm.trans hn
  · exact fundamentalClass_local oN

variable [ConnectedSpace M] [ConnectedSpace N]

omit [ConnectedSpace M] in
theorem orientedDegree_diffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (he : PreservesTangentOrientation oM oN e) :
    orientedDegree oM oN (⟨e, e.continuous⟩ : C(M, N)) = 1 := by
  apply (orientedDegree_eq_iff oM oN (⟨e, e.continuous⟩ : C(M, N)) 1).mpr
  simpa only [one_smul] using fundamentalClass_natural_diffeomorph oM oN e he

omit [ConnectedSpace M] in
theorem integralHomologyMap_fundamentalClass_eq_iff_orientedDegree_eq_one
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N) (f : C(M, N)) :
    integralHomologyMap 3 f (fundamentalClass oM) = fundamentalClass oN ↔
      orientedDegree oM oN f = 1 := by
  rw [orientedDegree_eq_iff, one_smul]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/OrientationDegree.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealization.lean ======
section


noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def existsFundamentalClassAt (o : TangentOrientationSection M) (x : M) : Prop :=
  ∃ z : IntegralHomology M 3, absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x

def localClassRealizationLocallyConstant (o : TangentOrientationSection M) : Prop :=
  ∀ (z : IntegralHomology M 3) (x : M), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, (absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y ↔
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x)

theorem existsFundamentalClassAt_iff_mem_range (o : TangentOrientationSection M) (x : M) :
    existsFundamentalClassAt o x ↔
      localOrientationClass o x ∈ Set.range (absoluteToRelative M ({x}ᶜ) 3) :=
  Iff.rfl

theorem exists_fundamentalClassAt_iff_surjective (o : TangentOrientationSection M) (x : M)
    (hgen : Function.Surjective (fun z : ℤ => z • localOrientationClass o x)) :
    existsFundamentalClassAt o x ↔ Function.Surjective (absoluteToRelative M ({x}ᶜ) 3) := by
  constructor
  · rintro ⟨z, hz⟩ w
    obtain ⟨m, hm⟩ := hgen w
    exact ⟨m • z, by rw [map_zsmul, hz]; exact hm⟩
  · intro h
    exact h (localOrientationClass o x)

theorem existsFundamentalClassAt_of_forall (o : TangentOrientationSection M)
    (h : ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) (x : M) :
    existsFundamentalClassAt o x :=
  ⟨h.choose, h.choose_spec x⟩

theorem finite_realization_of_forall (o : TangentOrientationSection M)
    (h : ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) (F : Finset M) :
    ∃ z : IntegralHomology M 3, ∀ x ∈ F,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  ⟨h.choose, fun x _ => h.choose_spec x⟩

variable [ConnectedSpace M]

theorem exists_fundamentalClass_of_local_realization_at (o : TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) (h : existsFundamentalClassAt o x₀) :
    ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h
  let S : Set M := {x | absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hconst⟩ := hprop z x
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => (hconst y hy).mpr hx
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hconst⟩ := hprop z x
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy hyS => hx ((hconst y hy).mp hyS)
  have hSuniv : S = univ := IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨x₀, hz⟩
  refine ⟨z, fun x => ?_⟩
  have : x ∈ S := by rw [hSuniv]; trivial
  exact this

theorem exists_fundamentalClass_of_local_realization (o : TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : ∀ x : M, existsFundamentalClassAt o x) :
    ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_fundamentalClass_of_local_realization_at o hprop x₀ (h x₀)

theorem exists_fundamentalClass_of_finite_realization (o : TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : ∀ F : Finset M, ∃ z : IntegralHomology M 3, ∀ x ∈ F,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) :
    ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h {x₀}
  exact exists_fundamentalClass_of_local_realization_at o hprop x₀
    ⟨z, hz x₀ (Finset.mem_singleton_self x₀)⟩

theorem finite_realization_iff_existsFundamentalClassAt (o : TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) :
    (∀ F : Finset M, ∃ z : IntegralHomology M 3, ∀ x ∈ F,
        absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x) ↔
      existsFundamentalClassAt o x₀ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h {x₀}
    exact ⟨z, hz x₀ (Finset.mem_singleton_self x₀)⟩
  · intro h
    exact finite_realization_of_forall o
      (exists_fundamentalClass_of_local_realization_at o hprop x₀ h)

theorem exists_unique_fundamentalClass_of_local_realization (o : TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) (h : existsFundamentalClassAt o x₀)
    (hinj : Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_exists o
    (exists_fundamentalClass_of_local_realization_at o hprop x₀ h) ⟨x₀, hinj⟩

omit [ConnectedSpace M] in
theorem exists_unique_fundamentalClass_of_exists_of_subsingleton
    (o : TangentOrientationSection M) (x : M)
    (h : ∃ z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hsub : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3)) :
    ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y :=
  exists_unique_fundamentalClass_of_exists o h
    ⟨x, absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub⟩

omit [ConnectedSpace M] in
theorem fundamentalClass_generator_of_subsingleton [T2Space M] [CompactSpace M]
    (o : TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • localOrientationClass o x))
    (hsub : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) :=
  fundamentalClass_generator_of o x hlocal
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassFrontier.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def noncompactThreeManifoldTopHomologyVanishing : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    [ConnectedSpace X] [NoncompactSpace X], Subsingleton (IntegralHomology X 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]

omit [IsManifold ThreeModel ∞ M] in
theorem not_isOpen_singleton_of_chartedSpace (x : M) : ¬ IsOpen ({x} : Set M) := by
  intro hopen
  have hx : x ∈ (chartAt ThreeSpace x).source := mem_chart_source ThreeSpace x
  have hmem : (chartAt ThreeSpace x) '' ({x} : Set M) ∈ 𝓝 ((chartAt ThreeSpace x) x) :=
    (chartAt ThreeSpace x).image_mem_nhds hx (hopen.mem_nhds rfl)
  rw [image_singleton] at hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨v, hv⟩ : ∃ v : ThreeSpace, v ≠ 0 := exists_ne 0
  let c : ℝ := r / (2 * (‖v‖ + 1))
  have hcpos : 0 < c := by positivity
  have hcle : c * ‖v‖ < r := by
    have h1 : c * (‖v‖ + 1) = r / 2 := by
      simp only [c]
      field_simp
    nlinarith [norm_nonneg v]
  have hmem2 : (chartAt ThreeSpace x) x + c • v ∈
      Metric.ball ((chartAt ThreeSpace x) x) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (chartAt ThreeSpace x) x + c • v - (chartAt ThreeSpace x) x = c • v := by
      simp
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    exact hcle
  have hne : (chartAt ThreeSpace x) x + c • v ≠ (chartAt ThreeSpace x) x := by
    intro h
    have hzero : c • v = 0 := by
      have h2 := congrArg (fun z => z - (chartAt ThreeSpace x) x) h
      simpa only [add_sub_cancel_left, sub_self] using h2
    rcases smul_eq_zero.mp hzero with h' | h'
    · exact hcpos.ne' h'
    · exact hv h'
  exact hne (mem_singleton_iff.mp (hball hmem2))

omit [IsManifold ThreeModel ∞ M] in
theorem not_isCompact_compl_singleton [T2Space M] (x : M) : ¬ IsCompact ({x}ᶜ : Set M) :=
  fun hK => not_isOpen_singleton_of_chartedSpace x (isClosed_compl_iff.mp hK.isClosed)

omit [IsManifold ThreeModel ∞ M] in
theorem noncompactSpace_compl_singleton [T2Space M] (x : M) :
    NoncompactSpace ({x}ᶜ : Set M) := by
  refine ⟨fun hc => ?_⟩
  have hrange : Subtype.val '' (univ : Set ↥({x}ᶜ : Set M)) = ({x}ᶜ : Set M) := by
    ext y
    constructor
    · rintro ⟨z, -, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  have hK : IsCompact ({x}ᶜ : Set M) := by
    rw [← hrange]
    exact hc.image continuous_subtype_val
  exact not_isCompact_compl_singleton x hK

omit [IsManifold ThreeModel ∞ M] in
theorem connectedSpace_compl_singleton [ConnectedSpace M] (x : M) :
    ConnectedSpace ({x}ᶜ : Set M) := by
  have hdim : 1 < Module.rank ℝ ThreeSpace := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := ThreeSpace)]
    norm_num
  exact isConnected_iff_connectedSpace.mp
    (ChartedSpace.isPathConnected_compl_singleton (E := ThreeSpace) hdim x).isConnected

theorem subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
    [ConnectedSpace M] [T2Space M] (h : noncompactThreeManifoldTopHomologyVanishing.{u})
    (x : M) : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3) := by
  let U : TopologicalSpace.Opens M := ⟨({x}ᶜ : Set M), isClosed_singleton.isOpen_compl⟩
  have hconn : ConnectedSpace U := connectedSpace_compl_singleton (M := M) x
  have hnonc : NoncompactSpace U := noncompactSpace_compl_singleton (M := M) x
  exact h U

theorem exists_unique_fundamentalClass_of_surjective_and_injective
    (o : TangentOrientationSection M)
    [ConnectedSpace M] (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (hinj : Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_local_realization o hprop x₀
    (hsurj (localOrientationClass o x₀)) hinj

theorem exists_unique_fundamentalClass_of_noncompactThreeManifoldTopHomologyVanishing
    (o : TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        h x₀))

theorem exists_fundamentalClass_generator_of_surjective_and_injective
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • localOrientationClass o x₀))
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (hinj : Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃ z : IntegralHomology M 3,
      (∀ y : M, absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) := by
  obtain ⟨z, hz, -⟩ :=
    exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj hinj
  refine ⟨z, hz, ?_, ?_⟩
  · intro a b hab
    refine hlocal.injective ?_
    have h := congrArg (absoluteToRelative M ({x₀}ᶜ) 3) hab
    simpa only [map_zsmul, hz x₀] using h
  · intro w
    obtain ⟨k, hk⟩ := hlocal.surjective (absoluteToRelative M ({x₀}ᶜ) 3 w)
    exact ⟨k, hinj (by rw [map_zsmul, hz x₀]; exact hk)⟩

theorem exists_fundamentalClass_generator_of_noncompactThreeManifoldTopHomologyVanishing
    (o : TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • localOrientationClass o x₀))
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃ z : IntegralHomology M 3,
      (∀ y : M, absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) :=
  exists_fundamentalClass_generator_of_surjective_and_injective o hprop x₀ hlocal hsurj
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        h x₀))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealizationCriterion.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X]

theorem subsingleton_integralSingularHomology_succ_iff_forall_isCompact_subset (n : ℕ) :
    Subsingleton (integralSingularHomology (n + 1) X) ↔
      ∀ K : Set X, IsCompact K → ∃ U : Set X, K ⊆ U ∧
        Subsingleton (integralSingularHomology (n + 1) U) := by
  constructor
  · intro h K _
    refine ⟨univ, subset_univ K, ?_⟩
    exact ⟨fun a b => (integralSingularHomologyHomotopyEquiv (n + 1)
      (Homeomorph.Set.univ X).toHomotopyEquiv).injective (Subsingleton.elim _ _)⟩
  · exact integralSingularHomology_succ_subsingleton_of_forall_isCompact_subset n

theorem subsingleton_integralSingularHomology_succ_of_isCompact_subset_contractible
    (n : ℕ) (h : ∀ K : Set X, IsCompact K →
      ∃ U : Set X, K ⊆ U ∧ ContractibleSpace U) :
    Subsingleton (integralSingularHomology (n + 1) X) :=
  integralSingularHomology_succ_subsingleton_of_forall_isCompact_subset n fun K hK => by
    obtain ⟨U, hKU, hU⟩ := h K hK
    exact ⟨U, hKU, integralSingularHomology_subsingleton_of_contractible (n + 1)
      (by omega) U⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

theorem subsingleton_integralHomology_compl_singleton_of_contractible {X : Type u}
    [TopologicalSpace X] (x : X) [ContractibleSpace ({x}ᶜ : Set X)] (k : ℕ) (hk : k ≠ 0) :
    Subsingleton (IntegralHomology ({x}ᶜ : Set X) k) :=
  integralSingularHomology_subsingleton_of_contractible k hk ({x}ᶜ : Set X)

theorem subsingleton_integralSingularHomology_three_compl_origin :
    Subsingleton (integralSingularHomology 3 ({0}ᶜ : Set ThreeSpace)) :=
  letI : Subsingleton
      (integralSingularHomology 3 (Metric.sphere (0 : ThreeSpace) 1)) :=
    integralSphereHomology_subsingleton 2 3 ThreeSpace (by simp) (by norm_num) (by norm_num)
  ⟨fun a b => (integralPuncturedSpaceSphereHomologyEquiv ThreeSpace 3).injective
    (Subsingleton.elim _ _)⟩

theorem not_subsingleton_integralSingularHomology_two_compl_origin :
    ¬ Subsingleton (integralSingularHomology 2 ({0}ᶜ : Set ThreeSpace)) := by
  intro h
  let e := (integralPuncturedSpaceSphereHomologyEquiv ThreeSpace 2).trans
    (integralSphereTopHomologyEquiv 1 ThreeSpace (by simp))
  have hZ : Subsingleton ℤ :=
    ⟨fun a b => by
      rw [← e.apply_symm_apply a, ← e.apply_symm_apply b,
        Subsingleton.elim (e.symm a) (e.symm b)]⟩
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

theorem subsingleton_integralSingularHomology_two_punctured_threeSphere
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Subsingleton (integralSingularHomology 2
      ({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  integralSingularHomology_subsingleton_of_punctured_sphere 2 (by norm_num) v

theorem subsingleton_integralSingularHomology_three_punctured_threeSphere
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Subsingleton (integralSingularHomology 3
      ({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  integralSingularHomology_subsingleton_of_punctured_sphere 3 (by norm_num) v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero (x : M) :
    Function.Surjective (absoluteToRelative M ({x}ᶜ) 3) ↔
      integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 := by
  change Function.Surjective (integralAbsoluteToRelative 3 ({x}ᶜ : Set M)) ↔
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0
  have hex := LinearMap.exact_iff.mp (integralRelative_exact_relative 2 ({x}ᶜ : Set M))
  exact ⟨fun h => LinearMap.ker_eq_top.mp (by rw [hex]; exact LinearMap.range_eq_top.mpr h),
    fun h => LinearMap.range_eq_top.mp (by rw [← hex, h, LinearMap.ker_zero])⟩

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_of_subsingleton (x : M)
    (h : Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set M))) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  LinearMap.ext fun _ => Subsingleton.elim _ _

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem absoluteToRelative_surjective_of_subsingleton_punctured (x : M)
    (h : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 2)) :
    Function.Surjective (absoluteToRelative M ({x}ᶜ) 3) :=
  (absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x).mpr
    (integralRelativeConnecting_eq_zero_of_subsingleton x h)

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem absoluteToRelative_bijective_of_subsingleton_punctured (x : M)
    (h₂ : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3)) :
    Function.Bijective (absoluteToRelative M ({x}ᶜ) 3) :=
  ⟨absoluteToRelative_compl_singleton_injective_of_subsingleton x h₃,
    absoluteToRelative_surjective_of_subsingleton_punctured x h₂⟩

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem absoluteToRelative_punctured_threeSphere_surjective
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Surjective
      (absoluteToRelative (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ({v}ᶜ) 3) :=
  absoluteToRelative_surjective_of_subsingleton_punctured v
    (subsingleton_integralSingularHomology_two_punctured_threeSphere v)

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem absoluteToRelative_punctured_threeSphere_bijective
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Bijective
      (absoluteToRelative (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ({v}ᶜ) 3) :=
  ⟨absoluteToRelative_compl_singleton_injective_of_subsingleton v
      (subsingleton_integralSingularHomology_three_punctured_threeSphere v),
    absoluteToRelative_punctured_threeSphere_surjective v⟩

theorem exists_unique_fundamentalClass_of_subsingleton_punctured
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀
    (absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_fundamentalClass_generator_of_subsingleton_punctured
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • localOrientationClass o x₀))
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃ z : IntegralHomology M 3,
      (∀ y : M, absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) :=
  exists_fundamentalClass_generator_of_surjective_and_injective o hprop x₀ hlocal
    (absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
    (absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_contractible_punctured
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    [ContractibleSpace ({x₀}ᶜ : Set M)] :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_subsingleton_punctured o hprop x₀
    (subsingleton_integralHomology_compl_singleton_of_contractible x₀ 2 (by norm_num))
    (subsingleton_integralHomology_compl_singleton_of_contractible x₀ 3 (by norm_num))

theorem exists_unique_fundamentalClass_of_noncompactTopHomologyVanishing
    (o : TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_noncompactThreeManifoldTopHomologyVanishing o hprop x₀
    ((absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr hδ) h

theorem not_surjective_absoluteToRelative_threeSpace_compl_origin :
    ¬ Function.Surjective (absoluteToRelative ThreeSpace ({0}ᶜ) 3) := by
  intro hsurj
  have hzero := (absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
    (M := ThreeSpace) (0 : ThreeSpace)).mp hsurj
  have hex := LinearMap.exact_iff.mp
    (integralRelative_exact_relative 2 ({0}ᶜ : Set ThreeSpace))
  have htop : LinearMap.range (integralAbsoluteToRelative 3 ({0}ᶜ : Set ThreeSpace)) = ⊤ := by
    rw [← hex, hzero, LinearMap.ker_zero]
  have hsub : Subsingleton (integralSingularHomology 3 ThreeSpace) :=
    integralSingularHomology_subsingleton_of_contractible 3 (by norm_num) ThreeSpace
  obtain ⟨a, ha⟩ := LinearMap.range_eq_top.mp htop
    (integralEuclideanLocalTopGenerator ThreeSpace 1 (by simp) (0 : ThreeSpace))
  refine integralEuclideanLocalTopGenerator_ne_zero ThreeSpace 1 (by simp) (0 : ThreeSpace) ?_
  rw [← ha, hsub.allEq a 0, map_zero]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/FundamentalClassRealizationCriterion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationLocality.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

def localOrientationPreservingSelfDiffeomorphismTransitive (o : TangentOrientationSection M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
    ∃ e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ M, e x = y ∧
      PreservesTangentOrientation o o e ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M)

theorem preservesTangentOrientation_refl (o : TangentOrientationSection M) :
    PreservesTangentOrientation o o (Diffeomorph.refl ThreeModel M ∞) := by
  constructor
  · exact contMDiff_id
  · intro x
    have hd : mfderiv ThreeModel ThreeModel (⇑(Diffeomorph.refl ThreeModel M ∞)) x
        = ContinuousLinearMap.id ℝ (TangentSpace ThreeModel x) := mfderiv_id
    have hbij : Function.Bijective
        (mfderiv ThreeModel ThreeModel (⇑(Diffeomorph.refl ThreeModel M ∞)) x) :=
      hd ▸ Function.bijective_id
    refine ⟨hbij, ?_⟩
    unfold PreservesTangentOrientationAt
    have he : LinearEquiv.ofBijective
        (mfderiv ThreeModel ThreeModel (⇑(Diffeomorph.refl ThreeModel M ∞)) x).toLinearMap hbij
        = LinearEquiv.refl ℝ (TangentSpace ThreeModel x) := by
      ext v
      change mfderiv ThreeModel ThreeModel (⇑(Diffeomorph.refl ThreeModel M ∞)) x v = v
      rw [hd]
      rfl
    have hm := congrArg (fun e : TangentSpace ThreeModel x ≃ₗ[ℝ] TangentSpace ThreeModel x =>
      Orientation.map (Fin 3) e (o.orientation x)) he
    have hr := congrArg (fun e : Orientation ℝ (TangentSpace ThreeModel x) (Fin 3) ≃
      Orientation ℝ (TangentSpace ThreeModel x) (Fin 3) => e (o.orientation x))
      (Orientation.map_refl (R := ℝ) (M := TangentSpace ThreeModel x) (Fin 3))
    exact hm.trans hr

theorem exists_orientationPreservingSelfDiffeomorphism_eq_self (o : TangentOrientationSection M)
    (x : M) :
    ∃ e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ M, e x = x ∧
      PreservesTangentOrientation o o e ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) :=
  ⟨Diffeomorph.refl ThreeModel M ∞, rfl, preservesTangentOrientation_refl o,
    ContinuousMap.Homotopic.refl _⟩

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem integralHomologyMap_self_eq_of_homotopic_id {X : Type u} [TopologicalSpace X]
    (f : C(X, X)) (hf : f.Homotopic (ContinuousMap.id X)) (z : IntegralHomology X 3) :
    integralHomologyMap 3 f z = z := by
  have h := integralHomologyMap_eq_of_homotopic (X := X) (Y := X) hf
  rw [h]
  simp only [integralHomologyMap, TopCat.ofHom_id]
  rw [CategoryTheory.Functor.map_id (integralHomologyFunctor 3) (TopCat.of X)]
  exact ModuleCat.id_apply (IntegralHomology X 3) z

theorem localClassRealizationLocallyConstant_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : TangentOrientationSection M)
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) :
    localClassRealizationLocallyConstant o := by
  intro z x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  obtain ⟨e, hex, heo, hhom⟩ := hloc y hy
  subst hex
  have hmapsTo : Set.MapsTo (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ : Set M) ({e x}ᶜ : Set M) :=
    fun p hp hp' => hp (e.injective hp')
  have hmapsTo' : Set.MapsTo e.symm ({e x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun p hp hp' => hp (by
      have h1 : e.symm p = x := hp'
      calc p = e (e.symm p) := (e.apply_symm_apply p).symm
        _ = e x := by rw [h1])
  have hinj : Function.Injective
      (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo).hom :=
    DifferentialGeometry.Topology.injective_integralRelativeHomologyMap_of_homeomorph 3
      e.toHomeomorph hmapsTo hmapsTo'
  have hA : (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (absoluteToRelative M ({x}ᶜ) 3 z) = absoluteToRelative M ({e x}ᶜ) 3 z := by
    have hnat := absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, M))
      ({x}ᶜ) ({e x}ᶜ) hmapsTo
    have happ := congrArg
      (fun k : IntegralHomology M 3 ⟶ LocalIntegralHomology M (e x) 3 => k z) hnat
    simp only [ModuleCat.comp_apply] at happ
    rw [happ, integralHomologyMap_self_eq_of_homotopic_id (⟨e, e.continuous⟩ : C(M, M)) hhom z]
  have hlc : (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (localOrientationClass o x) = localOrientationClass o (e x) :=
    localOrientationClass_natural_diffeomorph o o e heo x
  constructor
  · intro hyz
    exact hinj (by rw [hA, hlc]; exact hyz)
  · intro hxz
    rw [← hA, hxz, hlc]

theorem exists_unique_fundamentalClass_of_subsingleton_punctured_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) (x₀ : M)
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_subsingleton_punctured o
    (localClassRealizationLocallyConstant_of_localOrientationPreservingSelfDiffeomorphismTransitive o h)
    x₀ h₂ h₃

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationLocality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationTransport.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def localClassTransport (o : TangentOrientationSection M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
    ∃ e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ M, e x = y ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ)
        (fun _ hp hp' => hp (e.injective hp')) (localOrientationClass o x) =
          localOrientationClass o (e x)

theorem localClassRealizationLocallyConstant_of_localClassTransport
    (o : TangentOrientationSection M) (h : localClassTransport o) :
    localClassRealizationLocallyConstant o := by
  intro z x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  obtain ⟨e, hex, hhom, hcrux⟩ := hloc y hy
  subst hex
  have hmapsTo : Set.MapsTo (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ : Set M) ({e x}ᶜ : Set M) :=
    fun p hp hp' => hp (e.injective hp')
  have hmapsTo' : Set.MapsTo e.symm ({e x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun p hp hp' => hp (by
      have h1 : e.symm p = x := hp'
      calc p = e (e.symm p) := (e.apply_symm_apply p).symm
        _ = e x := by rw [h1])
  have hinj : Function.Injective
      (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo).hom :=
    DifferentialGeometry.Topology.injective_integralRelativeHomologyMap_of_homeomorph 3
      e.toHomeomorph hmapsTo hmapsTo'
  have hA : (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (absoluteToRelative M ({x}ᶜ) 3 z) = absoluteToRelative M ({e x}ᶜ) 3 z := by
    have hnat := absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, M))
      ({x}ᶜ) ({e x}ᶜ) hmapsTo
    have happ := congrArg
      (fun k : IntegralHomology M 3 ⟶ LocalIntegralHomology M (e x) 3 => k z) hnat
    simp only [ModuleCat.comp_apply] at happ
    rw [happ, integralHomologyMap_self_eq_of_homotopic_id (⟨e, e.continuous⟩ : C(M, M)) hhom z]
  have hlc : (relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (localOrientationClass o x) = localOrientationClass o (e x) := hcrux
  constructor
  · intro hyz
    exact hinj (by rw [hA, hlc]; exact hyz)
  · intro hxz
    rw [← hA, hxz, hlc]

theorem localClassTransport_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : TangentOrientationSection M)
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) :
    localClassTransport o := by
  intro x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  exact ⟨U, hU, hxU, fun y hy => by
    obtain ⟨e, hex, heo, hhom⟩ := hloc y hy
    exact ⟨e, hex, hhom, localOrientationClass_natural_diffeomorph o o e heo x⟩⟩

def realizationSet (o : TangentOrientationSection M) (z : IntegralHomology M 3) : Set M :=
  fun x => absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x

theorem localClassRealizationLocallyConstant_iff_forall_isClopen
    (o : TangentOrientationSection M) :
    localClassRealizationLocallyConstant o ↔
      ∀ z : IntegralHomology M 3, IsClopen (realizationSet o z) := by
  constructor
  · intro h z
    refine ⟨?_, ?_⟩
    · refine isOpen_compl_iff.mp ?_
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨U, hU, hxU, hconst⟩ := h z x
      exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy hyS => hx ((hconst y hy).mp hyS)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨U, hU, hxU, hconst⟩ := h z x
      exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => (hconst y hy).mpr hx
  · intro h z x
    by_cases hx : (realizationSet o z) x
    · exact ⟨realizationSet o z, (h z).2, hx, fun y hy => ⟨fun _ => hx, fun _ => hy⟩⟩
    · exact ⟨(realizationSet o z)ᶜ, (h z).1.isOpen_compl, hx,
        fun y hy => ⟨fun hy' => absurd hy' hy, fun hxc => absurd hxc hx⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- [submission] An axiom-audit `run_cmd` block of the library was removed here: at compile
-- time it only checked that the declarations it lists use no axioms beyond propext,
-- Classical.choice and Quot.sound, and it declares nothing.
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/LocalClassRealizationTransport.lean ======
