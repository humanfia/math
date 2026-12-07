-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckCutCap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapTransitionSkeleton
import Submission.DG.Topology.Manifold.SphereOrientation
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Geometry.Boundary.ProductHalfSpace
import Submission.DG.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckCutCap.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private def sphereTwoPoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

private def sphereThreePoint : Sphere 3 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

def sphereThreeStage : OrientedThreeStage where
  Carrier := Sphere 3
  orientation := TangentOrientationSection.ofManifoldOrientation
    (DifferentialGeometry.sphereOrientation 3 (by decide))

theorem sphereThreeStage_nonempty : Nonempty sphereThreeStage.Carrier := ⟨sphereThreePoint⟩

def standardNeckTubeIsSmoothEmbedding : Prop :=
  letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTube

theorem standardNeckTubeSystem_tube_smooth (h : standardNeckTubeIsSmoothEmbedding) :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    ∀ a : standardNeckTubeSystem.Index,
      IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞
        (standardNeckTubeSystem.tube a) := by
  intro a
  exact h

theorem standardNeckTubeSystem_nontrivial :
    Nonempty standardNeckTubeSystem.Index ∨ Nonempty (Sphere 3) :=
  Or.inl standardNeckTubeSystem_index_nonempty

theorem standardNeckTubeSystem_boundarySpheres_disjoint :
    Disjoint (Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, false)))
      (Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, true))) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨y, hy⟩
  have h' : standardNeckTubeFun (x, TubeSystem.boundaryLevel false) =
      standardNeckTubeFun (y, TubeSystem.boundaryLevel true) := hy.symm
  have h2 : (TubeSystem.boundaryLevel false : ℝ) = (TubeSystem.boundaryLevel true : ℝ) :=
    congrArg (fun z : TubeDomain => (z.2 : ℝ)) (standardNeckTubeFun_injective h')
  exact absurd h2 (by norm_num [TubeSystem.boundaryLevel])

theorem standardNeckTubeSystem_boundarySphere_ne :
    standardNeckTubeSystem.boundarySphere (PUnit.unit, false) ≠
      standardNeckTubeSystem.boundarySphere (PUnit.unit, true) := by
  intro h
  have hmem : standardNeckTubeSystem.boundarySphere (PUnit.unit, false) sphereTwoPoint ∈
      Set.range (standardNeckTubeSystem.boundarySphere (PUnit.unit, true)) := by
    rw [← h]
    exact Set.mem_range_self _
  exact Set.disjoint_left.mp standardNeckTubeSystem_boundarySpheres_disjoint
    (Set.mem_range_self _) hmem

theorem standardNeckTubeSystem_core_nonempty : (standardNeckTubeSystem.core).Nonempty :=
  ⟨standardNeckTubeSystem.boundarySphere (PUnit.unit, false) sphereTwoPoint,
    TubeSystem.boundarySphere_mem_core (T := standardNeckTubeSystem) _ _⟩

theorem standardNeckTubeSystem_removedBand_ne_univ :
    standardNeckTubeSystem.removedBand PUnit.unit ≠ Set.univ := by
  intro h
  obtain ⟨x, hx⟩ := standardNeckTubeSystem_core_nonempty
  rw [TubeSystem.core, Set.mem_compl_iff] at hx
  exact hx (Set.mem_iUnion.mpr ⟨PUnit.unit, by rw [h]; exact Set.mem_univ x⟩)

local instance : ChartedSpace ThreeSpace PEmpty where
  atlas := ∅
  chartAt := fun x => PEmpty.elim x
  mem_chart_source := fun x => PEmpty.elim x
  chart_mem_atlas := fun x => PEmpty.elim x

local instance : IsManifold ThreeModel ∞ PEmpty where
  compatible := by
    intro e _ he _
    exact he.elim

private def emptyTangentOrientationSection : TangentOrientationSection PEmpty where
  orientation := fun x => PEmpty.elim x
  locally_constant := fun p => PEmpty.elim p

def emptyOrientedThreeStage : OrientedThreeStage where
  Carrier := PEmpty
  orientation := emptyTangentOrientationSection

theorem SmoothCutCapTransition.nonempty_output {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) : Nonempty N.Carrier := by
  by_cases hI : Nonempty X.trace.tubes.Index
  · obtain ⟨a⟩ := hI
    exact ⟨X.trace.capping.cap (a, false) ⟨0, by simp [ThreeBall]⟩⟩
  · have hEmpty : IsEmpty X.trace.tubes.Index := ⟨fun a => hI ⟨a⟩⟩
    have hcore : X.trace.tubes.core = Set.univ :=
      @TubeSystem.core_eq_univ_of_isEmpty _ _ X.trace.tubes hEmpty
    obtain ⟨p⟩ := X.source_nonempty
    exact ⟨X.trace.capping.coreInclusion ⟨p, by rw [hcore]; exact Set.mem_univ p⟩⟩

theorem SmoothCutCapTransition.nonempty_output_piece {P Q D N : OrientedThreeStage.{u}}
    (X : SmoothCutCapTransition P Q D N) : Nonempty Q.Carrier ∨ Nonempty D.Carrier := by
  obtain ⟨n⟩ := X.nonempty_output
  cases h : X.presentation n with
  | inl q => exact Or.inl ⟨q⟩
  | inr d => exact Or.inr ⟨d⟩

theorem not_nonempty_smoothCutCapTransition_of_isEmpty_pieces
    {P Q D N : OrientedThreeStage.{u}} (hQ : IsEmpty Q.Carrier) (hD : IsEmpty D.Carrier) :
    ¬ Nonempty (SmoothCutCapTransition P Q D N) := by
  rintro ⟨X⟩
  rcases X.nonempty_output_piece with h | h
  · exact hQ.false h.some
  · exact hD.false h.some

theorem not_nonempty_smoothCutCapTransition_empty_output (P N : OrientedThreeStage.{0}) :
    ¬ Nonempty (SmoothCutCapTransition P emptyOrientedThreeStage emptyOrientedThreeStage N) :=
  not_nonempty_smoothCutCapTransition_of_isEmpty_pieces PEmpty.instIsEmpty PEmpty.instIsEmpty

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckCutCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private abbrev NeckE3 := EuclideanSpace ℝ (Fin 3)
private abbrev NeckE4 := EuclideanSpace ℝ (Fin 4)

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

private theorem contMDiff_neckHeight :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : TubeDomain => Real.sqrt (1 - ((z.2 : ℝ) / 4) ^ 2)) := by
  have hg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ => Real.sqrt (1 - (t / 4) ^ 2)) (Icc (-2 : ℝ) 2) := by
    apply ContDiffOn.contMDiffOn
    refine ContDiffOn.sqrt ?_ ?_
    · apply ContDiffOn.sub contDiffOn_const
      apply ContDiffOn.pow
      exact contDiffOn_id.div_const 4
    · intro t ht
      have h1 : |t| ≤ 2 := abs_le.mpr ⟨ht.1, ht.2⟩
      have h2 : t ^ 2 ≤ 4 := by
        have h3 : |t| ^ 2 ≤ 2 ^ 2 := by nlinarith [abs_nonneg t, h1]
        norm_num at h3
        exact h3
      have h4 : (t / 4) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (t / 4)]
  exact hg.comp_contMDiff ((contMDiff_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2)).comp
    contMDiff_snd) (fun z => z.2.2)

private theorem snocR_three (f : Fin 3 → ℝ) (a : ℝ) : snocR f a (3 : Fin 4) = a := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, snocR_last]

private theorem contMDiff_neckCoord_last :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : TubeDomain => (z.2 : ℝ) / 4) :=
  ((contMDiff_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2)).comp contMDiff_snd).div_const 4

private theorem contMDiff_sphereCoord (j : Fin 3) :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : TubeDomain => ((z.1 : NeckE3) j)) :=
  ((EuclideanSpace.proj j).contMDiff).comp <|
    (contMDiff_coe_sphere (n := 2) (E := NeckE3)).comp contMDiff_fst

private def neckCoordFun (z : TubeDomain) : Fin 4 → ℝ :=
  snocR (fun j : Fin 3 => Real.sqrt (1 - ((z.2 : ℝ) / 4) ^ 2) * ((z.1 : NeckE3) j))
    ((z.2 : ℝ) / 4)

private theorem contMDiff_neckCoordFun :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin 4 → ℝ)) ∞ neckCoordFun := by
  rw [contMDiff_pi_space]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [neckCoordFun, snocR_last]
    exact contMDiff_neckCoord_last
  · intro j
    simp only [neckCoordFun, snocR_castSucc]
    exact contMDiff_neckHeight.mul (contMDiff_sphereCoord j)

private theorem contMDiff_neckPoint :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, NeckE4) ∞
      (fun z : TubeDomain => (neckPoint z.1 z.2.1 : NeckE4)) := by
  have hE : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, NeckE4) ∞
      (fun z : TubeDomain => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm
        (neckCoordFun z)) :=
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm :
      (Fin 4 → ℝ) →L[ℝ] NeckE4).contMDiff.comp contMDiff_neckCoordFun
  refine hE.congr ?_
  intro z
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, neckCoordFun, neckPoint,
    snocR]

theorem contMDiff_standardNeckTubeFun :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTubeFun := by
  have h := contMDiff_neckPoint.codRestrict_sphere (n := 3)
    (fun z : TubeDomain => neckPoint_mem_sphere z.1 z.2)
  rwa [show (codRestrict (fun z : TubeDomain => (neckPoint z.1 z.2.1 : NeckE4))
      (Metric.sphere 0 1) _) = standardNeckTubeFun from rfl] at h

theorem standardNeckTube_isImmersion_of_isSmoothEmbedding
    (h : standardNeckTubeIsSmoothEmbedding) :
    letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
    IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTube :=
  h.isImmersion

theorem standardNeckTubeIsSmoothEmbedding_of_isImmersion
    (h : letI : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
      IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTube) :
    standardNeckTubeIsSmoothEmbedding :=
  ⟨h, isEmbedding_standardNeckTubeFun⟩

theorem standardNeckTube_isImmersion_of_cylinder_immersion (g : Sphere 2 × ℝ → Sphere 3)
    (hg : IsImmersion ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ g)
    (hsub : ∀ z : TubeDomain, g (z.1, (z.2 : ℝ)) = standardNeckTubeFun z) :
    IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ standardNeckTubeFun := by
  have hf : IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : Sphere 2 → Sphere 2) (Subtype.val : Icc (-2 : ℝ) 2 → ℝ)) :=
    IsImmersion.prodMap IsImmersion.id
      (isImmersionOfComplement_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2)).isImmersion
  exact (IsImmersion.comp_of_smoothBoundary hf hg).congr (funext hsub)

theorem standardNeckTubeIsSmoothEmbedding_of_cylinder_isSmoothEmbedding
    (g : Sphere 2 × ℝ → Sphere 3)
    (hg : IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ)) ThreeModel ∞ g)
    (hsub : ∀ z : TubeDomain, g (z.1, (z.2 : ℝ)) = standardNeckTubeFun z) :
    standardNeckTubeIsSmoothEmbedding :=
  ⟨standardNeckTube_isImmersion_of_cylinder_immersion g hg.isImmersion hsub,
    isEmbedding_standardNeckTubeFun⟩

theorem TubeSystem.coreBoundarySphere_disjoint {M : Type u} [TopologicalSpace M]
    (T : TubeSystem M) {b b' : T.Boundary} (h : b ≠ b') :
    Disjoint (Set.range (T.coreBoundarySphere b)) (Set.range (T.coreBoundarySphere b')) := by
  rcases b with ⟨a, s⟩
  rcases b' with ⟨a', s'⟩
  rw [Set.disjoint_left]
  rintro p ⟨y, rfl⟩ ⟨y', hy'⟩
  have h' : T.boundarySphere (a', s') y' = T.boundarySphere (a, s) y :=
    congrArg (fun q : T.core => (q : M)) hy'
  by_cases ha : a = a'
  · subst ha
    have hcoord : TubeSystem.boundaryLevel s' = TubeSystem.boundaryLevel s := by
      have hinj := (T.embedding a).injective h'
      exact congrArg (fun z : TubeDomain => z.2) hinj
    cases s <;> cases s'
    · exact absurd rfl h
    · norm_num [TubeSystem.boundaryLevel] at hcoord
    · norm_num [TubeSystem.boundaryLevel] at hcoord
    · exact absurd rfl h
  · refine Set.disjoint_left.mp (T.disjoint ha)
      (Set.mem_range_self (f := T.tube a) ⟨y, TubeSystem.boundaryLevel s⟩) ?_
    exact ⟨⟨y', TubeSystem.boundaryLevel s'⟩, h'⟩

theorem TubeSystem.coreBoundarySphere_mem_boundary {M : Type u} [TopologicalSpace M]
    (T : TubeSystem M) [ChartedSpace (EuclideanHalfSpace 3) T.core]
    (hcore : (𝓡∂ 3).boundary T.core = ⋃ b, Set.range (T.coreBoundarySphere b))
    (b : T.Boundary) (y : Sphere 2) :
    T.coreBoundarySphere b y ∈ (𝓡∂ 3).boundary T.core := by
  rw [hcore]
  exact Set.mem_iUnion.mpr ⟨b, Set.mem_range_self y⟩

theorem CutCapTransitionData.coreBoundarySphere_mem_boundary {P Q D N : OrientedThreeStage.{u}}
    (X : CutCapTransitionData P Q D N) (b : X.trace.tubes.Boundary) (y : Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) X.trace.tubes.core := X.coreCharts
    letI : IsManifold (𝓡∂ 3) ∞ X.trace.tubes.core := X.coreSmooth
    X.trace.tubes.coreBoundarySphere b y ∈ (𝓡∂ 3).boundary X.trace.tubes.core :=
  @TubeSystem.coreBoundarySphere_mem_boundary _ _ X.trace.tubes X.coreCharts
    X.core_boundary b y

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/StandardNeckRegularity.lean ======
