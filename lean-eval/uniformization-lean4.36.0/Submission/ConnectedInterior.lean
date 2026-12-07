import Submission.FilledSurfaceLocalModel

noncomputable section


open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

/-- The standard product half-plane is regular closed. -/
theorem closure_interior_coordinateHalfPlane :
    closure (interior coordinateHalfPlane) = coordinateHalfPlane := by
  have hhalf : coordinateHalfPlane =
      Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ici, Set.mem_univ, and_true]
  rw [hhalf, interior_prod_eq, interior_Ici, interior_univ,
    closure_prod_eq, closure_Ioi, closure_univ]

theorem isClosed_coordinateHalfPlane : IsClosed coordinateHalfPlane := by
  rw [show coordinateHalfPlane =
      Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) by
    ext q
    simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ici, Set.mem_univ, and_true]]
  exact isClosed_Ici.prod isClosed_univ

theorem convex_interior_coordinateHalfPlane :
    Convex ℝ (interior coordinateHalfPlane) := by
  rw [show interior coordinateHalfPlane =
      Set.Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) by
    have hhalf : coordinateHalfPlane =
        Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      ext q
      simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_Ici, Set.mem_univ, and_true]
    rw [hhalf, interior_prod_eq, interior_Ici, interior_univ]]
  exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).prod
    (convex_univ : Convex ℝ (univ : Set ℝ))

/-- Local chart transfer for a connected target germ which accumulates at the chart center. -/
theorem exists_local_connected_inter_of_isImage
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {S : Set X} {T : Set E} {p : X}
    (hpSource : p ∈ e.source) (hepClosure : e p ∈ closure T)
    (himage : e.IsImage S T) (hconvex : Convex ℝ T) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      IsConnected (U ∩ S) ∧ p ∈ closure (U ∩ S) := by
  have hepTarget : e p ∈ e.target := e.map_source hpSource
  obtain ⟨r, hr, hballTarget⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds hepTarget)
  let B : Set E := Metric.ball (e p) r
  let U : Set X := e.source ∩ e ⁻¹' B
  have hUopen : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hpSource, Metric.mem_ball_self hr⟩
  have htargetNonempty : (B ∩ T).Nonempty :=
    mem_closure_iff.mp hepClosure B Metric.isOpen_ball (Metric.mem_ball_self hr)
  have htargetConnected : IsConnected (B ∩ T) :=
    ⟨htargetNonempty, (convex_ball (e p) r).inter hconvex |>.isPreconnected⟩
  have hBimage : e.IsImage (e ⁻¹' B) B :=
    OpenPartialHomeomorph.IsImage.of_preimage_eq rfl
  have hinterImage : e.IsImage ((e ⁻¹' B) ∩ S) (B ∩ T) :=
    hBimage.inter himage
  have himageEq : e '' (U ∩ S) = B ∩ T := by
    calc
      e '' (U ∩ S) = e '' (e.source ∩ ((e ⁻¹' B) ∩ S)) := by
        congr 1
        ext q
        simp only [U, mem_inter_iff, mem_preimage]
        tauto
      _ = e.target ∩ (B ∩ T) := hinterImage.image_eq
      _ = B ∩ T := inter_eq_right.mpr
        (inter_subset_left.trans hballTarget)
  have hsourceSubset : U ∩ S ⊆ e.source := by
    intro q hq
    exact hq.1.1
  let interiorHomeomorph : (U ∩ S : Set X) ≃ₜ (B ∩ T : Set E) :=
    e.homeomorphOfImageSubsetSource hsourceSubset himageEq
  let htargetConnectedSpace : ConnectedSpace (B ∩ T : Set E) :=
    Subtype.connectedSpace htargetConnected
  have hsourceConnectedSpace : ConnectedSpace (U ∩ S : Set X) :=
    interiorHomeomorph.connectedSpace_iff.mpr htargetConnectedSpace
  have hsourceConnected : IsConnected (U ∩ S) :=
    isConnected_iff_connectedSpace.mpr hsourceConnectedSpace
  have hepLocalClosure : e p ∈ closure (B ∩ T) := by
    apply mem_closure_iff.mpr
    intro V hVopen hepV
    obtain ⟨z, hzVB, hzT⟩ := mem_closure_iff.mp hepClosure
      (V ∩ B) (hVopen.inter Metric.isOpen_ball)
      ⟨hepV, Metric.mem_ball_self hr⟩
    exact ⟨z, hzVB.1, hzVB.2, hzT⟩
  have hlocalImage : e.IsImage (U ∩ S) (B ∩ T) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    calc
      e '' (e.source ∩ (U ∩ S)) = e '' (U ∩ S) := by
        rw [inter_eq_right.mpr hsourceSubset]
      _ = B ∩ T := himageEq
      _ = e.target ∩ (B ∩ T) :=
        (inter_eq_right.mpr (inter_subset_left.trans hballTarget)).symm
  have hpClosure : p ∈ closure (U ∩ S) :=
    (hlocalImage.closure.apply_mem_iff hpSource).mp hepLocalClosure
  exact ⟨U, hUopen, hpU, hsourceConnected, hpClosure⟩

/-- Every point of `K` has a connected local interior germ which accumulates at that point. -/
def HasLocallyConnectedInterior {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ p ∈ K, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    IsConnected (U ∩ interior K) ∧ p ∈ closure (U ∩ interior K)

namespace HasLocallyConnectedInterior

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {K : Set X}

/-- Interior points automatically have connected local interior germs. -/
theorem at_interior {p : X} (hp : p ∈ interior K) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      IsConnected (U ∩ interior K) ∧ p ∈ closure (U ∩ interior K) := by
  let U := pathComponentIn (interior K) p
  have hUopen : IsOpen U := isOpen_interior.pathComponentIn p
  have hpU : p ∈ U := mem_pathComponentIn_self hp
  have hUsubset : U ⊆ interior K := pathComponentIn_subset
  have hUinter : U ∩ interior K = U := inter_eq_left.mpr hUsubset
  refine ⟨U, hUopen, hpU, ?_, ?_⟩
  · rw [hUinter]
    exact (isPathConnected_pathComponentIn hp).isConnected
  · rw [hUinter]
    exact subset_closure hpU

end HasLocallyConnectedInterior

namespace FilledRegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Filled regularized compact surfaces have connected local interior germs. -/
theorem hasLocallyConnectedInterior (L : FilledRegularizedCompactSurface X) :
    HasLocallyConnectedInterior L.carrier := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  intro p hpCarrier
  by_cases hpInterior : p ∈ interior L.carrier
  · exact HasLocallyConnectedInterior.at_interior hpInterior
  · have hpFrontier : p ∈ frontier L.carrier :=
      (mem_frontier_iff_notMem_interior hpCarrier).mpr hpInterior
    obtain ⟨e, hpE, himage⟩ := L.exists_ambient_halfPlane_model hpFrontier
    have hepFrontier : e p ∈ frontier coordinateHalfPlane :=
      (himage.frontier.apply_mem_iff hpE).mpr hpFrontier
    have hepClosure : e p ∈ closure (interior coordinateHalfPlane) := by
      rw [closure_interior_coordinateHalfPlane]
      exact isClosed_coordinateHalfPlane.frontier_subset hepFrontier
    exact exists_local_connected_inter_of_isImage e hpE hepClosure
      himage.interior convex_interior_coordinateHalfPlane

end FilledRegularizedCompactSurface

/-- A connected set whose interior has connected dense local germs has connected interior. -/
theorem isConnected_interior_of_hasLocallyConnectedInterior
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hKconnected : IsConnected K)
    (hlocal : HasLocallyConnectedInterior K) :
    IsConnected (interior K) := by
  obtain ⟨k, hkK⟩ := hKconnected.nonempty
  obtain ⟨Uk, _hUkOpen, _hkUk, hUkConnected, -⟩ := hlocal k hkK
  obtain ⟨x, hxUk, hxInterior⟩ := hUkConnected.nonempty
  let C : Set X := connectedComponentIn (interior K) x
  have hxC : x ∈ C := mem_connectedComponentIn hxInterior
  have hCsubset : C ⊆ interior K := connectedComponentIn_subset _ _
  have hCclosureInter : closure C ∩ interior K ⊆ C := by
    have hxImage : C =
        ((↑) : {z : X // z ∈ interior K} → X) ''
          connectedComponent (⟨x, hxInterior⟩ : {z : X // z ∈ interior K}) :=
      connectedComponentIn_eq_image hxInterior
    obtain ⟨F, hFclosed, hF⟩ :=
      (isClosed_connectedComponent
        (x := (⟨x, hxInterior⟩ : {z : X // z ∈ interior K}))).image_val
    have hCF : C = F ∩ interior K := hxImage.trans hF
    intro z hz
    rw [hCF]
    refine ⟨?_, hz.2⟩
    apply closure_minimal _ hFclosed hz.1
    rw [hCF]
    exact inter_subset_left
  have hregular : K ⊆ closure (interior K) := by
    intro p hp
    obtain ⟨U, hUopen, hpU, _hUconnected, hpClosure⟩ := hlocal p hp
    exact closure_mono inter_subset_right hpClosure
  let S : Set K := {p | (p : X) ∈ closure C}
  have hSclosed : IsClosed S := isClosed_closure.preimage continuous_subtype_val
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hpS
    obtain ⟨U, hUopen, hpU, hUconnected, _hpUClosure⟩ := hlocal p p.property
    obtain ⟨r, hrU, hrC⟩ :=
      mem_closure_iff.mp hpS U hUopen hpU
    have hrInterior : r ∈ interior K := hCsubset hrC
    have hUinterSubsetC : U ∩ interior K ⊆ C := by
      have hsubsetComponent := hUconnected.isPreconnected.subset_connectedComponentIn
        ⟨hrU, hrInterior⟩ inter_subset_right
      rw [← connectedComponentIn_eq hrC] at hsubsetComponent
      exact hsubsetComponent
    have hUcarrierSubset : U ∩ K ⊆ closure C := by
      intro z hz
      apply mem_closure_iff.mpr
      intro V hVopen hzV
      obtain ⟨w, hwVU, hwInterior⟩ := mem_closure_iff.mp (hregular hz.2)
        (V ∩ U) (hVopen.inter hUopen) ⟨hzV, hz.1⟩
      exact ⟨w, hwVU.1, hUinterSubsetC ⟨hwVU.2, hwInterior⟩⟩
    refine mem_nhds_iff.mpr
      ⟨Subtype.val ⁻¹' U, ?_, hUopen.preimage continuous_subtype_val, hpU⟩
    intro z hz
    exact hUcarrierSubset ⟨hz, z.property⟩
  let _ : PreconnectedSpace K :=
    Subtype.preconnectedSpace hKconnected.isPreconnected
  have hSnonempty : S.Nonempty := by
    exact ⟨⟨x, interior_subset hxInterior⟩, subset_closure hxC⟩
  have hSuniv : S = univ := IsClopen.eq_univ ⟨hSclosed, hSopen⟩ hSnonempty
  have hInteriorSubsetC : interior K ⊆ C := by
    intro y hy
    have hyS : (⟨y, interior_subset hy⟩ : K) ∈ S := by
      rw [hSuniv]
      exact mem_univ _
    exact hCclosureInter ⟨hyS, hy⟩
  have hCeq : C = interior K := Set.Subset.antisymm hCsubset hInteriorSubsetC
  rw [← hCeq]
  exact isConnected_connectedComponentIn_iff.mpr hxInterior

namespace FilledRegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

theorem isConnected_interior (L : FilledRegularizedCompactSurface X) :
    IsConnected (interior L.carrier) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact isConnected_interior_of_hasLocallyConnectedInterior
    L.isConnected_carrier L.hasLocallyConnectedInterior

end FilledRegularizedCompactSurface

end Submission
