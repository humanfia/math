-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/LimitSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/SplitDiskCylinderCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerExists.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section31CanonicalConfiguration.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section30Separation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section28Annuli.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellReducedTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralSphereDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/ReducedDiskPseudoCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellTransverseBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellNeighborhoodDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionBallPseudoCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/InitialSurfaceSeparates.lean, DifferentialGeometry/Topology/PiecewiseLinear/EdgeCollarFamily.lean, DifferentialGeometry/Topology/PiecewiseLinear/SeparatesOfLocallyEventuallyEq.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section32PseudoCell.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.LocallyFinite
import Submission.DG.Topology.Connected.Separation
import Submission.DG.Topology.PiecewiseLinear.CenteredDiskSimplexMap
import Submission.DG.Topology.PiecewiseLinear.RevolvedTorusTower
import Submission.DG.Topology.PiecewiseLinear.TubeCenteredPrismCoordinates
import Submission.DG.Topology.PiecewiseLinear.PseudoCell
import Submission.DG.Topology.PiecewiseLinear.InnerSolidTorusToroidalShell
import Submission.DG.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.FundamentalGroup.Nullhomotopy
import Submission.DG.Topology.PiecewiseLinear.BallHomotopy
import Submission.DG.Topology.PiecewiseLinear.CanonicalConfiguration
import Submission.DG.Topology.PiecewiseLinear.IsSpineRevolutionOfOfMemCellInterior
import Submission.DG.Topology.PiecewiseLinear.Moise308Nested
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.VanKampen.CellAttachmentFundamentalGroup
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.ConsecutiveCellUnion
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerMixedAnnulus
import Submission.DG.Topology.PiecewiseLinear.PolygonNullhomotopicBoundaryDisk
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitLocalTrace
import Submission.DG.Topology.PiecewiseLinear.ExistsAnnularSplitBall
import Submission.DG.Topology.PiecewiseLinear.ExistsAnnulusParametrizationOfProductCircleCut
import Submission.DG.Topology.PiecewiseLinear.PLDiskCircleComplement
import Submission.DG.Topology.PiecewiseLinear.PseudoCellDiskPatchPush
import Submission.DG.Topology.PiecewiseLinear.PseudoCellInnermostTrace
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.SphereInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceCircles
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeNeighborhoodExists
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Submission.DG.Topology.PiecewiseLinear.PolyhedralDiskRecognition
import Submission.DG.Topology.PiecewiseLinear.HandleDecompositionOfEdgeCollars
import Submission.DG.Topology.PiecewiseLinear.FreeFaceArc
import Mathlib.Topology.Connected.LocallyPathConnected
import Submission.DG.Topology.PiecewiseLinear.AnnularChainPseudoCell
import Submission.DG.Topology.PiecewiseLinear.TwoComponentsOfPseudoCell
import Submission.DG.Topology.PiecewiseLinear.CanonicalDescentSequence
import Submission.DG.Topology.PiecewiseLinear.Section26ThreeSurfaces
import Submission.DG.Topology.PiecewiseLinear.Section30Torus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/LimitSeparation.lean ======
section


open Filter Set Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private theorem eventually_mem_iff_of_locally_eventually_constant
    {C : ℕ → Set X} {U : Set X} {N : ℕ}
    (h : ∀ n ≥ N, ∀ y ∈ U, (y ∈ C n ↔ y ∈ C N)) {y : X} (hy : y ∈ U) :
    (∀ᶠ n : ℕ in atTop, y ∈ C n) ↔ y ∈ C N := by
  constructor
  · intro hyC
    obtain ⟨n, hyn, hn⟩ := (hyC.and (eventually_ge_atTop N)).exists
    exact (h n hn y hy).mp hyn
  · intro hyC
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (h n hn y hy).mpr hyC

theorem exists_isClosed_separating_limit_of_locally_eventually_constant
    [LocallyConnectedSpace X]
    (hopenPath : ∀ U : Set X, IsOpen U → IsConnected U → IsPathConnected U)
    (C : ℕ → Set X) {Z H T : Set X} (hC : ∀ n, IsClosed (C n))
    (hZ : IsClosed Z) (hZC : ∀ n, Z ⊆ C n)
    (hstable : ∀ x ∈ Zᶜ, ∃ U ∈ 𝓝 x, ∃ N,
      ∀ n ≥ N, ∀ y ∈ U, (y ∈ C n ↔ y ∈ C N))
    (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : ∀ n, Separates (C n) H T) :
    ∃ Clim : Set X,
      IsClosed Clim ∧ Z ⊆ Clim ∧
      (∀ B : Set X, IsCompact B → B ⊆ Zᶜ →
        ∀ᶠ n : ℕ in atTop, C n ∩ B = Clim ∩ B) ∧
      Separates Clim H T := by
  let Clim : Set X := Z ∪ {x | ∀ᶠ n : ℕ in atTop, x ∈ C n}
  have hZlim : Z ⊆ Clim := fun _ hx => Or.inl hx
  have hlocal (x : X) (hx : x ∈ Zᶜ) :
      ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, (p.2 ∈ C p.1 ↔ p.2 ∈ Clim) := by
    obtain ⟨U, hU, N, hN⟩ := hstable x hx
    have hZnhds : Zᶜ ∈ 𝓝 x := hZ.isOpen_compl.mem_nhds hx
    filter_upwards [(eventually_ge_atTop N).prod_mk (inter_mem hU hZnhds)] with p hp
    have hpN : N ≤ p.1 := hp.1
    have hpU : p.2 ∈ U := hp.2.1
    have hpZ : p.2 ∈ Zᶜ := hp.2.2
    have hconst : (∀ᶠ n : ℕ in atTop, p.2 ∈ C n) ↔ p.2 ∈ C N :=
      eventually_mem_iff_of_locally_eventually_constant hN hpU
    have hpnotZ : p.2 ∉ Z := hpZ
    simp only [Clim, mem_union, mem_ofPred_eq, hpnotZ, false_or]
    exact (hN p.1 hpN p.2 hpU).trans hconst.symm
  have hClim : IsClosed Clim := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxZ : x ∈ Zᶜ := fun hxZ => hx (hZlim hxZ)
    obtain ⟨n, hn⟩ := (hlocal x hxZ).curry.exists
    have hxCn : x ∉ C n := by
      intro hxCn
      exact hx ((hn.self_of_nhds).mp hxCn)
    filter_upwards [hn, (hC n).isOpen_compl.mem_nhds hxCn] with y hy hny
    exact fun hylim => hny (hy.mpr hylim)
  have hcompact (B : Set X) (hB : IsCompact B) (hBZ : B ⊆ Zᶜ) :
      ∀ᶠ n : ℕ in atTop, C n ∩ B = Clim ∩ B := by
    have hprod : ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝ˢ B,
        (p.2 ∈ C p.1 ↔ p.2 ∈ Clim) :=
      hB.mem_prod_nhdsSet_of_forall fun x hx => hlocal x (hBZ hx)
    filter_upwards [hprod.curry] with n hn
    ext y
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨hyC, hyB⟩
      exact ⟨(hn.self_of_nhdsSet y hyB).mp hyC, hyB⟩
    · rintro ⟨hylim, hyB⟩
      exact ⟨(hn.self_of_nhdsSet y hyB).mpr hylim, hyB⟩
  have hHlim : H ⊆ Climᶜ := by
    intro x hxH hxlim
    rcases hxlim with hxZ | hxeventual
    · exact (hsep 0).left_subset_compl hxH (hZC 0 hxZ)
    · obtain ⟨n, hxn⟩ := hxeventual.exists
      exact (hsep n).left_subset_compl hxH hxn
  have hTlim : T ⊆ Climᶜ := by
    intro x hxT hxlim
    rcases hxlim with hxZ | hxeventual
    · exact (hsep 0).right_subset_compl hxT (hZC 0 hxZ)
    · obtain ⟨n, hxn⟩ := hxeventual.exists
      exact (hsep n).right_subset_compl hxT hxn
  have hseplim : Separates Clim H T := by
    by_cases hHne : H.Nonempty
    · by_cases hTne : T.Nonempty
      · obtain ⟨x, hx⟩ := hHne
        obtain ⟨y, hy⟩ := hTne
        by_contra hnot
        have hjoined := joinedIn_compl_of_not_separates hopenPath hClim hH hT hHlim hTlim
          hnot hx hy
        let B : Set X := range hjoined.somePath
        have hB : IsCompact B := isCompact_range hjoined.somePath.continuous
        have hBZ : B ⊆ Zᶜ := by
          intro z hz hzZ
          obtain ⟨t, rfl⟩ := hz
          exact hjoined.somePath_mem t (hZlim hzZ)
        obtain ⟨n, hn⟩ := (hcompact B hB hBZ).exists
        have hjoined' : JoinedIn (C n)ᶜ x y := by
          refine ⟨hjoined.somePath, fun t ht => ?_⟩
          have htB : hjoined.somePath t ∈ B := mem_range_self t
          have htlim : hjoined.somePath t ∈ Clim :=
            (show hjoined.somePath t ∈ Clim ∩ B from hn ▸ ⟨ht, htB⟩).1
          exact hjoined.somePath_mem t htlim
        have hconnected := (isConnected_range hjoined'.somePath.continuous).isPreconnected
        have hcomponent := hconnected.subset_connectedComponentIn
            ⟨0, hjoined'.somePath.source⟩
            (range_subset_iff.mpr hjoined'.somePath_mem)
            ⟨1, hjoined'.somePath.target⟩
        exact (hsep n).not_mem_connectedComponentIn hx hy hcomponent
      · rw [not_nonempty_iff_eq_empty.mp hTne]
        exact (separates_empty_left hClim hHlim).symm
    · rw [not_nonempty_iff_eq_empty.mp hHne]
      exact separates_empty_left hClim hTlim
  exact ⟨Clim, hClim, hZlim, hcompact, hseplim⟩

theorem exists_isClosed_separating_limit_of_locallyFinite_supports
    [LocallyConnectedSpace X]
    (hopenPath : ∀ U : Set X, IsOpen U → IsConnected U → IsPathConnected U)
    (C S : ℕ → Set X) {Z H T : Set X} (hC : ∀ n, IsClosed (C n))
    (hZ : IsClosed Z) (hZC : ∀ n, Z ⊆ C n)
    (hSloc : LocallyFinite fun n =>
      (Subtype.val : ↥(Zᶜ) → X) ⁻¹' S n)
    (hchange : ∀ n, {x | (x ∈ C (n + 1)) ≠ (x ∈ C n)} ⊆ S n)
    (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : ∀ n, Separates (C n) H T) :
    ∃ Clim : Set X,
      IsClosed Clim ∧ Z ⊆ Clim ∧
      (∀ B : Set X, IsCompact B → B ⊆ Zᶜ →
        ∀ᶠ n : ℕ in atTop, C n ∩ B = Clim ∩ B) ∧
      Separates Clim H T := by
  let f : ℕ → ↥(Zᶜ) → Prop := fun n x => (x : X) ∈ C n
  have hfloc : LocallyFinite fun n => {x | f (n + 1) x ≠ f n x} := by
    apply hSloc.subset
    intro n x hx
    exact hchange n hx
  obtain ⟨F, hF⟩ := hfloc.exists_forall_eventually_eq_prod
  have hstable : ∀ x ∈ Zᶜ, ∃ U ∈ 𝓝 x, ∃ N,
      ∀ n ≥ N, ∀ y ∈ U, (y ∈ C n ↔ y ∈ C N) := by
    intro x hx
    let x' : ↥(Zᶜ) := ⟨x, hx⟩
    obtain ⟨A, hA, V, hV, hAV⟩ := Filter.mem_prod_iff.mp (hF x')
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp hA
    obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype Zᶜ x' V).mp hV
    refine ⟨U, hU, N, fun n hn y hy => ?_⟩
    by_cases hyZ : y ∈ Z
    · exact iff_of_true (hZC n hyZ) (hZC N hyZ)
    · let y' : ↥(Zᶜ) := ⟨y, hyZ⟩
      have hyV : y' ∈ V := hUV hy
      have hny : (n, y') ∈ A ×ˢ V := ⟨hN n hn, hyV⟩
      have hNy : (N, y') ∈ A ×ˢ V := ⟨hN N le_rfl, hyV⟩
      have hnF := hAV hny
      have hNF := hAV hNy
      change f n y' ↔ f N y'
      rw [hnF, hNF]
  exact exists_isClosed_separating_limit_of_locally_eventually_constant
    hopenPath C hC hZ hZC hstable hH hT hsep

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/LimitSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SplitDiskCylinderCoordinates.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private noncomputable def meridianCoordinates (x : E3) : EuclideanSpace ℝ (Fin 2) :=
  x 0 • EuclideanSpace.single 0 1 + x 2 • EuclideanSpace.single 1 1

private theorem meridianCoordinates_apply_zero (x : E3) : meridianCoordinates x 0 = x 0 := by
  simp [meridianCoordinates]

private theorem meridianCoordinates_apply_one (x : E3) : meridianCoordinates x 1 = x 2 := by
  simp [meridianCoordinates]

private theorem norm_meridianCoordinates_sq (x : E3) :
    ‖meridianCoordinates x‖ ^ 2 = x 0 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, meridianCoordinates_apply_zero,
    meridianCoordinates_apply_one]

private theorem continuous_meridianCoordinates : Continuous meridianCoordinates :=
  ((continuous_euclideanApply 0).smul continuous_const).add
    ((continuous_euclideanApply 2).smul continuous_const)

private theorem exists_cylinderPoint (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃ x : E3, x 0 = z 0 ∧ x 1 = t ∧ x 2 = z 1 :=
  ⟨z 0 • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 +
    z 1 • EuclideanSpace.single 2 1, by simp, by simp, by simp⟩

private theorem meridianCoordinates_eq {x : E3} {z : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = z 0)
    (h2 : x 2 = z 1) : meridianCoordinates x = z := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change meridianCoordinates x 0 = z 0
    rw [meridianCoordinates_apply_zero, h0]
  · change meridianCoordinates x 1 = z 1
    rw [meridianCoordinates_apply_one, h2]

private theorem meridianCoordinates_mem_closedBall_iff (x : E3) :
    meridianCoordinates x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      x 0 ^ 2 + x 2 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, ← norm_meridianCoordinates_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg (meridianCoordinates x)]
  · intro h
    nlinarith [norm_nonneg (meridianCoordinates x)]

private theorem meridianCoordinates_mem_sphere_iff (x : E3) :
    meridianCoordinates x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      x 0 ^ 2 + x 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_meridianCoordinates_sq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg (meridianCoordinates x)]

open Classical in
theorem IsTube.exists_unitSolidCylinder_coordinates {K : Geometry.SimplicialComplex ℝ E3}
    {N N' : Set E3} {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {u v : E3} (hu : u ∈ K.vertices) (hv : v ∈ K.vertices)
    (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces) :
    ∃ φ : E3 → E3, ContinuousOn φ unitSolidCylinder ∧ InjOn φ unitSolidCylinder ∧
      φ '' unitSolidCylinder = h '' C u ∪ h '' C v ∧ φ '' unitMeridianDisk = h '' D {u, v} ∧
      φ '' unitMeridianCircle = h '' Dbd {u, v} ∧
      φ 0 = h (({u, v} : Finset E3).centroid ℝ id) := by
  obtain ⟨g, hgc, hgi, hgB, hgS, hg0⟩ :=
    exists_continuous_injective_image_closedBall_eq_stdSimplex
  obtain ⟨ρ, hρ, hρ0, hρD, hρR, -, -⟩ := ht.exists_centered_prism_coordinates hu hv huv he
  let Γ : E3 → (Fin 3 → ℝ) × ℝ := fun x => (g (meridianCoordinates x), x 1)
  have hΓc : Continuous Γ :=
    (hgc.comp continuous_meridianCoordinates).prodMk (continuous_euclideanApply 1)
  have hΓi : Function.Injective Γ := by
    intro x y hxy
    have h1 : g (meridianCoordinates x) = g (meridianCoordinates y) := congrArg Prod.fst hxy
    have h2 : x 1 = y 1 := congrArg Prod.snd hxy
    have h3 := hgi h1
    have h0 : x 0 = y 0 := by
      rw [← meridianCoordinates_apply_zero x, ← meridianCoordinates_apply_zero y, h3]
    have h4 : x 2 = y 2 := by
      rw [← meridianCoordinates_apply_one x, ← meridianCoordinates_apply_one y, h3]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h0
    · exact h2
    · exact h4
  have hΓcyl : Γ '' unitSolidCylinder = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hxst⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxst
      refine ⟨?_, abs_le.mp hx2⟩
      rw [← hgB]
      exact mem_image_of_mem g ((meridianCoordinates_mem_closedBall_iff x).mpr hx1)
    · rintro ⟨hs, htI⟩
      rw [← hgB] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      obtain ⟨x, hx0, hx1, hx2⟩ := exists_cylinderPoint z t
      have hmx : meridianCoordinates x = z := meridianCoordinates_eq hx0 hx2
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · rw [← meridianCoordinates_mem_closedBall_iff, hmx]
        exact hz
      · rw [hx1]
        exact abs_le.mpr htI
      · change (g (meridianCoordinates x), x 1) = (g z, t)
        rw [hmx, hx1]
  have hΓdisk : Γ '' unitMeridianDisk = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)} := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hxst⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxst
      refine ⟨?_, hx2⟩
      rw [← hgB]
      exact mem_image_of_mem g ((meridianCoordinates_mem_closedBall_iff x).mpr hx1)
    · rintro ⟨hs, htI⟩
      rw [← hgB] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      obtain ⟨x, hx0, hx1, hx2⟩ := exists_cylinderPoint z t
      have hmx : meridianCoordinates x = z := meridianCoordinates_eq hx0 hx2
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · rw [← meridianCoordinates_mem_closedBall_iff, hmx]
        exact hz
      · rw [hx1]
        exact htI
      · change (g (meridianCoordinates x), x 1) = (g z, t)
        rw [hmx, hx1]
  have hΓrim : Γ '' unitMeridianCircle = stdSimplexBoundary 2 ×ˢ {(0 : ℝ)} := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hxst⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxst
      refine ⟨?_, hx2⟩
      rw [← hgS]
      exact mem_image_of_mem g ((meridianCoordinates_mem_sphere_iff x).mpr hx1)
    · rintro ⟨hs, htI⟩
      rw [← hgS] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      obtain ⟨x, hx0, hx1, hx2⟩ := exists_cylinderPoint z t
      have hmx : meridianCoordinates x = z := meridianCoordinates_eq hx0 hx2
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · rw [← meridianCoordinates_mem_sphere_iff, hmx]
        exact hz
      · rw [hx1]
        exact htI
      · change (g (meridianCoordinates x), x 1) = (g z, t)
        rw [hmx, hx1]
  have hΓ0 : Γ 0 = (stdCenter 1, 0) := by
    have hm0 : meridianCoordinates 0 = 0 := meridianCoordinates_eq (by simp) (by simp)
    change (g (meridianCoordinates 0), (0 : E3) 1) = (stdCenter 1, 0)
    rw [hm0, hg0]
    simp
  have hmaps : MapsTo Γ unitSolidCylinder (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
    fun x hx => hΓcyl ▸ mem_image_of_mem Γ hx
  have hCN : C u ∪ C v ⊆ N := union_subset (ht.dualCell_subset hu) (ht.dualCell_subset hv)
  have hmaps' : MapsTo (ρ ∘ Γ) unitSolidCylinder N :=
    fun x hx => hCN (hρ.bijOn.mapsTo (hmaps hx))
  have himg : ∀ X : Set E3, (fun x => h (ρ (Γ x))) '' X = h '' (ρ '' (Γ '' X)) := fun X => by
    rw [image_image, image_image]
  refine ⟨fun x => h (ρ (Γ x)),
    ht.continuousOn.comp (hρ.isPiecewiseAffineOn.continuousOn.comp hΓc.continuousOn hmaps)
      hmaps',
    ht.injOn.comp (hρ.bijOn.injOn.comp hΓi.injOn hmaps) hmaps', ?_, ?_, ?_, ?_⟩
  · rw [himg, hΓcyl, hρ.bijOn.image_eq, image_union]
  · rw [himg, hΓdisk, hρD]
  · rw [himg, hΓrim, hρR]
  · change h (ρ (Γ 0)) = _
    rw [hΓ0, hρ0]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SplitDiskCylinderCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerExists.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_fits_image_annulus_of_isRevolvedTorusChain
    {P : Fin 4 → E3} {Dp Dpint : Fin 3 → Set E3} {J : Fin 4 → Set E3}
    {A S T : Fin 3 → Set E3} {φ : E3 → E3}
    (hc : IsRevolvedTorusChain P Dp Dpint J A S T)
    (he : IsEmbedding ((⋃ j, S j).domRestrict φ)) (h307 : Moise307) (j : Fin 3) :
    ∃ R, Fits (φ '' A j) (interior (φ '' S j)) R := by
  have heS : IsEmbedding ((S j).domRestrict φ) :=
    he.comp (IsEmbedding.inclusion (subset_iUnion S j))
  let e : S j ≃ₜ φ '' S j :=
    heS.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict φ (S j)))
  have hS : IsTopologicalSolidTorus (φ '' S j) :=
    ⟨e.symm.trans (Classical.choice (hc.isSolidTorus j))⟩
  obtain ⟨S₁, hS₁, hAS₁, hS₁S, hshell⟩ :=
    exists_innerSolidTorus_toroidalShell_of_annulusImage hc rfl he j
  obtain ⟨R, hR, hS₁R, hRS⟩ := h307 S₁ (φ '' S j) hS₁ hS hS₁S hshell
  exact ⟨R, isCombinatorialSolidTorus_of_hasCylindricalDiagram hR,
    hAS₁.trans (interior_subset.trans hS₁R), hRS⟩

theorem exists_fits_family_pairGP_succ {A U : ℤ → Set E3}
    (hA : ∀ i, IsCompact (A i)) (hU : ∀ i, IsOpen (U i))
    (hseed : ∀ i, ∃ R, Fits (A i) (U i) R) :
    ∃ S : ℤ → Set E3, (∀ i, Fits (A i) (U i) (S i)) ∧ ∀ i, PairGP (S i) (S (i + 1)) := by
  classical
  choose R hR using hseed
  have hodd : ∀ k : ℤ, ∃ Q, Fits (A (2 * k + 1)) (U (2 * k + 1)) Q ∧
      PairGP Q (R (2 * k)) ∧ PairGP Q (R (2 * k + 2)) := by
    intro k
    obtain ⟨Q, hQ, hGP⟩ := exists_generalPosition_solidTorus_relative (hA (2 * k + 1))
      (hU (2 * k + 1)) (hR (2 * k + 1)) ![R (2 * k), R (2 * k + 2)]
      (fun j => by fin_cases j <;> exact (hR _).1)
    exact ⟨Q, hQ, hGP 0, hGP 1⟩
  choose Q hQ hleft hright using hodd
  let S : ℤ → Set E3 := fun i => if i % 2 = 0 then R i else Q (i / 2)
  have heven : ∀ k : ℤ, S (2 * k) = R (2 * k) := by
    intro k
    simp [S]
  have hodd' : ∀ k : ℤ, S (2 * k + 1) = Q k := by
    intro k
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp only [S, ite_eq_right hm, hd]
  refine ⟨S, ?_, ?_⟩
  · intro i
    by_cases hi : i % 2 = 0
    · simpa only [S, ite_eq_left hi] using hR i
    · have heq : i = 2 * (i / 2) + 1 := by omega
      rw [heq, hodd']
      exact hQ _
  · intro i
    by_cases hi : i % 2 = 0
    · have heq : i = 2 * (i / 2) := by omega
      rw [heq, heven, hodd']
      exact (hleft _).symm
    · have heq : i = 2 * (i / 2) + 1 := by omega
      have hs : i + 1 = 2 * (i / 2 + 1) := by omega
      rw [hs, heq, hodd', heven]
      convert hright (i / 2) using 1
      congr 1
      omega

section Leaves

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

open Classical in
theorem exists_canonicalTower (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id)) (hW : IsClosed W)
    (hWint : h '' (D {u, v} \ Dbd {u, v}) \ {P'} ⊆ interior W)
    (hWsub : W ⊆ h '' C u ∪ h '' C v)
    (hWfr : W ∩ frontier (h '' C u ∪ h '' C v) = h '' Dbd {u, v})
    (hWK : W ∩ h '' K.space = {P'}) (h307 : Moise307) {Z : Set E3} (hZ : IsClosed Z)
    (hZD : Disjoint Z (h '' D {u, v})) :
    ∃ (φ : E3 → E3) (Pt : ℤ → E3) (Dp Dpint J A S T S'' T'' : ℤ → Set E3),
      IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
        (interior (h '' C u ∪ h '' C v)) P' ∧ ∀ i, Disjoint (φ '' S i) Z := by
  let _ := hW
  let _ := hWsub
  let _ := hWK
  obtain ⟨φ, hφc, hφi, hφY, hφD, hφR, hφ0⟩ :=
    ht.exists_unitSolidCylinder_coordinates hu hv huv he
  rw [← hP'] at hφ0
  have hint : interior (h '' C u ∪ h '' C v) = φ '' interior unitSolidCylinder := by
    rw [← hφY]
    exact interior_image_eq_image_interior_of_isCompact isCompact_unitSolidCylinder hφc hφi
  have hDcyl : unitMeridianDisk ⊆ unitSolidCylinder := unitMeridianDisk_subset_unitSolidCylinder
  have hRcyl : unitMeridianCircle ⊆ unitSolidCylinder :=
    unitMeridianCircle_subset_unitMeridianDisk.trans hDcyl
  have h0cyl : (0 : E3) ∈ unitSolidCylinder := interior_subset zero_mem_interior_unitSolidCylinder
  have hO : IsOpen (interior unitSolidCylinder ∩ φ ⁻¹' (interior W ∩ Zᶜ)) :=
    (hφc.mono interior_subset).isOpen_inter_preimage isOpen_interior
      (isOpen_interior.inter hZ.isOpen_compl)
  have hMO : unitMeridianDisk \ (unitMeridianCircle ∪ {0}) ⊆
      interior unitSolidCylinder ∩ φ ⁻¹' (interior W ∩ Zᶜ) := by
    intro x hx
    have hxD : x ∈ unitMeridianDisk := hx.1
    have hφxD : φ x ∈ h '' D {u, v} := hφD ▸ mem_image_of_mem φ hxD
    refine ⟨unitMeridianDisk_sdiff_subset_interior hx, hWint ⟨?_, ?_⟩,
      fun hxZ => disjoint_left.mp hZD hxZ hφxD⟩
    · obtain ⟨d, hd, hdx⟩ := hφxD
      refine ⟨d, ⟨hd, fun hdb => hx.2 (Or.inl ?_)⟩, hdx⟩
      obtain ⟨y, hy, hyx⟩ : φ x ∈ φ '' unitMeridianCircle := hφR ▸ ⟨d, hdb, hdx⟩
      rw [← hφi (hRcyl hy) (hDcyl hxD) hyx]
      exact hy
    · intro hxP
      exact hx.2 (Or.inr (hφi (hDcyl hxD) h0cyl ((mem_singleton_iff.mp hxP).trans hφ0.symm)))
  obtain ⟨Pt, Dp, Dpint, J, A, S, T, hbase, hSO, hAc, hapart, hAun, hlow, hup, hlf⟩ :=
    exists_isRevolvedTorusChain_tower hO hMO
  have hScyl : ∀ i, S i ⊆ unitSolidCylinder := fun i =>
    (hSO i).trans (inter_subset_left.trans interior_subset)
  have hAS : ∀ i, A i ⊆ S i := fun i => by
    have h1 := ((hbase i).annulusSubset 0).trans interior_subset
    simpa using h1
  have hemb : IsEmbedding (unitSolidCylinder.domRestrict φ) := by
    have : CompactSpace unitSolidCylinder :=
      isCompact_iff_compactSpace.mp isCompact_unitSolidCylinder
    exact ((continuousOn_iff_continuous_domRestrict.mp hφc).isClosedEmbedding
      hφi.injective).toIsEmbedding
  have hembi : ∀ i, IsEmbedding ((⋃ j : Fin 3, S (i + ((j : ℕ) : ℤ))).domRestrict φ) :=
    fun i => hemb.comp (IsEmbedding.inclusion (iUnion_subset fun _ => hScyl _))
  have hclos : ∀ X ⊆ unitSolidCylinder, closure (φ '' X) = φ '' closure X := by
    intro X hX
    have hcl : closure X ⊆ unitSolidCylinder :=
      closure_minimal hX isCompact_unitSolidCylinder.isClosed
    exact (image_closure_of_isCompact
      (isCompact_unitSolidCylinder.of_isClosed_subset isClosed_closure hcl) (hφc.mono hcl)).symm
  have hAcpt : ∀ i, IsCompact (φ '' A i) := fun i =>
    (hAc i).image_of_continuousOn (hφc.mono ((hAS i).trans (hScyl i)))
  have hφS : ∀ i, φ '' S i ⊆ interior W ∩ Zᶜ := fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact (hSO i hx).2
  have hφSI : ∀ i, φ '' S i ⊆ interior (h '' C u ∪ h '' C v) := fun i => by
    rw [hint]
    exact image_mono fun x hx => (hSO i hx).1
  have hP'I : P' ∈ interior (h '' C u ∪ h '' C v) := by
    rw [hint, ← hφ0]
    exact mem_image_of_mem φ zero_mem_interior_unitSolidCylinder
  have hapart' : ∀ i k : ℤ, 2 ≤ |i - k| → Disjoint (φ '' S i) (φ '' S k) := fun i k hik =>
    (hapart i k hik).image hφi (hScyl i) (hScyl k)
  have h0D : (0 : E3) ∈ unitMeridianDisk := ⟨by simp, by simp⟩
  have hann : φ '' (⋃ i, A i) = h '' D {u, v} \ (h '' Dbd {u, v} ∪ {P'}) := by
    rw [hAun, (hφi.mono hDcyl).image_sdiff_subset
      (union_subset unitMeridianCircle_subset_unitMeridianDisk (singleton_subset_iff.mpr h0D)),
      image_union, image_singleton, hφD, hφR, hφ0]
  have hlow' : ∀ m : ℤ, closure (⋃ i, ⋃ (_ : i ≤ m), φ '' S i) =
      (⋃ i, ⋃ (_ : i ≤ m), φ '' S i) ∪ {P'} := by
    intro m
    have hsub : (⋃ i, ⋃ (_ : i ≤ m), S i) ⊆ unitSolidCylinder :=
      iUnion₂_subset fun i _ => hScyl i
    have himg : (⋃ i, ⋃ (_ : i ≤ m), φ '' S i) = φ '' ⋃ i, ⋃ (_ : i ≤ m), S i := by
      simp only [image_iUnion]
    rw [himg, hclos _ hsub, hlow m, image_union, image_singleton, hφ0]
  have hup' : ∀ m : ℤ, closure (⋃ i, ⋃ (_ : m ≤ i), φ '' S i) =
      (⋃ i, ⋃ (_ : m ≤ i), φ '' S i) ∪ h '' Dbd {u, v} := by
    intro m
    have hsub : (⋃ i, ⋃ (_ : m ≤ i), S i) ⊆ unitSolidCylinder :=
      iUnion₂_subset fun i _ => hScyl i
    have himg : (⋃ i, ⋃ (_ : m ≤ i), φ '' S i) = φ '' ⋃ i, ⋃ (_ : m ≤ i), S i := by
      simp only [image_iUnion]
    rw [himg, hclos _ hsub, hup m, image_union, hφR]
  have hlf' : ∀ x ∈ interior (h '' C u ∪ h '' C v), x ≠ P' →
      ∃ U ∈ 𝓝 x, {i | (φ '' S i ∩ U).Nonempty}.Finite := by
    intro x hx hxP
    have hx' := hx
    rw [hint] at hx'
    obtain ⟨y, hyI, rfl⟩ := hx'
    have hyC : y ∈ unitSolidCylinder := interior_subset hyI
    have hy0 : y ≠ 0 := fun h0 => hxP (by rw [h0, hφ0])
    have hyR : y ∉ unitMeridianCircle := by
      intro hyR
      have h1 : φ y ∈ h '' Dbd {u, v} := hφR ▸ mem_image_of_mem φ hyR
      rw [← hWfr] at h1
      exact disjoint_left.mp disjoint_interior_frontier hx h1.2
    obtain ⟨U, hU, hfin⟩ := hlf y hyC hy0 hyR
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hK : IsClosed (φ '' (unitSolidCylinder \ Metric.ball y δ)) :=
      ((isCompact_unitSolidCylinder.diff Metric.isOpen_ball).image_of_continuousOn
        (hφc.mono sdiff_subset)).isClosed
    refine ⟨(φ '' (unitSolidCylinder \ Metric.ball y δ))ᶜ, hK.isOpen_compl.mem_nhds ?_,
      hfin.subset ?_⟩
    · rintro ⟨z, ⟨hzC, hzB⟩, hzy⟩
      have hzy' := hφi hzC hyC hzy
      subst hzy'
      exact hzB (Metric.mem_ball_self hδ)
    · rintro i ⟨_, ⟨z, hz, rfl⟩, hzV⟩
      refine ⟨z, hz, hball ?_⟩
      by_contra hzB
      exact hzV ⟨z, ⟨hScyl i hz, hzB⟩, rfl⟩
  have hseed : ∀ i, ∃ R, Fits (φ '' A i) (interior (φ '' S i)) R := fun i => by
    simpa using exists_fits_image_annulus_of_isRevolvedTorusChain (hbase i) (hembi i) h307
      (0 : Fin 3)
  obtain ⟨R, hR, hGP⟩ := exists_fits_family_pairGP_succ hAcpt (fun _ => isOpen_interior) hseed
  refine ⟨φ, Pt, Dp, Dpint, J, A, S, T, R, fun i => frontier (R i),
    { config := ?_
      apart := hapart'
      annuliEq := hann
      subsetW := fun i => (hφS i).trans (inter_subset_left.trans interior_subset)
      subsetInterior := hφSI
      centerMemInterior := hP'I
      closureLower := hlow'
      closureUpper := hup'
      locallyFinite := hlf' }, fun i => ?_⟩
  · intro i
    refine
      { base := hbase i
        unionEq := rfl
        isEmbedding := hembi i
        isPolyhedralSolidTorus := fun j => (hR _).1
        boundaryEq := fun _ => rfl
        annulusImageSubset := fun j => (hR _).2.1
        innerSubset := fun j => (hR _).2.2
        crossing := ?_
        polygons := ?_ }
    · intro j
      fin_cases j
      · simpa using (hGP i).1
      · simpa [add_assoc] using (hGP (i + 1)).1
    · intro j
      fin_cases j
      · simpa using (hGP i).2
      · simpa [add_assoc] using (hGP (i + 1)).2
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxZ
    exact (hSO i hx).2.2 hxZ

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerExists.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section31CanonicalConfiguration.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Revolution

theorem revolutionOf_union (X Y : Set (EuclideanSpace ℝ (Fin 3))) :
    revolutionOf (X ∪ Y) = revolutionOf X ∪ revolutionOf Y := by
  ext p
  simp only [revolutionOf, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨q, hq | hq, hrest⟩
    · exact Or.inl ⟨q, hq, hrest⟩
    · exact Or.inr ⟨q, hq, hrest⟩
  · rintro (⟨q, hq, hrest⟩ | ⟨q, hq, hrest⟩)
    · exact ⟨q, Or.inl hq, hrest⟩
    · exact ⟨q, Or.inr hq, hrest⟩

theorem revolutionOf_inter (X Y : Set (EuclideanSpace ℝ (Fin 3))) :
    revolutionOf X ∩ revolutionOf Y = revolutionOf (X ∩ Y) := by
  ext p
  constructor
  · rintro ⟨⟨q, hqX, hq2, hq0, hq1, hqsq⟩, ⟨q', hq'Y, hq'2, hq'0, hq'1, hq'sq⟩⟩
    have h0 : q 0 = q' 0 := (sq_eq_sq₀ hq0 hq'0).mp (hqsq.trans hq'sq.symm)
    have hqq' : q = q' := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact h0
      · exact hq1.trans hq'1.symm
      · exact hq2.trans hq'2.symm
    exact ⟨q, ⟨hqX, hqq' ▸ hq'Y⟩, hq2, hq0, hq1, hqsq⟩
  · rintro ⟨q, ⟨hqX, hqY⟩, hrest⟩
    exact ⟨⟨q, hqX, hrest⟩, ⟨q, hqY, hrest⟩⟩

theorem revolutionOf_empty : revolutionOf ∅ = ∅ := by
  ext p
  simp [revolutionOf]

theorem mem_revolutionOf_self {X : Set (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ X) (h2 : q 2 = 0) (h0 : 0 ≤ q 0) : q ∈ revolutionOf X :=
  ⟨q, hq, h2, h0, rfl, by rw [h2]; ring⟩

theorem isCompact_revolutionOf {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsCompact X) :
    IsCompact (revolutionOf X) := by
  obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall 0
  have hC : IsCompact ({z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 ∈ X} ∩
      ({z | z.1 2 = 0} ∩ ({z | 0 ≤ z.1 0} ∩
        ({z | z.1 1 = z.2 1} ∩ {z | z.1 0 ^ 2 = z.2 0 ^ 2 + z.2 2 ^ 2})))) := by
    refine (hX.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)).of_isClosed_subset
      ((hX.isClosed.preimage continuous_fst).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          ((isClosed_le continuous_const (by fun_prop)).inter
            ((isClosed_eq (by fun_prop) (by fun_prop)).inter
              (isClosed_eq (by fun_prop) (by fun_prop)))))) ?_
    rintro ⟨q, p⟩ ⟨hqX, hq2, -, hq1, hqsq⟩
    have hq2' : q 2 = 0 := hq2
    have hq1' : q 1 = p 1 := hq1
    have hqsq' : q 0 ^ 2 = p 0 ^ 2 + p 2 ^ 2 := hqsq
    have hqR : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp (hR hqX)
    refine ⟨hqX, mem_closedBall_zero_iff.mpr (le_trans ?_ hqR)⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    change ‖p‖ ^ 2 ≤ ‖q‖ ^ 2
    have h1 := EuclideanSpace.real_norm_sq_eq p
    have h2 := EuclideanSpace.real_norm_sq_eq q
    rw [Fin.sum_univ_three] at h1 h2
    rw [hq2', hq1', hqsq', zero_pow two_ne_zero, add_zero] at h2
    linarith
  convert hC.image continuous_snd using 1
  ext p
  constructor
  · rintro ⟨q, hq, h2, h0, h1, hsq⟩
    exact ⟨(q, p), ⟨hq, h2, h0, h1, hsq⟩, rfl⟩
  · rintro ⟨⟨q, p'⟩, ⟨hq, h2, h0, h1, hsq⟩, rfl⟩
    exact ⟨q, hq, h2, h0, h1, hsq⟩

end Revolution

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isEmbedding_domRestrict_mono {f : X → Y} {N S : Set X}
    (hf : IsEmbedding (N.domRestrict f)) (hS : S ⊆ N) : IsEmbedding (S.domRestrict f) :=
  hf.comp (IsEmbedding.inclusion hS)

private noncomputable def domRestrictImageHomeomorph {f : X → Y} {S : Set X}
    (hf : IsEmbedding (S.domRestrict f)) : S ≃ₜ f '' S :=
  hf.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict f S))

theorem isTopologicalSolidTorus_image_of_isEmbedding {f : X → Y} {S : Set X}
    (hf : IsEmbedding (S.domRestrict f)) (hS : IsTopologicalSolidTorus S) :
    IsTopologicalSolidTorus (f '' S) :=
  ⟨(domRestrictImageHomeomorph hf).symm.trans (Classical.choice hS)⟩

theorem isSpine_image_of_isEmbedding {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S J : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsEmbedding (S.domRestrict f))
    (hJ : IsSpine S J) : IsSpine (f '' S) (f '' J) := by
  obtain ⟨φ, p, hp, hJ⟩ := hJ
  refine ⟨φ.trans (domRestrictImageHomeomorph hf), p, hp, ?_⟩
  rw [hJ]
  simp only [image_image]
  rfl

end Transport

section FundamentalGroupTransfer

private theorem isClosed_of_isTopologicalSolidTorus {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsTopologicalSolidTorus S) : IsClosed S := by
  let φ : S ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Classical.choice hS
  let _ : CompactSpace S := φ.symm.compactSpace
  exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed

private theorem pathConnectedSpace_of_isTopologicalSolidTorus
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S) :
    PathConnectedSpace S := by
  let φ : S ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Classical.choice hS
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
    norm_num
  have hD : PathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hC : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  exact φ.symm.surjective.pathConnectedSpace φ.symm.continuous

theorem fundamentalGroup_map_inclusion_bijective_of_isSpine_of_subset_interior
    {S T J : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsTopologicalSolidTorus S)
    (hT : IsTopologicalSolidTorus T) (hST : S ⊆ interior T) (hJ : IsSpine T J) (hJS : J ⊆ S)
    (x : J) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion (hST.trans interior_subset),
        continuous_inclusion (hST.trans interior_subset)⟩ : C(S, T)) (Set.inclusion hJS x)) := by
  have hST' : S ⊆ T := hST.trans interior_subset
  let iJS : C(J, S) := ⟨Set.inclusion hJS, continuous_inclusion hJS⟩
  let iST : C(S, T) := ⟨Set.inclusion hST', continuous_inclusion hST'⟩
  have hJT : Function.Bijective (FundamentalGroup.map (iST.comp iJS) x) := by
    have hbij := fundamentalGroup_map_inclusion_bijective_of_isSpine hJ (hJS.trans hST') x
    have heq : (⟨Set.inclusion (hJS.trans hST'), continuous_inclusion (hJS.trans hST')⟩ :
        C(J, T)) = iST.comp iJS := ContinuousMap.ext fun _ => rfl
    rw [heq] at hbij
    exact hbij
  have hJS' : Function.Bijective (FundamentalGroup.map iJS x) :=
    fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus hS hT hST hJ
      hJS x
  rw [fundamentalGroup_map_continuousMap_comp, MonoidHom.coe_comp] at hJT
  exact (Function.Bijective.of_comp_iff _ hJS').mp hJT

theorem fundamentalGroup_map_inclusion_transfer {G S U : Set (EuclideanSpace ℝ (Fin 3))}
    (hGS : G ⊆ S) (hSU : S ⊆ U) (x : G)
    (hbij : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S, U)) (Set.inclusion hGS x))) :
    (Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) x) ↔
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion (hGS.trans hSU), continuous_inclusion (hGS.trans hSU)⟩ : C(G, U)) x)) ∧
    ((∀ g, FundamentalGroup.map
        (⟨Set.inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) x g = 1) ↔
      ∀ g, FundamentalGroup.map
        (⟨Set.inclusion (hGS.trans hSU), continuous_inclusion (hGS.trans hSU)⟩ : C(G, U)) x g
          = 1) := by
  let iGS : C(G, S) := ⟨Set.inclusion hGS, continuous_inclusion hGS⟩
  let iSU : C(S, U) := ⟨Set.inclusion hSU, continuous_inclusion hSU⟩
  have heq : (⟨Set.inclusion (hGS.trans hSU), continuous_inclusion (hGS.trans hSU)⟩ :
      C(G, U)) = iSU.comp iGS := ContinuousMap.ext fun _ => rfl
  rw [heq, fundamentalGroup_map_continuousMap_comp]
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.coe_comp]
    exact (Function.Surjective.of_comp_iff' hbij _).symm
  · constructor
    · intro hone g
      rw [MonoidHom.comp_apply, hone g, map_one]
    · intro hone g
      apply hbij.1
      rw [map_one, ← MonoidHom.comp_apply]
      exact hone g

theorem fundamentalGroup_map_inclusion_transfer_pair
    {G Sa Sb U : Set (EuclideanSpace ℝ (Fin 3))} (hGa : G ⊆ Sa) (hGb : G ⊆ Sb)
    (hSaU : Sa ⊆ U) (hSbU : Sb ⊆ U) (x : G)
    (hbija : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSaU, continuous_inclusion hSaU⟩ : C(Sa, U)) (Set.inclusion hGa x)))
    (hbijb : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSbU, continuous_inclusion hSbU⟩ : C(Sb, U)) (Set.inclusion hGb x))) :
    (Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hGa, continuous_inclusion hGa⟩ : C(G, Sa)) x) ↔
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hGb, continuous_inclusion hGb⟩ : C(G, Sb)) x)) ∧
    ((∀ g, FundamentalGroup.map
        (⟨Set.inclusion hGa, continuous_inclusion hGa⟩ : C(G, Sa)) x g = 1) ↔
      ∀ g, FundamentalGroup.map
        (⟨Set.inclusion hGb, continuous_inclusion hGb⟩ : C(G, Sb)) x g = 1) := by
  obtain ⟨h1a, h2a⟩ := fundamentalGroup_map_inclusion_transfer hGa hSaU x hbija
  obtain ⟨h1b, h2b⟩ := fundamentalGroup_map_inclusion_transfer hGb hSbU x hbijb
  exact ⟨h1a.trans h1b.symm, h2a.trans h2b.symm⟩

end FundamentalGroupTransfer

section Leaves

theorem exists_generalPosition_solidTorus_triple
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {J : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))} {A S T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {N : Set (EuclideanSpace ℝ (Fin 3))} {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : IsRevolvedTorusChain P D Dint J A S T) (hN : N = ⋃ j, S j)
    (hh : IsEmbedding (N.domRestrict h)) (S' : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)))
    (hS' : ∀ j, IsCombinatorialSolidTorus (S' j) ∧ h '' A j ⊆ interior (S' j) ∧
      S' j ⊆ interior (h '' S j)) :
    ∃ S'' : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ j, IsCombinatorialSolidTorus (S'' j) ∧ h '' A j ⊆ interior (S'' j) ∧
        S'' j ⊆ interior (h '' S j)) ∧
      (∀ j : Fin 2, ∀ x ∈ frontier (S'' j.castSucc) ∩ frontier (S'' j.succ),
        HasPLCrossingAt (frontier (S'' j.castSucc)) (frontier (S'' j.succ)) x) ∧
      ∀ j : Fin 2, ∃ (ι : Type) (_ : Finite ι) (G : ι → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, IsPLSphere 1 (G i)) ∧ (Pairwise fun i i' => Disjoint (G i) (G i')) ∧
          frontier (S'' j.castSucc) ∩ frontier (S'' j.succ) = ⋃ i, G i := by
  have hSN : ∀ j, S j ⊆ N := fun j => by
    rw [hN]
    exact subset_iUnion S j
  have hA : ∀ j, IsCompact (h '' A j) := fun j => by
    have hseg : IsCompact (A j) := by
      rw [hc.annulusEq j, segment_eq_image ℝ]
      exact isCompact_revolutionOf (isCompact_Icc.image (by fun_prop))
    refine hseg.image_of_continuousOn ?_
    exact (continuousOn_iff_continuous_domRestrict.mpr hh.continuous).mono
      ((hc.annulusSubset j).trans (interior_subset.trans (hSN j)))
  obtain ⟨S₁, hS₁, hGP₁⟩ := exists_generalPosition_solidTorus_relative (hA 1) isOpen_interior
    (hS' 1) ![S' 0] (fun i => by fin_cases i; exact (hS' 0).1)
  obtain ⟨S₂, hS₂, hGP₂⟩ := exists_generalPosition_solidTorus_relative (hA 2) isOpen_interior
    (hS' 2) ![S' 0, S₁] (fun i => by
      fin_cases i
      · exact (hS' 0).1
      · exact hS₁.1)
  have h01 : PairGP (S' 0) S₁ := (hGP₁ 0).symm
  have h12 : PairGP S₁ S₂ := (hGP₂ 1).symm
  refine ⟨![S' 0, S₁, S₂], fun j => ?_, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact hS' 0
    · exact hS₁
    · exact hS₂
  · fin_cases j
    · exact h01.1
    · exact h12.1
  · fin_cases j
    · exact h01.2
    · exact h12.2

end Leaves

section Inhabitants

theorem isRevolvedTorusChain_of_isPlanarCellChain {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))} (hc : IsPlanarCellChain P D Dint) :
    IsRevolvedTorusChain P D Dint (fun j => revolutionOf {P j})
      (fun j => revolutionOf (segment ℝ (P j.castSucc) (P j.succ)))
      (fun j => revolutionOf (D j)) (fun j => frontier (revolutionOf (D j))) := by
  refine ⟨hc, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun j => ?_, fun _ => rfl, fun j => ?_⟩
  · obtain ⟨φ, -, -, -⟩ := isSpine_revolutionOf_of_mem_cellInterior (hc.cell j) (hc.halfPlane j)
      (hc.segmentSubset j (left_mem_segment ℝ _ _))
    exact ⟨φ.symm⟩
  · exact (revolutionOf_mono (hc.segmentSubset j)).trans
      (revolutionOf_cellInterior_subset_interior (hc.cell j) (hc.halfPlane j))

theorem isRevolvedTorusChain_standard :
    IsRevolvedTorusChain standardChainPoint standardChainCell standardChainCellInterior
      (fun j => revolutionOf {standardChainPoint j})
      (fun j => revolutionOf (segment ℝ (standardChainPoint j.castSucc)
        (standardChainPoint j.succ)))
      (fun j => revolutionOf (standardChainCell j))
      (fun j => frontier (revolutionOf (standardChainCell j))) :=
  isRevolvedTorusChain_of_isPlanarCellChain isPlanarCellChain_standard

end Inhabitants

section Assemblies

theorem moise313 : Moise313 := by
  intro P D Dint J A S T N h S'' T'' hc
  have hinj : InjOn h N := Set.injOn_iff_injective.mpr hc.isEmbedding.injective
  have hSN : ∀ j, S j ⊆ N := fun j => by
    rw [hc.unionEq]
    exact subset_iUnion S j
  have hS02 : S 0 ∩ S 2 = ∅ := by
    rw [hc.base.solidEq 0, hc.base.solidEq 2, revolutionOf_inter, hc.base.chain.apart,
      revolutionOf_empty]
  have himg : h '' S 0 ∩ h '' S 2 = ∅ := by
    rw [← hinj.image_inter (hSN 0) (hSN 2), hS02, image_empty]
  refine subset_empty_iff.mp ?_
  calc S'' 0 ∩ S'' 2 ⊆ h '' S 0 ∩ h '' S 2 :=
        inter_subset_inter ((hc.innerSubset 0).trans interior_subset)
          ((hc.innerSubset 2).trans interior_subset)
    _ = ∅ := himg

theorem moise312 : Moise312 := by
  intro P D Dint J A S T N h S'' T'' hc j k hk hsub x
  have hSN : S j ⊆ N := by
    rw [hc.unionEq]
    exact subset_iUnion S j
  have hemb : IsEmbedding ((S j).domRestrict h) := isEmbedding_domRestrict_mono hc.isEmbedding hSN
  have hPk : P k ∈ Dint j := by
    rcases hk with rfl | rfl
    · exact hc.base.chain.segmentSubset j (left_mem_segment ℝ _ _)
    · exact hc.base.chain.segmentSubset j (right_mem_segment ℝ _ _)
  have hspine : IsSpine (S j) (J k) := by
    rw [hc.base.solidEq j, hc.base.circleEq k]
    exact isSpine_revolutionOf_of_mem_cellInterior (hc.base.chain.cell j)
      (hc.base.chain.halfPlane j) hPk
  have hT : IsTopologicalSolidTorus (h '' S j) :=
    isTopologicalSolidTorus_image_of_isEmbedding hemb (hc.base.isSolidTorus j)
  exact (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
    (hc.isPolyhedralSolidTorus j).1 hT (hc.innerSubset j)
    (isSpine_image_of_isEmbedding hemb hspine) hsub x).2

theorem moise311 (h307 : Moise307) : Moise311 := by
  intro P D Dint J A S T N h hc hN hh
  have hSN : ∀ j, S j ⊆ N := fun j => by
    rw [hN]
    exact subset_iUnion S j
  have hT : ∀ j, IsTopologicalSolidTorus (h '' S j) := fun j =>
    isTopologicalSolidTorus_image_of_isEmbedding (isEmbedding_domRestrict_mono hh (hSN j))
      (hc.isSolidTorus j)
  have hstep : ∀ j, ∃ S' : Set (EuclideanSpace ℝ (Fin 3)), IsCombinatorialSolidTorus S' ∧
      h '' A j ⊆ interior S' ∧ S' ⊆ interior (h '' S j) := by
    intro j
    obtain ⟨S₁, hS₁, hAS₁, hS₁S, hshell⟩ :=
      exists_innerSolidTorus_toroidalShell_of_annulusImage hc hN hh j
    obtain ⟨S', hcyl, hS₁S', hS'S⟩ := h307 S₁ (h '' S j) hS₁ (hT j) hS₁S hshell
    exact ⟨S', isCombinatorialSolidTorus_of_hasCylindricalDiagram hcyl,
      hAS₁.trans (interior_subset.trans hS₁S'), hS'S⟩
  choose S' hS' using hstep
  obtain ⟨S'', hS'', hcross, hpoly⟩ := exists_generalPosition_solidTorus_triple hc hN hh S' hS'
  exact ⟨S'', fun j => frontier (S'' j),
    { base := hc
      unionEq := hN
      isEmbedding := hh
      isPolyhedralSolidTorus := fun j => (hS'' j).1
      boundaryEq := fun _ => rfl
      annulusImageSubset := fun j => (hS'' j).2.1
      innerSubset := fun j => (hS'' j).2.2
      crossing := hcross
      polygons := hpoly }⟩

theorem exists_isCanonicalConfiguration_standard (h307 : Moise307) :
    ∃ S'' T'' : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)),
      IsCanonicalConfiguration standardChainPoint standardChainCell standardChainCellInterior
        (fun j => revolutionOf {standardChainPoint j})
        (fun j => revolutionOf (segment ℝ (standardChainPoint j.castSucc)
          (standardChainPoint j.succ)))
        (fun j => revolutionOf (standardChainCell j))
        (fun j => frontier (revolutionOf (standardChainCell j)))
        (⋃ j, revolutionOf (standardChainCell j)) id S'' T'' :=
  moise311 h307 _ _ _ _ _ _ _ _ id isRevolvedTorusChain_standard rfl IsEmbedding.subtypeVal

theorem polygon_dichotomy_of_carrier {Sa Sb U K Z G : Set (EuclideanSpace ℝ (Fin 3))}
    (hSa : IsCombinatorialSolidTorus Sa) (hSb : IsCombinatorialSolidTorus Sb)
    (hSaU : Sa ⊆ U) (hSbU : Sb ⊆ U)
    (hUa : ∀ x : Sa, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSaU, continuous_inclusion hSaU⟩ : C(Sa, U)) x))
    (hUb : ∀ x : Sb, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSbU, continuous_inclusion hSbU⟩ : C(Sb, U)) x))
    (hK : IsPLSphere 1 K) (hKa : K ⊆ frontier Sa) (hKb : K ⊆ interior Sb)
    (hKgen : CarriesFundamentalGroupOnto K Sa) (hZ : Z.Nonempty) (hZa : Z ⊆ interior Sa)
    (hZb : Z ⊆ interior Sb) (hZgen : CarriesFundamentalGroupOnto Z Sb)
    (hG : IsPLSphere 1 G) (hGa : G ⊆ frontier Sa) (hGb : G ⊆ frontier Sb) :
    ((∀ hsub : G ⊆ Sa, ∀ x : G, Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, Sa)) x)) ∧
      ∀ hsub : G ⊆ Sb, ∀ x : G, Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, Sb)) x)) ∨
    ((∃ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ frontier Sa ∧
          G = r '' stdSimplexBoundary 2) ∧
      ∃ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ frontier Sb ∧
          G = r '' stdSimplexBoundary 2) := by
  have hGK : Disjoint G K := (disjoint_interior_frontier (s := Sb)).symm.mono hGb hKb
  have hGSa : G ⊆ Sa := hGa.trans (isClosed_of_isTopologicalSolidTorus hSa.1).frontier_subset
  have hGSb : G ⊆ Sb := hGb.trans (isClosed_of_isTopologicalSolidTorus hSb.1).frontier_subset
  have htransfer := fun x : G =>
    fundamentalGroup_map_inclusion_transfer_pair hGSa hGSb hSaU hSbU x (hUa _) (hUb _)
  rcases carriesGenerator_or_exists_isPLCell_of_polygon_disjoint_carrier hSa hK hKa hKgen hG hGa
    hGK with hgen | ⟨Δ, r, hr, hΔ, hGΔ⟩
  · left
    exact ⟨fun hsub x => hgen.2 hsub x, fun hsub x => (htransfer x).1.mp (hgen.2 hGSa x)⟩
  · right
    refine ⟨⟨Δ, r, hr, hΔ, hGΔ⟩, ?_⟩
    have hGΔ' : G ⊆ Δ := by
      rw [hGΔ, ← hr.1.image_eq]
      exact image_mono fun y hy => hy.1
    have hΔSa : Δ ⊆ Sa := hΔ.trans (isClosed_of_isTopologicalSolidTorus hSa.1).frontier_subset
    have hnull : ∀ (x : G) (g : FundamentalGroup G x), FundamentalGroup.map
        (⟨Set.inclusion hGSa, continuous_inclusion hGSa⟩ : C(G, Sa)) x g = 1 := fun x g =>
      DifferentialGeometry.Topology.fundamentalGroup_map_eq_one_of_nullhomotopic _
        (IsPLBall.nullhomotopic_inclusion (⟨r, hr⟩ : IsPLBall 2 Δ) hGΔ' hΔSa) x g
    have hΔZ : Disjoint Δ Z := (disjoint_interior_frontier (s := Sa)).symm.mono hΔ hZa
    exact exists_isPLCell_frontier_of_polygon_nullhomotopic hSb hGb hr hGΔ hΔZ hZ hZb hZgen
      fun _ x g => (htransfer x).2.mp (hnull x) g

theorem moise314_pair {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))} {J : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))}
    {A S T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))} {N : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S'' T'' : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCanonicalConfiguration P D Dint J A S T N h S'' T'') (a b : Fin 3) (m o : Fin 4)
    (hma : m = a.castSucc ∨ m = a.succ) (hmb : m = b.castSucc ∨ m = b.succ)
    (hob : o = b.castSucc ∨ o = b.succ) (hPo : P o ∉ D a)
    (hunion : ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
      IsTopologicalCellWithInterior 2 (D a ∪ D b) Eint ∧ P m ∈ Eint)
    {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : IsPLSphere 1 G) (hGa : G ⊆ T'' a)
    (hGb : G ⊆ T'' b) :
    ((∀ hsub : G ⊆ S'' a, ∀ x : G, Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' a)) x)) ∧
      ∀ hsub : G ⊆ S'' b, ∀ x : G, Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' b)) x)) ∨
    ((∃ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T'' a ∧
          G = r '' stdSimplexBoundary 2) ∧
      ∃ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T'' b ∧
          G = r '' stdSimplexBoundary 2) := by
  have hSN : ∀ j, S j ⊆ N := fun j => by
    rw [hc.unionEq]
    exact subset_iUnion S j
  have hJN : ∀ (j : Fin 3) (k : Fin 4), (k = j.castSucc ∨ k = j.succ) → J k ⊆ N :=
    fun j k hk => ((hc.base.circle_subset_annulus j k hk).trans (hc.base.annulusSubset j)).trans
      (interior_subset.trans (hSN j))
  have hinj : InjOn h N := Set.injOn_iff_injective.mpr hc.isEmbedding.injective
  have hPmem : ∀ (j : Fin 3) (k : Fin 4), (k = j.castSucc ∨ k = j.succ) → P k ∈ Dint j := by
    intro j k hk
    rcases hk with rfl | rfl
    · exact hc.base.chain.segmentSubset j (left_mem_segment ℝ _ _)
    · exact hc.base.chain.segmentSubset j (right_mem_segment ℝ _ _)
  have hT : ∀ j, IsTopologicalSolidTorus (h '' S j) := fun j =>
    isTopologicalSolidTorus_image_of_isEmbedding
      (isEmbedding_domRestrict_mono hc.isEmbedding (hSN j)) (hc.base.isSolidTorus j)
  have hspine : ∀ (j : Fin 3) (k : Fin 4), (k = j.castSucc ∨ k = j.succ) →
      IsSpine (h '' S j) (h '' J k) := by
    intro j k hk
    refine isSpine_image_of_isEmbedding (isEmbedding_domRestrict_mono hc.isEmbedding (hSN j)) ?_
    rw [hc.base.solidEq j, hc.base.circleEq k]
    exact isSpine_revolutionOf_of_mem_cellInterior (hc.base.chain.cell j)
      (hc.base.chain.halfPlane j) (hPmem j k hk)
  have hgen : ∀ (j : Fin 3) (k : Fin 4), (k = j.castSucc ∨ k = j.succ) →
      CarriesFundamentalGroupOnto (h '' J k) (S'' j) := fun j k hk =>
    ⟨hc.image_circle_subset j k hk, fun hsub x =>
      (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_isTopologicalSolidTorus
        (hc.isPolyhedralSolidTorus j).1 (hT j) (hc.innerSubset j) (hspine j k hk) hsub x).2⟩
  have hZa : h '' J m ⊆ interior (S'' a) :=
    (image_mono (hc.base.circle_subset_annulus a m hma)).trans (hc.annulusImageSubset a)
  have hZb : h '' J m ⊆ interior (S'' b) :=
    (image_mono (hc.base.circle_subset_annulus b m hmb)).trans (hc.annulusImageSubset b)
  have hZne : (h '' J m).Nonempty := by
    obtain ⟨h2, h0⟩ := hc.base.chain.halfPlane a (P m)
      (hc.base.chain.interiorSubset a (hPmem a m hma))
    refine ⟨h (P m), P m, ?_, rfl⟩
    rw [hc.base.circleEq m]
    exact mem_revolutionOf_self (mem_singleton _) h2 h0.le
  have hZ₀ne : (h '' J o).Nonempty := by
    obtain ⟨h2, h0⟩ := hc.base.chain.halfPlane b (P o)
      (hc.base.chain.interiorSubset b (hPmem b o hob))
    refine ⟨h (P o), P o, ?_, rfl⟩
    rw [hc.base.circleEq o]
    exact mem_revolutionOf_self (mem_singleton _) h2 h0.le
  have hZ₀b : h '' J o ⊆ interior (S'' b) :=
    (image_mono (hc.base.circle_subset_annulus b o hob)).trans (hc.annulusImageSubset b)
  have hZ₀a : Disjoint (h '' J o) (S'' a) := by
    have hJS : J o ∩ S a = ∅ := by
      rw [hc.base.circleEq o, hc.base.solidEq a, revolutionOf_inter,
        singleton_inter_eq_empty.mpr hPo, revolutionOf_empty]
    have himg : h '' J o ∩ h '' S a = ∅ := by
      rw [← hinj.image_inter (hJN b o hob) (hSN a), hJS, image_empty]
    exact Set.disjoint_of_subset_right ((hc.innerSubset a).trans interior_subset)
      (Set.disjoint_iff_inter_eq_empty.mpr himg)
  obtain ⟨K, hK, hKsub, hKgen⟩ := exists_polygon_carrier_of_spine (hc.isPolyhedralSolidTorus b)
    (hc.isPolyhedralSolidTorus a) (hT b) (hT a) (hc.innerSubset b) (hc.innerSubset a)
    (hspine b m hmb) (hspine a m hma) hZb hZa hZ₀ne hZ₀b hZ₀a (hgen b o hob)
  obtain ⟨Eint, hE, hPmE⟩ := hunion
  have hUspine : IsSpine (h '' (S a ∪ S b)) (h '' J m) := by
    have hhalf : ∀ q ∈ D a ∪ D b, q 2 = 0 ∧ 0 < q 0 := fun q hq =>
      hq.elim (hc.base.chain.halfPlane a q) (hc.base.chain.halfPlane b q)
    have hrev := isSpine_revolutionOf_of_mem_cellInterior hE hhalf hPmE
    rw [revolutionOf_union, ← hc.base.solidEq a, ← hc.base.solidEq b, ← hc.base.circleEq m]
      at hrev
    exact isSpine_image_of_isEmbedding
      (isEmbedding_domRestrict_mono hc.isEmbedding (union_subset (hSN a) (hSN b))) hrev
  have hUtorus : IsTopologicalSolidTorus (h '' (S a ∪ S b)) := by
    obtain ⟨φ, -, -, -⟩ := hUspine
    exact ⟨φ.symm⟩
  have hSaU' : S'' a ⊆ interior (h '' (S a ∪ S b)) :=
    (hc.innerSubset a).trans (interior_mono (image_mono subset_union_left))
  have hSbU' : S'' b ⊆ interior (h '' (S a ∪ S b)) :=
    (hc.innerSubset b).trans (interior_mono (image_mono subset_union_right))
  have hSaU : S'' a ⊆ h '' (S a ∪ S b) := hSaU'.trans interior_subset
  have hSbU : S'' b ⊆ h '' (S a ∪ S b) := hSbU'.trans interior_subset
  obtain ⟨y, hy⟩ := hZne
  have hUa : ∀ x : S'' a, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSaU, continuous_inclusion hSaU⟩ : C(S'' a, h '' (S a ∪ S b))) x) := by
    intro x
    let _ : PathConnectedSpace (S'' a) :=
      pathConnectedSpace_of_isTopologicalSolidTorus (hc.isPolyhedralSolidTorus a).1
    exact DifferentialGeometry.Topology.fundamentalGroup_map_bijective_of_pathConnected _ x
      (Set.inclusion (hc.image_circle_subset a m hma) ⟨y, hy⟩)
      (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_subset_interior
        (hc.isPolyhedralSolidTorus a).1 hUtorus hSaU' hUspine (hc.image_circle_subset a m hma)
        ⟨y, hy⟩)
  have hUb : ∀ x : S'' b, Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hSbU, continuous_inclusion hSbU⟩ : C(S'' b, h '' (S a ∪ S b))) x) := by
    intro x
    let _ : PathConnectedSpace (S'' b) :=
      pathConnectedSpace_of_isTopologicalSolidTorus (hc.isPolyhedralSolidTorus b).1
    exact DifferentialGeometry.Topology.fundamentalGroup_map_bijective_of_pathConnected _ x
      (Set.inclusion (hc.image_circle_subset b m hmb) ⟨y, hy⟩)
      (fundamentalGroup_map_inclusion_bijective_of_isSpine_of_subset_interior
        (hc.isPolyhedralSolidTorus b).1 hUtorus hSbU' hUspine (hc.image_circle_subset b m hmb)
        ⟨y, hy⟩)
  rw [hc.boundaryEq a] at hGa
  rw [hc.boundaryEq b] at hGb
  rw [hc.boundaryEq a, hc.boundaryEq b]
  exact polygon_dichotomy_of_carrier (hc.isPolyhedralSolidTorus a) (hc.isPolyhedralSolidTorus b)
    hSaU hSbU hUa hUb hK (hKsub.trans inter_subset_left) (hKsub.trans inter_subset_right) hKgen
    ⟨y, hy⟩ hZa hZb (hgen b m hmb) hG hGa hGb

theorem moise314 : Moise314 := by
  intro P D Dint J A S T N h S'' T'' hc j G hG hGsub
  have hP1 : P 1 ∈ D 0 :=
    hc.base.chain.interiorSubset 0 (hc.base.chain.segmentSubset 0 (right_mem_segment ℝ _ _))
  have hP2 : P 2 ∈ D 2 :=
    hc.base.chain.interiorSubset 2 (hc.base.chain.segmentSubset 2 (left_mem_segment ℝ _ _))
  have hP2not : P 2 ∉ D 0 := fun hP => by
    have hmem : P 2 ∈ D 0 ∩ D 2 := ⟨hP, hP2⟩
    rw [hc.base.chain.apart] at hmem
    exact hmem
  have hP1not : P 1 ∉ D 2 := fun hP => by
    have hmem : P 1 ∈ D 0 ∩ D 2 := ⟨hP1, hP⟩
    rw [hc.base.chain.apart] at hmem
    exact hmem
  fin_cases j
  · obtain ⟨Eint, hE, hE0, -⟩ :=
      exists_isTopologicalCellWithInterior_union_consecutive hc.base.chain 0
    have hunion : ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
        IsTopologicalCellWithInterior 2 (D 0 ∪ D 1) Eint ∧ P 1 ∈ Eint :=
      ⟨Eint, hE, hE0 (hc.base.chain.segmentSubset 0 (right_mem_segment ℝ _ _))⟩
    rcases moise314_pair hc 0 1 1 2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hP2not hunion hG
      (hGsub.trans inter_subset_left) (hGsub.trans inter_subset_right) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro k hk
      rcases hk with rfl | rfl
      · exact h1
      · exact h2
    · right
      intro k hk
      rcases hk with rfl | rfl
      · exact h1
      · exact h2
  · obtain ⟨Eint, hE, hE1, -⟩ :=
      exists_isTopologicalCellWithInterior_union_consecutive hc.base.chain 1
    have hunion : ∃ Eint : Set (EuclideanSpace ℝ (Fin 3)),
        IsTopologicalCellWithInterior 2 (D 2 ∪ D 1) Eint ∧ P 2 ∈ Eint := by
      rw [union_comm]
      exact ⟨Eint, hE, hE1 (hc.base.chain.segmentSubset 1 (right_mem_segment ℝ _ _))⟩
    rcases moise314_pair hc 2 1 2 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hP1not hunion hG
      (hGsub.trans inter_subset_right) (hGsub.trans inter_subset_left) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro k hk
      rcases hk with rfl | rfl
      · exact h2
      · exact h1
    · right
      intro k hk
      rcases hk with rfl | rfl
      · exact h2
      · exact h1

end Assemblies

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section31CanonicalConfiguration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section30Separation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

namespace PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem moise303 : Moise303 := by
  intro M H K C Δ D₁ D₂ Ω r r₁ r₂ hM _ _ _ _ _ _ hCM hC hsep
    hr hΔC hr₁ hr₂ hmeet hDC hnear hΔ₁ hΔ₂ hΩ hΔΩ hΩM hΩHK
  let _ : LocallyPathConnectedSpace M := hM.locallyPathConnectedSpace
  obtain ⟨A₁, Δ₁, J₁, Q, O, J, S, r', ψ, hA, hAΩ, hAΔ, hr', hJ₁, hΔ₁Ω,
      hΔ₁C, hQ, hQΩ, hAQ, hΔ₁Q, hO, hCO, hJ, hψ, hfront, hsafe⟩ :=
    exists_annular_split_ball M C Δ D₁ D₂ Ω r r₁ r₂ hM hCM hC hr hΔC hr₁ hr₂
      hmeet hDC hnear hΔ₁ hΔ₂ hΩ hΔΩ hΩM
  let R := A₁ \ (r '' stdSimplexBoundary 2 ∪ J₁)
  let C' := (C \ R) ∪ Δ₁
  have hremove : C \ R = C \ O := by
    change C \ (A₁ \ (r '' stdSimplexBoundary 2 ∪ J₁)) = C \ O
    rw [← hCO]
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hC' : IsClosed (((↑) : M → E3) ⁻¹' C') := by
    change IsClosed (((↑) : M → E3) ⁻¹' ((C \ R) ∪ Δ₁))
    rw [hremove, preimage_union, preimage_sdiff]
    exact (hC.sdiff (hO.preimage continuous_subtype_val)).union
      ((show IsPLBall 2 Δ₁ from ⟨r', hr'⟩).isPolyhedron.isClosed.preimage
        continuous_subtype_val)
  have hC'M : C' ⊆ M := union_subset (sdiff_subset.trans hCM) (hΔ₁Ω.trans hΩM)
  have hout : C \ Q = C' \ Q := by
    ext y
    constructor
    · rintro ⟨hyC, hyQ⟩
      exact ⟨Or.inl ⟨hyC, fun hyR => hyQ (hAQ hyR.1)⟩, hyQ⟩
    · rintro ⟨hy | hy, hyQ⟩
      · exact ⟨hy.1, hyQ⟩
      · exact (hyQ (hΔ₁Q hy)).elim
  have hC'Ω : C' \ Ω = C \ Ω := by
    ext y
    constructor
    · rintro ⟨hy | hy, hyΩ⟩
      · exact ⟨hy.1, hyΩ⟩
      · exact (hyΩ (hΔ₁Ω hy)).elim
    · rintro ⟨hyC, hyΩ⟩
      exact ⟨Or.inl ⟨hyC, fun hyR => hyΩ (hAΩ hyR.1).2⟩, hyΩ⟩
  have hD₂ : D₂ ⊆ C' := by
    intro y hy
    refine Or.inl ⟨hDC (Or.inr hy), ?_⟩
    intro hyR
    have hyΔ : y ∈ Δ := hmeet.subset ⟨(hAΩ hyR.1).1, hy⟩
    exact hyR.2 (Or.inl (hAΔ.subset ⟨hyR.1, hyΔ⟩))
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isClosed
  have hfrontM : frontier (((↑) : M → E3) ⁻¹' Q) \ (((↑) : M → E3) ⁻¹' C') =
      ((↑) : M → E3) ⁻¹' (frontier Q \ C') := by
    rw [← hM.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val Q, preimage_sdiff]
  change frontier Q \ C' = ψ '' (J ×ˢ Ioo (0 : ℝ) 1) at hfront
  have hfrontPath : IsPathConnected (frontier Q \ C') := by
    rw [hfront]
    exact (hJ.isPathConnected_one.prod
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)).image'
      (hψ.isPiecewiseAffineOn.continuousOn.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have hpath : IsPathConnected
      (frontier (((↑) : M → E3) ⁻¹' Q) \ (((↑) : M → E3) ⁻¹' C')) := by
    rw [hfrontM]
    exact hfrontPath.preimage_coe
      (sdiff_subset.trans (hQclosed.frontier_subset.trans (hQΩ.trans hΩM)))
  have hfrontSafe : frontier (((↑) : M → E3) ⁻¹' Q) \ (((↑) : M → E3) ⁻¹' C') ⊆
      (((↑) : M → E3) ⁻¹' C)ᶜ := by
    rw [hfrontM, hfront]
    intro y hy hyC
    exact disjoint_left.mp hsafe hy hyC
  have houtM : (((↑) : M → E3) ⁻¹' C) \ (((↑) : M → E3) ⁻¹' Q) =
      (((↑) : M → E3) ⁻¹' C') \ (((↑) : M → E3) ⁻¹' Q) := by
    rw [← preimage_sdiff, ← preimage_sdiff, hout]
  have hHQ : (((↑) : M → E3) ⁻¹' H) ⊆ (((↑) : M → E3) ⁻¹' Q)ᶜ :=
    fun _ hy hyQ => disjoint_left.mp hΩHK (hQΩ hyQ) (Or.inl hy)
  have hKQ : (((↑) : M → E3) ⁻¹' K) ⊆ (((↑) : M → E3) ⁻¹' Q)ᶜ :=
    fun _ hy hyQ => disjoint_left.mp hΩHK (hQΩ hyQ) (Or.inr hy)
  have hHC' : (((↑) : M → E3) ⁻¹' H) ⊆ (((↑) : M → E3) ⁻¹' C')ᶜ := by
    intro y hy hyC'
    have hyout : y ∈ (((↑) : M → E3) ⁻¹' C') \ (((↑) : M → E3) ⁻¹' Q) :=
      ⟨hyC', hHQ hy⟩
    rw [← houtM] at hyout
    exact hsep.left_subset_compl hy hyout.1
  have hKC' : (((↑) : M → E3) ⁻¹' K) ⊆ (((↑) : M → E3) ⁻¹' C')ᶜ := by
    intro y hy hyC'
    have hyout : y ∈ (((↑) : M → E3) ⁻¹' C') \ (((↑) : M → E3) ⁻¹' Q) :=
      ⟨hyC', hKQ hy⟩
    rw [← houtM] at hyout
    exact hsep.right_subset_compl hy hyout.1
  refine ⟨C', A₁, Δ₁, J₁, r', hC', hC'M, ?_, hC'Ω, hD₂, hA, hAΩ, hAΔ,
    hr', hJ₁, hΔ₁Ω, hΔ₁C, rfl⟩
  apply separates_of_not_joinedIn hC' hHC' hKC'
  intro x hx y hy hjoined
  have hjoined' := JoinedIn.compl_of_frontier_replacement hjoined
    (hQclosed.preimage continuous_subtype_val) houtM hfrontSafe hpath (hHQ hx) (hKQ hy)
  exact hsep.not_mem_connectedComponentIn hx hy
    ((isConnected_range hjoined'.somePath.continuous).isPreconnected.subset_connectedComponentIn
      ⟨0, hjoined'.somePath.source⟩ (range_subset_iff.mpr hjoined'.somePath_mem)
      ⟨1, hjoined'.somePath.target⟩)

end PiecewiseLinear

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section30Separation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section28Annuli.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem moise286 : Moise286 := by
  classical
  intro S hS n G hn hG hGS hdisj hess x hx
  obtain ⟨J, Q, f, q, hJ, hQ, hf, hq, hinj, hfamily⟩ :=
    exists_product_coordinates_for_disjoint_essential_polygons hS G hn hG hGS hdisj hess
  have hG_eq : G = fun i => f '' (J ×ˢ {q i}) := funext hfamily
  rw [hG_eq] at hx ⊢
  obtain ⟨i, j, hij, ρ, hρ, hzero, hone⟩ :=
    exists_annulus_parametrization_of_product_circle_cut hJ hQ hf hn q hq hinj hx
  exact ⟨i, j, hij, J, ρ, hJ, hρ, hzero, hone⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section28Annuli.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellReducedTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_reduced_disk_of_finite_trace
    {Ec Eint Ebd Dc Dcint Ω J : Set E3} {P : E3} (hE : IsPseudoCell Ec Eint Ebd P)
    (hDc : IsTopologicalCellWithInterior 2 Dc Dcint) (hDcE : Dc ⊆ Eint)
    (hDcΩ : Dc ⊆ Ω) (hΩ : IsOpen Ω)
    (hcentral : ∃ D I : Set E3, IsTopologicalCellWithInterior 2 D I ∧ D ⊆ Dc ∧
      D \ I = J ∧ P ∈ I) {n : ℕ} {G : Fin n → Set E3} {Δ : Set E3}
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hΔΩ : Δ ⊆ Ω) (hrim : r '' stdSimplexBoundary 2 = J)
    (hG : ∀ i, IsPLSphere 1 (G i)) (hdisj : Pairwise fun i j => Disjoint (G i) (G j))
    (htrace : Δ ∩ Ec = ⋃ i, G i) (hGD : ∀ i, G i ⊆ Dc) (hGP : ∀ i, P ∉ G i)
    (hJfamily : ∃ i, G i = J)
    (hnoncentral : ∀ i, G i ≠ J →
      ¬ ∃ D I : Set E3, IsTopologicalCellWithInterior 2 D I ∧ D ⊆ Dc ∧
        D \ I = G i ∧ P ∈ I) :
    ∃ (Δ' : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ' ∧
      q '' stdSimplexBoundary 2 = J ∧ Δ' ⊆ Ω ∧ Δ' ∩ Ec = J := by
  classical
  induction n using Nat.strong_induction_on generalizing Δ r with
  | ind n ih =>
    have hGΔ : ∀ i, G i ⊆ Δ := by
      intro i x hx
      have hxtr : x ∈ Δ ∩ Ec := htrace.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
      exact hxtr.1
    obtain ⟨b, hb⟩ := hJfamily
    by_cases hall : ∀ i, G i = J
    · refine ⟨Δ, r, hr, hrim, hΔΩ, htrace.trans ?_⟩
      apply Subset.antisymm
      · intro x hx
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        exact hall i ▸ hxi
      · intro x hx
        exact mem_iUnion.mpr ⟨b, hb.symm ▸ hx⟩
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    obtain ⟨j, D, s, hs, hsbd, hDDc, hDE, hDΔ, hjnot⟩ :=
      hE.exists_innermost_disk_of_noncentral_trace hDc hDcE hG hdisj htrace hGD hGP
        (hnoncentral a ha)
    have hjJ : G j ≠ J := by
      intro heq
      exact hjnot (heq.symm ▸ hcentral)
    have hjb : j ≠ b := fun heq => hjJ (heq ▸ hb)
    have hJbd : Disjoint (G j) (r '' stdSimplexBoundary 2) := by
      rw [hrim, ← hb]
      exact hdisj hjb
    have hDG : ∀ i, i ≠ j → Disjoint D (G i) := by
      intro i hij
      refine disjoint_left.mpr fun x hxD hxi => ?_
      have hxj := hDΔ.subset ⟨hxD, hGΔ i hxi⟩
      exact disjoint_left.mp (hdisj hij) hxi hxj
    have hDJ : Disjoint D J := hb ▸ hDG b hjb.symm
    obtain ⟨R, Q, t, hR, ht, hcover, hRQ, htbd, hbdR⟩ :=
      hr.exists_disk_complement_of_circle (hG j) (hGΔ j) hJbd
    have hRΔ : R ⊆ Δ := subset_union_left.trans hcover.subset
    have hRD : R ∩ D = G j := by
      apply Subset.antisymm
      · exact fun x hx => hDΔ.subset ⟨hx.2, hRΔ hx.1⟩
      · intro x hx
        exact ⟨(hRQ.symm.subset hx).1, (hDΔ.symm.subset hx).1⟩
    obtain ⟨F, hF, hFid⟩ :=
      exists_isPLHomeomorphOn_replace_ball hR ht hs htbd hsbd hRQ hRD
    rw [hcover] at hF
    let Γ := R ∪ D
    have hp : IsPLHomeomorphOn (F ∘ r) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ := hr.trans hF
    have hpbd : (F ∘ r) '' stdSimplexBoundary 2 = J := by
      rw [image_comp, (hFid.mono hbdR).image_eq, image_id, hrim]
    have hDΓ : D ⊆ (F ∘ r) '' openSimplex (stdVertices 1) := by
      rw [hp.image_openSimplex_stdVertices, hpbd]
      exact subset_inter (t := Jᶜ) subset_union_right (disjoint_left.mp hDJ)
    let T := ⋃ i : {i : Fin n | i ≠ j}, G i.1
    have hT : IsClosed T := isClosed_iUnion_of_finite fun i => (hG i.1).isPolyhedron.isClosed
    have hDT : Disjoint D T := by
      refine disjoint_left.mpr ?_
      rintro x hxD hxT
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxT
      exact disjoint_left.mp (hDG i.1 i.property) hxD hxi
    have hΓE : Γ ∩ Ec ⊆ D ∪ T := by
      rintro x ⟨hxΓ, hxE⟩
      rcases hxΓ with hxR | hxD
      · have hxtr : x ∈ ⋃ i, G i := htrace ▸ (show x ∈ Δ ∩ Ec from ⟨hRΔ hxR, hxE⟩)
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxtr
        by_cases hij : i = j
        · exact Or.inl ((hDΔ.symm.subset (hij ▸ hxi)).1)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩)
      · exact Or.inl hxD
    have hΓΩ : Γ ⊆ Ω := union_subset (hRΔ.trans hΔΩ) (hDDc.trans hDcΩ)
    obtain ⟨Γ', q, hq, hqbd, hΓ'Ω, hΓ'trace⟩ :=
      hE.exists_disk_push_of_coincident_patch hp ⟨s, hs⟩ hDΓ hDE hT hDT hΓE hΩ hΓΩ
    have hside : ∀ i, i ≠ j → G i ⊆ R ∨ Disjoint (G i) R := by
      intro i hij
      have hc : G i ⊆ R ∪ Q := (hGΔ i).trans hcover.symm.subset
      have hd : G i ∩ (R ∩ Q) = ∅ := by
        rw [hRQ]
        exact (hdisj hij).inter_eq
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hG i).isConnected.isPreconnected
          R Q hR.isClosed (show IsPLBall 2 Q from ⟨t, ht⟩).isPolyhedron.isClosed hc hd with
        hsub | hsub
      · exact Or.inl hsub
      · refine Or.inr (disjoint_left.mpr fun x hxi hxR => ?_)
        exact disjoint_left.mp (hdisj hij) hxi (hRQ.subset ⟨hxR, hsub hxi⟩)
    let S := {i : Fin n | i ≠ j ∧ G i ⊆ R}
    have hΓ'S : Γ' ∩ Ec = ⋃ i : S, G i.1 := by
      rw [hΓ'trace]
      ext x
      constructor
      · rintro ⟨⟨hxΓ, hxD⟩, hxE⟩
        have hxR : x ∈ R := hxΓ.resolve_right hxD
        have hxtr : x ∈ ⋃ i, G i := htrace ▸ (show x ∈ Δ ∩ Ec from ⟨hRΔ hxR, hxE⟩)
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxtr
        have hij : i ≠ j := fun heq => hxD ((hDΔ.symm.subset (heq ▸ hxi)).1)
        rcases hside i hij with hsub | hd
        · exact mem_iUnion.mpr ⟨⟨i, hij, hsub⟩, hxi⟩
        · exact (disjoint_left.mp hd hxi hxR).elim
      · intro hx
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        have hxEc : x ∈ Ec := by
          have hxtr : x ∈ Δ ∩ Ec := htrace.symm ▸ mem_iUnion.mpr ⟨i.1, hxi⟩
          exact hxtr.2
        exact ⟨⟨Or.inl (i.property.2 hxi),
          fun hxD => disjoint_left.mp (hDG i.1 i.property.1) hxD hxi⟩, hxEc⟩
    let m := Fintype.card S
    let e : Fin m ≃ S := (Fintype.equivFin S).symm
    have hmn : m < n := by
      have h := Fintype.card_lt_of_injective_of_notMem (fun i : S => i.1)
        Subtype.val_injective (b := j) (by rintro ⟨i, hi⟩; exact i.property.1 hi)
      simpa only [Fintype.card_fin] using h
    let H : Fin m → Set E3 := fun i => G (e i).1
    have hHtrace : Γ' ∩ Ec = ⋃ i, H i := by
      rw [hΓ'S]
      exact (e.surjective.iUnion_comp fun i : S => G i.1).symm
    have hHfamily : ∃ i, H i = J := by
      have hbR : G b ⊆ R := hb.symm ▸ (hrim ▸ hbdR)
      let b' : S := ⟨b, hjb.symm, hbR⟩
      refine ⟨e.symm b', ?_⟩
      simpa only [H, Equiv.apply_symm_apply] using hb
    exact ih m hmn hq hΓ'Ω (hqbd.trans hpbd) (fun i => hG (e i).1)
      (fun i k hik => hdisj fun heq => hik (e.injective (Subtype.ext heq))) hHtrace
      (fun i => hGD (e i).1) (fun i => hGP (e i).1) hHfamily
      (fun i hi => hnoncentral (e i).1 hi)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellReducedTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralSphereDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_central_sphere_disk
    {Ec Eint Ebd Bl Dc Dcint : Set E3} {P : E3} (hE : IsPseudoCell Ec Eint Ebd P)
    (hBl : IsPLBall 3 Bl) (hP : P ∈ interior Bl)
    (hDc : IsTopologicalCellWithInterior 2 Dc Dcint) (hDcE : Dc ⊆ Eint)
    (hBE : Bl ∩ Ec ⊆ Dc) {n : ℕ} {G : Fin n → Set E3}
    (hG : ∀ i, IsPLSphere 1 (G i)) (hdisj : Pairwise fun i j => Disjoint (G i) (G j))
    (htrace : frontier Bl ∩ Ec = ⋃ i, G i) :
    ∃ (i₀ : Fin n) (Δ : Set E3) (r : (Fin 3 → ℝ) → E3) (DJ DJint : Set E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ frontier Bl ∧
      r '' stdSimplexBoundary 2 = G i₀ ∧ IsTopologicalCellWithInterior 2 DJ DJint ∧
      DJ ⊆ Dc ∧ DJ \ DJint = G i₀ ∧ P ∈ DJint ∧
      (∀ i, G i ⊆ Δ ∨ Disjoint (G i) Δ) ∧
      (∀ i, i ≠ i₀ → G i ⊆ Δ →
        ¬ ∃ D I : Set E3, IsTopologicalCellWithInterior 2 D I ∧ D ⊆ Dc ∧
          D \ I = G i ∧ P ∈ I) ∧
      Δ ∩ Ec = ⋃ i : {i : Fin n | G i ⊆ Δ}, G i.1 := by
  classical
  let C : Set (Fin n) := {i | ∃ D I : Set E3,
    IsTopologicalCellWithInterior 2 D I ∧ D ⊆ Dc ∧ D \ I = G i ∧ P ∈ I}
  have hGsub : ∀ i, G i ⊆ frontier Bl ∩ Ec := by
    intro i x hx
    rw [htrace]
    exact mem_iUnion.mpr ⟨i, hx⟩
  have hGS : ∀ i, G i ⊆ frontier Bl := fun i => (hGsub i).trans inter_subset_left
  have : Nonempty C := by
    obtain ⟨i, D, I, hD, hDDc, hrim, hPI⟩ :=
      hE.exists_central_disk_of_finite_trace hBl hP hDc hDcE hBE hG hdisj htrace
    exact ⟨⟨i, D, I, hD, hDDc, hrim, hPI⟩⟩
  have hS := hBl.isPLSphere_frontier
  obtain ⟨j, Δ, r, hr, hΔ, hrim, hclean⟩ := hS.exists_innermost_disk
    (J := fun i : C => G i.1) (fun i => hG i.1) (fun i => hGS i.1)
    (fun i j hij => hdisj fun heq => hij (Subtype.ext heq))
  obtain ⟨DJ, DJint, hDJ, hDJDc, hDJrim, hPDJ⟩ := j.property
  have hbound : G j.1 ⊆ Δ := by
    rw [← hrim, ← hr.image_eq]
    exact image_mono fun x hx => hx.1
  have hside : ∀ i, G i ⊆ Δ ∨ Disjoint (G i) Δ := by
    intro i
    by_cases hij : i = j.1
    · exact Or.inl (hij.symm ▸ hbound)
    have hmeet : Δ ∩ closure (frontier Bl \ Δ) = G j.1 := by
      rw [hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hr hΔ, hrim]
    have hcover : G i ⊆ Δ ∪ closure (frontier Bl \ Δ) := fun y hy => by
      by_cases hyΔ : y ∈ Δ
      · exact Or.inl hyΔ
      · exact Or.inr (subset_closure ⟨hGS i hy, hyΔ⟩)
    have hd : G i ∩ (Δ ∩ closure (frontier Bl \ Δ)) = ∅ := by
      rw [hmeet]
      exact (hdisj hij).inter_eq
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hG i).isConnected.isPreconnected
        Δ (closure (frontier Bl \ Δ)) (show IsPLBall 2 Δ from ⟨r, hr⟩).isPolyhedron.isClosed
        isClosed_closure hcover hd with h | h
    · exact Or.inl h
    · refine Or.inr (Set.disjoint_left.mpr fun y hyG hyΔ => ?_)
      have hy : y ∈ Δ ∩ closure (frontier Bl \ Δ) := ⟨hyΔ, h hyG⟩
      rw [hmeet] at hy
      exact Set.disjoint_left.mp (hdisj hij) hyG hy
  refine ⟨j.1, Δ, r, DJ, DJint, hr, hΔ, hrim, hDJ, hDJDc, hDJrim, hPDJ, hside, ?_, ?_⟩
  · intro i hij hiΔ hiC
    have hne : (⟨i, hiC⟩ : C) ≠ j := fun heq => hij (congrArg Subtype.val heq)
    obtain ⟨x, hx⟩ := (hG i).nonempty
    exact Set.disjoint_left.mp (hclean ⟨i, hiC⟩ hne) (hiΔ hx) hx
  · ext x
    constructor
    · rintro ⟨hxΔ, hxE⟩
      have hxtr : x ∈ ⋃ i, G i := htrace ▸ (show x ∈ frontier Bl ∩ Ec from ⟨hΔ hxΔ, hxE⟩)
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxtr
      rcases hside i with hsub | hd
      · exact mem_iUnion.mpr ⟨⟨i, hsub⟩, hxi⟩
      · exact (Set.disjoint_left.mp hd hxi hxΔ).elim
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact ⟨i.property hxi, (hGsub i.1 hxi).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralSphereDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ReducedDiskPseudoCell.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_reducedDisk_of_crossesPseudoCell {Ec Eint Ebd Bl Dc Dcint Ω : Set E3} {P : E3}
    (hE : IsPseudoCell Ec Eint Ebd P) (hBl : IsPLBall 3 Bl) (hP : P ∈ interior Bl)
    (hDc : IsTopologicalCellWithInterior 2 Dc Dcint) (hDcE : Dc ⊆ Eint) (hPDc : P ∈ Dcint)
    (hBE : Bl ∩ Ec ⊆ Dc) (hgp : CrossesPseudoCell (frontier Bl) Ec Eint P) (hΩ : IsOpen Ω)
    (hBlΩ : Bl ⊆ Ω) (hDcΩ : Dc ⊆ Ω) :
    ∃ (Δ Δbd : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δbd = r '' stdSimplexBoundary 2 ∧
      Δ ⊆ Ω ∧ Δbd = Δ ∩ Ec ∧
      ∃ DJ DJint : Set E3, IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Ec ∧
        DJ \ DJint = Δbd ∧ P ∈ DJint := by
  classical
  have hPE : P ∈ Eint := by
    obtain ⟨φ, hφ⟩ := hDc
    rw [hφ] at hPDc
    obtain ⟨x, -, hxP⟩ := hPDc
    exact hxP ▸ hDcE x.property
  have hE' : IsPseudoCell Ec Eint Ebd P := { hE with centerMem := hPE }
  have hEint : Eint ⊆ Ec := by
    rw [hE.carrierEq]
    exact subset_union_left
  obtain ⟨n, G, hG, hdisj, htrace, hregular, -⟩ := hgp
  have hGD : ∀ i, G i ⊆ Dc := by
    intro i x hx
    have hxtrace : x ∈ frontier Bl ∩ Ec := htrace.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact hBE ⟨hBl.isPolyhedron.isClosed.frontier_subset hxtrace.1, hxtrace.2⟩
  have hGP : ∀ i, P ∉ G i := by
    intro i hPi
    exact (hregular (mem_iUnion.mpr ⟨i, hPi⟩)).2 rfl
  obtain ⟨i₀, Δ, r, DJ, DJint, hr, hΔBl, hrim, hDJ, hDJDc, hDJrim, hPDJ, -, hnoncentral,
      hΔtrace⟩ := hE'.exists_central_sphere_disk hBl hP hDc hDcE hBE hG hdisj htrace
  let S := {i : Fin n | G i ⊆ Δ}
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let H : Fin m → Set E3 := fun i => G (e i).1
  have hHtrace : Δ ∩ Ec = ⋃ i, H i := by
    rw [hΔtrace]
    exact (e.surjective.iUnion_comp fun i : S => G i.1).symm
  have hJΔ : G i₀ ⊆ Δ := by
    rw [← hrim, ← hr.image_eq]
    exact image_mono fun x hx => hx.1
  have hHfamily : ∃ i, H i = G i₀ := by
    refine ⟨e.symm ⟨i₀, hJΔ⟩, ?_⟩
    simp only [H, Equiv.apply_symm_apply]
  have hΔΩ : Δ ⊆ Ω :=
    hΔBl.trans (hBl.isPolyhedron.isClosed.frontier_subset.trans hBlΩ)
  obtain ⟨Δ', q, hq, hqbd, hΔ'Ω, hΔ'E⟩ :=
    hE'.exists_reduced_disk_of_finite_trace hDc hDcE hDcΩ hΩ
      ⟨DJ, DJint, hDJ, hDJDc, hDJrim, hPDJ⟩ hr hΔΩ hrim
      (fun i => hG (e i).1)
      (fun i j hij => hdisj fun heq => hij (e.injective (Subtype.ext heq))) hHtrace
      (fun i => hGD (e i).1) (fun i => hGP (e i).1) hHfamily
      (fun i hi => hnoncentral (e i).1 (fun heq => hi (congrArg G heq)) (e i).property)
  exact ⟨Δ', G i₀, q, hq, hqbd.symm, hΔ'Ω, hΔ'E.symm, DJ, DJint, hDJ,
    hDJDc.trans (hDcE.trans hEint), hDJrim, hPDJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ReducedDiskPseudoCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellTransverseBall.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_small_transverse_ball
    {Ec Eint Ebd : Set E3} {P : E3}
    (hE : IsPseudoCell Ec Eint Ebd P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bl : Set E3, IsPLBall 3 Bl ∧ Bl ⊆ Metric.ball P δ ∧
      P ∈ interior Bl ∧ CrossesPseudoCell (frontier Bl) Ec Eint P := by
  classical
  have hbdc : IsClosed Ebd := by
    obtain ⟨φ⟩ := hE.isSphere
    exact (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  have hPbd : P ∉ Ebd := Set.disjoint_left.mp hE.disjointRim hE.centerMem
  let V := Metric.ball P δ \ Ebd
  have hV : IsOpen V := Metric.isOpen_ball.sdiff hbdc
  have hPV : P ∈ V := ⟨Metric.mem_ball_self hδ, hPbd⟩
  obtain ⟨T, hT, hTcard, -, hTV, hTP⟩ :=
    exists_openSimplex_nhds 3 finrank_euclideanSpace_fin P (hV.mem_nhds hPV)
  let B₀ := convexHull ℝ (T : Set E3)
  have hB₀ : IsPLBall 3 B₀ := isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hPB₀ : P ∈ interior B₀ := mem_interior_iff_mem_nhds.mpr hTP
  have hB₀c := hB₀.isPolyhedron.isCompact
  have hFrc : IsCompact (frontier B₀) :=
    hB₀c.of_isClosed_subset isClosed_frontier hB₀c.isClosed.frontier_subset
  let U := V \ {P}
  have hU : IsOpen U := hV.sdiff isClosed_singleton
  have hFrU : frontier B₀ ⊆ U := fun x hx =>
    ⟨hTV (hB₀c.isClosed.frontier_subset hx), fun hxP =>
      hx.2 ((mem_singleton_iff.mp hxP).symm ▸ hPB₀)⟩
  obtain ⟨ε, hε, hεU⟩ := hFrc.exists_cthickening_subset_open hU hFrU
  let Q := Ec ∩ Metric.cthickening ε (frontier B₀)
  have hQ : IsCompact Q := hFrc.cthickening.inter_left hE.isClosed
  have hQE : Q ⊆ Eint \ {P} := by
    rintro x ⟨hxE, hxε⟩
    have hxU := hεU hxε
    refine ⟨?_, hxU.2⟩
    rw [hE.carrierEq] at hxE
    exact hxE.resolve_right hxU.1.2
  obtain ⟨L, hLfin, hL, hLagree⟩ :=
    exists_isCombinatorialManifoldWithBoundary_two_eventually_mem_iff
      ({()} : Finset Unit) (M := fun _ => Eint) (P := fun _ => P) (Cc := fun _ => Q)
      (fun _ _ => hE.isOpenCell) (fun _ _ => hE.regular)
      (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ _ => hQ) (fun _ _ => hQE)
  have : Finite L.faces := hLfin.to_subtype
  obtain ⟨K, hKfin, hKspace⟩ := hB₀.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifold 2 K :=
    IsPLSphere.isCombinatorialManifold (n := 1) (hKspace.symm ▸ hB₀.isPLSphere_frontier)
  obtain ⟨f, -, hf, hfε, hfix, -, -, -, hcross⟩ :=
    exists_small_homeomorph_generalPosition K L hK.isCombinatorialManifoldWithBoundary hL
      finrank_euclideanSpace_fin hU (hKspace.symm ▸ hFrU) hε
  have hfB := hf.restrict hB₀.isPolyhedron (subset_univ _)
  have hBl : IsPLBall 3 (f '' B₀) := hB₀.of_isPLHomeomorphOn hfB
  have hfr : f '' frontier B₀ = frontier (f '' B₀) :=
    hfB.image_frontier rfl hB₀c.isClosed hBl.isPolyhedron.isClosed
  have hBlV : f '' B₀ ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyU : y ∈ U
    · by_contra hfy
      have hfyU : f y ∉ U := fun h => hfy h.1
      have hff : f (f y) = f y := hfix hfyU
      have hyy : f y = y := hf.bijOn.injOn (mem_univ _) (mem_univ _) hff
      exact hfyU (hyy.symm ▸ hyU)
    · rw [show f y = y from hfix hyU]
      exact hTV hy
  have hPBl : P ∈ interior (f '' B₀) := by
    rw [← hfB.image_interior rfl]
    exact ⟨P, hPB₀, hfix fun h => h.2 (mem_singleton P)⟩
  have htrace : frontier (f '' B₀) ∩ Ec ⊆ Eint \ {P} := by
    rintro x ⟨hxF, hxE⟩
    have hxV := hBlV (hBl.isPolyhedron.isClosed.frontier_subset hxF)
    refine ⟨?_, fun hxP => hxF.2 ((mem_singleton_iff.mp hxP).symm ▸ hPBl)⟩
    rw [hE.carrierEq] at hxE
    exact hxE.resolve_right hxV.2
  have hcrossI : ∀ x ∈ Eint ∩ frontier (f '' B₀),
      HasPLCrossingAt Eint (frontier (f '' B₀)) x := by
    rintro x ⟨hxI, hxF⟩
    have hxE : x ∈ Ec := hE.carrierEq.symm ▸ Or.inl hxI
    rw [← hfr] at hxF
    obtain ⟨y, hyF, rfl⟩ := hxF
    have hxQ : f y ∈ Q :=
      ⟨hxE, Metric.mem_cthickening_of_dist_le (f y) y ε _ hyF (hfε y).le⟩
    have hagree := hLagree () (by simp) (f y) hxQ
    have hxL : f y ∈ L.space := hagree.self_of_nhds.mpr hxI
    have hyK : y ∈ K.space := hKspace.symm ▸ hyF
    refine ((hcross (f y) ⟨⟨y, hyK, rfl⟩, hxL⟩).congr ?_ hagree).symm
    exact Filter.Eventually.of_forall fun z => by rw [hKspace, hfr]
  have hTeq : Eint ∩ frontier (f '' B₀) = Ec ∩ frontier (f '' B₀) := by
    ext x
    exact ⟨fun h => ⟨hE.carrierEq.symm ▸ Or.inl h.1, h.2⟩,
      fun h => ⟨(htrace ⟨h.2, h.1⟩).1, h.2⟩⟩
  have hTpoly : IsPolyhedron (Eint ∩ frontier (f '' B₀)) := by
    have hTc : IsCompact (Eint ∩ frontier (f '' B₀)) := by
      rw [hTeq]
      exact hBl.isPLSphere_frontier.isPolyhedron.isCompact.inter_left hE.isClosed
    apply IsLocallyPolyhedral.isPolyhedron_of_isCompact _ hTc
    have heq : Eint ∩ frontier (f '' B₀) =
        (Eint \ {P}) ∩ frontier (f '' B₀) := by
      ext x
      exact ⟨fun h => ⟨htrace ⟨h.2, hE.carrierEq.symm ▸ Or.inl h.1⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [heq]
    exact hE.regular.inter hBl.isPLSphere_frontier.isPolyhedron.isLocallyPolyhedral
  obtain ⟨ι, hιfin, G, hG, hGdisj, hGeq⟩ :=
    exists_iUnion_isPLSphere_one_of_forall_lineChart hTpoly hcrossI fun x hx =>
      (hcrossI x hx).exists_lineChart hx.1 (by
        obtain ⟨ψ⟩ := hE.isOpenCell
        exact ⟨univ, isOpen_univ, mem_univ _, Metric.ball 0 1, Metric.isOpen_ball,
          ⟨(Homeomorph.setCongr (univ_inter Eint)).trans ψ⟩⟩)
        hBl.isPolyhedron.isClosed
        (hBl.closure_interior.symm ▸ hBl.isPolyhedron.isClosed.frontier_subset hx.2)
  let : Finite ι := hιfin
  let : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hGun : (⋃ i, G (e i)) = ⋃ j, G j := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
  have hGtrace : frontier (f '' B₀) ∩ Ec = ⋃ i, G (e i) := by
    rw [hGun, ← hGeq, hTeq, inter_comm]
  refine ⟨f '' B₀, hBl, fun x hx => (hBlV hx).1, hPBl, Fintype.card ι,
    fun i => G (e i), fun i => hG (e i), fun i j hij => hGdisj (e.injective.ne hij),
    hGtrace, hGtrace ▸ htrace, ?_⟩
  intro x hx
  refine (hcrossI x ⟨(htrace hx).1, hx.1⟩).symm.congr
    (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
  filter_upwards [hbdc.isOpen_compl.mem_nhds (Set.disjoint_left.mp hE.disjointRim
    (htrace hx).1)] with y hy
  rw [hE.carrierEq]
  exact ⟨Or.inl, fun h => h.resolve_right hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellTransverseBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellNeighborhoodDisk.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_neighborhood_subdisk {Ec Eint Ebd : Set E3} {P : E3}
    (hE : IsPseudoCell Ec Eint Ebd P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Dc Dcint : Set E3, IsTopologicalCellWithInterior 2 Dc Dcint ∧ Dc ⊆ Eint ∧
      Dc ⊆ ball P δ ∧ P ∈ Dcint ∧ ∃ ε > 0, ball P ε ∩ Ec ⊆ Dc := by
  obtain ⟨ψ⟩ := hE.isOpenCell
  let e : E2 ≃ₜ Eint := Homeomorph.unitBall.trans ψ.symm
  let c : E2 := e.symm ⟨P, hE.centerMem⟩
  have hec : (e c : E3) = P := congrArg Subtype.val (e.apply_symm_apply _)
  have hopen : IsOpen ((fun x : E2 => (e x : E3)) ⁻¹' ball P δ) :=
    isOpen_ball.preimage (continuous_subtype_val.comp e.continuous)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hopen c (by
    change (e c : E3) ∈ ball P δ
    rw [hec]
    exact mem_ball_self hδ)
  let a : E2 ≃ₜ E2 :=
    (Homeomorph.smulOfNeZero (r / 2) (by positivity)).trans (Homeomorph.addRight c)
  let g : E2 ≃ₜ Eint := a.trans e
  let F : E2 → E3 := fun x => g x
  have hF : Continuous F := continuous_subtype_val.comp g.continuous
  have hFi : Function.Injective F := fun x y hxy => g.injective (Subtype.ext hxy)
  have hFzero : F 0 = P := by
    change (e ((r / 2) • (0 : E2) + c) : E3) = P
    simpa only [smul_zero, zero_add] using hec
  have hunit : IsTopologicalCellWithInterior 2 (closedBall (0 : E2) 1) (ball 0 1) := by
    refine ⟨Homeomorph.refl _, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩,
        ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.mp hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact mem_ball_zero_iff.mpr hq
  have hcell := hunit.image_of_injOn hF.continuousOn hFi.injOn
  have hPD : P ∈ F '' ball (0 : E2) 1 :=
    ⟨0, mem_ball_self one_pos, hFzero⟩
  have hDE : F '' closedBall (0 : E2) 1 ⊆ Eint := by
    rintro _ ⟨x, -, rfl⟩
    exact (g x).2
  have hDδ : F '' closedBall (0 : E2) 1 ⊆ ball P δ := by
    rintro _ ⟨x, hx, rfl⟩
    apply hrs
    change dist ((r / 2) • x + c) c < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hx' := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hrel : IsOpen ((Subtype.val : Eint → E3) ⁻¹' (F '' ball (0 : E2) 1)) := by
    have heq : (Subtype.val : Eint → E3) ⁻¹' (F '' ball (0 : E2) 1) =
        g '' ball (0 : E2) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [heq]
    exact g.isOpenMap _ isOpen_ball
  obtain ⟨V, hV, hVI⟩ := isOpen_induced_iff.mp hrel
  have hPV : P ∈ V := by
    have hp : (⟨P, hE.centerMem⟩ : Eint) ∈
        (Subtype.val : Eint → E3) ⁻¹' (F '' ball (0 : E2) 1) := hPD
    rwa [← hVI] at hp
  have hbd : IsClosed Ebd := by
    obtain ⟨b⟩ := hE.isSphere
    exact (isCompact_iff_compactSpace.mpr b.symm.compactSpace).isClosed
  have hPbd : P ∉ Ebd := fun hp => disjoint_left.mp hE.disjointRim hE.centerMem hp
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp (hV.inter hbd.isOpen_compl) P ⟨hPV, hPbd⟩
  refine ⟨F '' closedBall (0 : E2) 1, F '' ball (0 : E2) 1,
    hcell, hDE, hDδ, hPD, ε, hε, ?_⟩
  rintro x ⟨hxε, hxEc⟩
  have hxV := hεV hxε
  have hxE : x ∈ Eint := by
    rw [hE.carrierEq] at hxEc
    exact hxEc.resolve_right hxV.2
  have hxI : (⟨x, hxE⟩ : Eint) ∈ (Subtype.val : Eint → E3) ⁻¹' V := hxV.1
  rw [hVI] at hxI
  exact image_mono ball_subset_closedBall hxI

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellNeighborhoodDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionBallPseudoCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_generalPosition_ball_pseudoCell {Ec Eint Ebd : Set E3} {P : E3}
    (hE : IsPseudoCell Ec Eint Ebd P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bl Dc Dcint : Set E3, IsPLBall 3 Bl ∧ Bl ⊆ Metric.ball P δ ∧ P ∈ interior Bl ∧
      IsTopologicalCellWithInterior 2 Dc Dcint ∧ Dc ⊆ Eint ∧ Dc ⊆ Metric.ball P δ ∧
      P ∈ Dcint ∧ Bl ∩ Ec ⊆ Dc ∧ CrossesPseudoCell (frontier Bl) Ec Eint P := by
  obtain ⟨Dc, Dcint, hDc, hDcE, hDcδ, hPDc, ε, hε, hεD⟩ :=
    hE.exists_neighborhood_subdisk hδ
  obtain ⟨Bl, hBl, hBlδ, hPBl, hcross⟩ :=
    hE.exists_small_transverse_ball (lt_min hδ hε)
  refine ⟨Bl, Dc, Dcint, hBl,
    hBlδ.trans (Metric.ball_subset_ball (min_le_left δ ε)), hPBl,
    hDc, hDcE, hDcδ, hPDc, ?_, hcross⟩
  exact (inter_subset_inter_left Ec
    (hBlδ.trans (Metric.ball_subset_ball (min_le_right δ ε)))).trans hεD

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionBallPseudoCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/InitialSurfaceSeparates.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem Separates.image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {C H K : Set X} (hs : Separates C H K) :
    Separates (e '' C) (e '' H) (e '' K) := by
  obtain ⟨U, V, hU, hV, hdis, hcov, hHU, hKV⟩ := hs
  refine ⟨e '' U, e '' V, e.isOpenMap U hU, e.isOpenMap V hV,
    (disjoint_image_iff e.injective).mpr hdis, ?_, image_mono hHU, image_mono hKV⟩
  rw [← image_union, hcov, e.image_compl]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem separates_image_interior_of_isEmbedding {N M M' Y : Set E} {f : E → E}
    (hf : IsEmbedding (N.domRestrict f)) (hMN : M ⊆ N) (hM : IsCompact M) (hM' : f '' M = M')
    (hYN : Y ⊆ N) {a b : E} (ha : a ∈ N) (hb : b ∈ N)
    (hsep : Separates (((↑) : interior M → E) ⁻¹' Y) (((↑) : interior M → E) ⁻¹' {a})
      (((↑) : interior M → E) ⁻¹' {b})) :
    Separates (((↑) : interior M' → E) ⁻¹' (f '' Y)) (((↑) : interior M' → E) ⁻¹' {f a})
      (((↑) : interior M' → E) ⁻¹' {f b}) := by
  have hcont : ContinuousOn f N := continuousOn_iff_continuous_domRestrict.mpr hf.continuous
  have hinj : InjOn f N := by
    intro x hx y hy hxy
    have hxy' : N.domRestrict f ⟨x, hx⟩ = N.domRestrict f ⟨y, hy⟩ := hxy
    exact congrArg Subtype.val (hf.injective hxy')
  have hsub : interior M ⊆ N := interior_subset.trans hMN
  have hIeq : interior M' = f '' interior M := by
    rw [← hM']
    exact interior_image_eq_image_interior_of_isCompact hM (hcont.mono hMN) (hinj.mono hMN)
  have hg : IsEmbedding (fun x : interior M => f x) := hf.comp (IsEmbedding.inclusion hsub)
  have hrange : range (fun x : interior M => f x) = interior M' := by
    rw [hIeq, image_eq_range]
  let e : interior M ≃ₜ interior M' := hg.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have he : ∀ x, (e x : E) = f x := by
    intro x
    change ((hg.toHomeomorph x : range fun x : interior M => f x) : E) = f x
    exact hg.toHomeomorph_apply_coe x
  have hpre : ∀ Z ⊆ N, e '' (((↑) : interior M → E) ⁻¹' Z) =
      ((↑) : interior M' → E) ⁻¹' (f '' Z) := by
    intro Z hZN
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (he x).symm⟩
    · rintro ⟨w, hw, hwy⟩
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hfx : f (e.symm y : E) = f w := by rw [hwy, ← he, e.apply_symm_apply]
      have hxw : (e.symm y : E) = w := hinj (hsub (e.symm y).2) (hZN hw) hfx
      change ((e.symm y : interior M) : E) ∈ Z
      rw [hxw]
      exact hw
  have hsep' := hsep.image_homeomorph e
  rw [hpre Y hYN, hpre {a} (singleton_subset_iff.mpr ha), hpre {b} (singleton_subset_iff.mpr hb),
    image_singleton, image_singleton] at hsep'
  exact hsep'

end Transport

section Closedness

theorem isClosed_preimage_val_of_forall_mem_closure {X : Type*} [TopologicalSpace X]
    {I Z : Set X} (hZ : ∀ z ∈ I, z ∈ closure Z → z ∈ Z) :
    IsClosed (((↑) : I → X) ⁻¹' Z) :=
  isClosed_preimage_val.mpr fun z hz => hZ z hz.1 (closure_mono inter_subset_right hz.2)

theorem mem_of_mem_closure_of_inter_subset_isClosed {X : Type*} [TopologicalSpace X]
    {Z Y V : Set X} {z : X} (hV : IsOpen V) (hzV : z ∈ V) (hY : IsClosed Y) (hYZ : Y ⊆ Z)
    (hZV : Z ∩ V ⊆ Y) (hz : z ∈ closure Z) : z ∈ Z :=
  hYZ (closure_minimal (s := V ∩ Z) (fun _ hx => hZV ⟨hx.2, hx.1⟩) hY
    (hV.inter_closure ⟨hzV, hz⟩))

end Closedness

section Leaves

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

open Classical in
theorem separates_initialSurface (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id))
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3)) :
    IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' initialSurface S'' T'' P') ∧
    Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' initialSurface S'' T'' P')
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v}) := by
  have hinner : ∀ i, S'' i ⊆ interior (φ '' S i) := fun i => by
    simpa using (htw.config i).innerSubset 0
  have hcompact : ∀ i, IsCompact (S'' i) := fun i => by
    have hi : IsCombinatorialSolidTorus (S'' i) := by
      simpa using (htw.config i).isPolyhedralSolidTorus 0
    let ψ := Classical.choice hi.1
    have _ : CompactSpace (S'' i) := ψ.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hbd : ∀ i, T'' i = frontier (S'' i) := fun i => by
    simpa using (htw.config i).boundaryEq 0
  have hann : ∀ i, φ '' A i ⊆ interior (S'' i) := fun i => by
    simpa using (htw.config i).annulusImageSubset 0
  have hSφ : ∀ i, S'' i ⊆ φ '' S i := fun i => (hinner i).trans interior_subset
  have hTS : ∀ i, T'' i ⊆ S'' i := fun i => by
    rw [hbd i]
    exact (hcompact i).isClosed.frontier_subset
  have hTc : ∀ i, IsClosed (T'' i) := fun i => by
    rw [hbd i]
    exact isClosed_frontier
  have hTφ : ∀ i, T'' i ⊆ φ '' S i := fun i => (hTS i).trans (hSφ i)
  have hfinite : ∀ z ∈ interior (h '' C u ∪ h '' C v), z ≠ P' →
      ∃ V : Set E3, IsOpen V ∧ z ∈ V ∧ {i | (φ '' S i ∩ V).Nonempty}.Finite := by
    intro z hz hzP
    obtain ⟨U, hU, hfin⟩ := htw.locallyFinite z hz hzP
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
      hfin.subset fun i ⟨x, hx⟩ => ⟨x, hx.1, interior_subset hx.2⟩⟩
  set X := initialSurface S'' T'' P' with hX
  set Ns : Set E3 := (⋃ i, S'' i) ∪ {P'}
  have hXmem : ∀ x, x ∈ X ↔ ((∃ i, x ∈ T'' (2 * i)) ∨
      ((∃ i, x ∈ T'' (2 * i + 1)) ∧ ∀ i, x ∉ interior (S'' (2 * i)))) ∨ x = P' := by
    intro x
    simp only [hX, initialSurface, mem_union, mem_sdiff, mem_iUnion, mem_singleton_iff, not_exists]
  have hPX : P' ∈ X := (hXmem P').mpr (Or.inr rfl)
  have hXNs : X ⊆ Ns := by
    intro x hx
    rcases (hXmem x).mp hx with (⟨i, hx⟩ | ⟨⟨i, hx⟩, -⟩) | hx
    · exact Or.inl (mem_iUnion.mpr ⟨2 * i, hTS _ hx⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨2 * i + 1, hTS _ hx⟩)
    · exact Or.inr hx
  have hXc : IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' X) := by
    refine isClosed_preimage_val_of_forall_mem_closure fun z hz hzc => ?_
    by_cases hzP : z = P'
    · rw [hzP]
      exact hPX
    obtain ⟨V, hV, hzV, hfin⟩ := hfinite z hz hzP
    set F := {i | (φ '' S i ∩ V).Nonempty}
    have hF2 : ((fun i : ℤ => 2 * i) ⁻¹' F).Finite :=
      hfin.preimage fun a _ b _ hab => by
        have hab' : 2 * a = 2 * b := hab
        omega
    have hF21 : ((fun i : ℤ => 2 * i + 1) ⁻¹' F).Finite :=
      hfin.preimage fun a _ b _ hab => by
        have hab' : 2 * a + 1 = 2 * b + 1 := hab
        omega
    let Y : Set E3 := (⋃ i ∈ (fun i : ℤ => 2 * i) ⁻¹' F, T'' (2 * i)) ∪
      ((⋃ i ∈ (fun i : ℤ => 2 * i + 1) ⁻¹' F, T'' (2 * i + 1)) \
        ⋃ i, interior (S'' (2 * i))) ∪ {P'}
    have hYc : IsClosed Y :=
      ((hF2.isClosed_biUnion fun i _ => hTc _).union
        ((hF21.isClosed_biUnion fun i _ => hTc _).sdiff
          (isOpen_iUnion fun i => isOpen_interior))).union isClosed_singleton
    have hYX : Y ⊆ X := by
      intro x hx
      rw [hXmem]
      rcases hx with (hx | ⟨hx, hxn⟩) | hx
      · obtain ⟨i, -, hx⟩ := mem_iUnion₂.mp hx
        exact Or.inl (Or.inl ⟨i, hx⟩)
      · obtain ⟨i, -, hx⟩ := mem_iUnion₂.mp hx
        exact Or.inl (Or.inr ⟨⟨i, hx⟩, fun k hk => hxn (mem_iUnion.mpr ⟨k, hk⟩)⟩)
      · exact Or.inr hx
    have hXV : X ∩ V ⊆ Y := by
      rintro x ⟨hx, hxV⟩
      rcases (hXmem x).mp hx with (⟨i, hx⟩ | ⟨⟨i, hx⟩, hxn⟩) | hx
      · exact Or.inl (Or.inl (mem_biUnion (show i ∈ (fun i : ℤ => 2 * i) ⁻¹' F from
          ⟨x, hTφ _ hx, hxV⟩) hx))
      · refine Or.inl (Or.inr ⟨mem_biUnion (show i ∈ (fun i : ℤ => 2 * i + 1) ⁻¹' F from
          ⟨x, hTφ _ hx, hxV⟩) hx, fun hx' => ?_⟩)
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx'
        exact hxn k hk
      · exact Or.inr hx
    exact mem_of_mem_closure_of_inter_subset_isClosed hV hzV hYc hYX hXV hzc
  have hNsc : IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns) := by
    refine isClosed_preimage_val_of_forall_mem_closure fun z hz hzc => ?_
    by_cases hzP : z = P'
    · rw [hzP]
      exact Or.inr rfl
    obtain ⟨V, hV, hzV, hfin⟩ := hfinite z hz hzP
    let Y : Set E3 := (⋃ i ∈ {i | (φ '' S i ∩ V).Nonempty}, S'' i) ∪ {P'}
    have hYc : IsClosed Y :=
      (hfin.isClosed_biUnion fun i _ => (hcompact i).isClosed).union isClosed_singleton
    have hYNs : Y ⊆ Ns := union_subset_union (iUnion₂_subset_iUnion _ _) subset_rfl
    have hNsV : Ns ∩ V ⊆ Y := by
      rintro x ⟨hx | hx, hxV⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact Or.inl (mem_biUnion (show i ∈ {i | (φ '' S i ∩ V).Nonempty} from
          ⟨x, hSφ i hi, hxV⟩) hi)
      · exact Or.inr hx
    exact mem_of_mem_closure_of_inter_subset_isClosed hV hzV hYc hYNs hNsV hzc
  have hcard : ({u, v} : Finset E3).card = 2 := Finset.card_pair huv
  have hCu := ht.dualCell_subset hu
  have hCv := ht.dualCell_subset hv
  have hDC : D {u, v} = C u ∩ C v :=
    (ht.inter_eq_of_mem_faces hu hv huv he (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).symm
  have hDN : D {u, v} ⊆ N := by
    rw [hDC]
    exact inter_subset_left.trans hCu
  have hDbdD : Dbd {u, v} ⊆ D {u, v} := by
    rw [← ht.splitProper _ he hcard]
    exact inter_subset_left
  have hsep₀ := separates_image_interior_of_isEmbedding ht.isEmbedding (union_subset hCu hCv)
    ((ht.dualBall u hu).isPolyhedron.isCompact.union (ht.dualBall v hv).isPolyhedron.isCompact)
    (image_union h (C u) (C v)) (sdiff_subset.trans hDN) (hCu (ht.mem_dualCell hu))
    (hCv (ht.mem_dualCell hv)) (ht.splitSeparates u hu v hv huv he)
  have hspace : K.space ⊆ N := subset_of_mem_nhdsSet ht.isNeighborhood
  have hmid : ({u, v} : Finset E3).centroid ℝ id ∈ K.space :=
    K.convexHull_subset_space he
      (({u, v} : Finset E3).centroid_mem_convexHull (K.nonempty_of_mem_faces he))
  have hvertN : ∀ a ∈ K.vertices, a ∈ N :=
    fun a ha => hspace (Geometry.SimplicialComplex.vertices_subset_space ha)
  have hP'ne : ∀ a ∈ K.vertices, h a ≠ P' := by
    intro a ha hap
    rw [hP'] at hap
    exact vertex_ne_centroid_of_card_eq_two he hcard ha (ht.injOn (hvertN a ha) (hspace hmid) hap)
  have hnotNs : ∀ a ∈ K.vertices, a = u ∨ a = v → h a ∉ Ns := by
    rintro a ha hauv (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine disjoint_left.mp (havoid i) (hSφ i hi) ?_
      rcases hauv with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
    · exact hP'ne a ha hx
  have hX₀Ns : h '' (D {u, v} \ Dbd {u, v}) ⊆ Ns := by
    rintro _ ⟨x, ⟨hxD, hxb⟩, rfl⟩
    by_cases hxP : h x = P'
    · exact Or.inr hxP
    · have hmem : h x ∈ h '' D {u, v} \ (h '' Dbd {u, v} ∪ {P'}) := by
        refine ⟨⟨x, hxD, rfl⟩, ?_⟩
        rintro (⟨w, hw, hwx⟩ | hx')
        · exact hxb (ht.injOn (hDN (hDbdD hw)) (hDN hxD) hwx ▸ hw)
        · exact hxP hx'
      rw [← htw.annuliEq] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact Or.inl (mem_iUnion.mpr ⟨i, interior_subset (hann i ⟨y, hi, hyx⟩)⟩)
  have hout : ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' (h '' (D {u, v} \ Dbd {u, v})) \
      ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns =
      ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' X \
        ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns := by
    rw [sdiff_eq_empty.mpr (preimage_mono hX₀Ns), sdiff_eq_empty.mpr (preimage_mono hXNs)]
  have hfront : frontier (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns) ⊆
      ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' X := by
    intro z hz
    have hzNs : (z : E3) ∈ Ns := hNsc.frontier_subset hz
    have key : ∀ O : Set E3, IsOpen O → O ⊆ Ns → (z : E3) ∉ O := fun O hO hONs hzO =>
      hz.2 (interior_maximal (preimage_mono hONs) (hO.preimage continuous_subtype_val) hzO)
    have hint : ∀ i, (z : E3) ∉ interior (S'' i) := fun i =>
      key _ isOpen_interior (interior_subset.trans
        ((subset_iUnion S'' i).trans subset_union_left))
    rcases hzNs with hzS | hzP
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hzS
      have hzT : (z : E3) ∈ T'' j := by
        rw [hbd j]
        exact ⟨subset_closure hj, hint j⟩
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' j
      · exact (hXmem _).mpr (Or.inl (Or.inl ⟨k, hzT⟩))
      · exact (hXmem _).mpr (Or.inl (Or.inr ⟨⟨k, hzT⟩, fun i hi => hint _ hi⟩))
    · exact (hXmem _).mpr (Or.inr hzP)
  have hHNs : ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u} ⊆
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns)ᶜ := by
    intro z hz hzNs
    rw [mem_preimage, mem_singleton_iff] at hz
    rw [mem_preimage, hz] at hzNs
    exact hnotNs u hu (Or.inl rfl) hzNs
  have hKNs : ((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v} ⊆
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' Ns)ᶜ := by
    intro z hz hzNs
    rw [mem_preimage, mem_singleton_iff] at hz
    rw [mem_preimage, hz] at hzNs
    exact hnotNs v hv (Or.inr rfl) hzNs
  exact ⟨hXc, hsep₀.of_frontier_subset_replacement hXc hNsc hout hfront hHNs hKNs⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/InitialSurfaceSeparates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EdgeCollarFamily.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

noncomputable def tetraDepth (z : Fin 4 → ℝ) : ℝ := min (min (z 0) (z 1)) (min (z 2) (z 3))

noncomputable def tetraRadialPoint (b : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  stdCenter 2 + t • (b - stdCenter 2)

noncomputable def tetraRadialProjection (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  stdCenter 2 + (1 - 4 * tetraDepth z)⁻¹ • (z - stdCenter 2)

def tetraRadialCollar (B : Set (Fin 4 → ℝ)) (τ : (Fin 4 → ℝ) → ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ b ∈ B, ∃ t : ℝ, 1 - τ b ≤ t ∧ t ≤ 1 ∧ tetraRadialPoint b t = z}

theorem stdCenter_two_apply (i : Fin 4) : stdCenter 2 i = 1 / 4 := by
  simp only [stdCenter]
  norm_num

theorem tetraRadialPoint_apply (b : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    tetraRadialPoint b t i = 1 / 4 + t * (b i - 1 / 4) := by
  simp only [tetraRadialPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    stdCenter_two_apply]

theorem tetraRadialProjection_apply (z : Fin 4 → ℝ) (i : Fin 4) :
    tetraRadialProjection z i = 1 / 4 + (1 - 4 * tetraDepth z)⁻¹ * (z i - 1 / 4) := by
  simp only [tetraRadialProjection, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    stdCenter_two_apply]

theorem tetraRadialPoint_one (b : Fin 4 → ℝ) : tetraRadialPoint b 1 = b := by
  funext i
  rw [tetraRadialPoint_apply]
  ring

theorem tetraDepth_le (z : Fin 4 → ℝ) (i : Fin 4) : tetraDepth z ≤ z i := by
  unfold tetraDepth
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem exists_eq_tetraDepth (z : Fin 4 → ℝ) : ∃ i, z i = tetraDepth z := by
  unfold tetraDepth
  rcases min_choice (min (z 0) (z 1)) (min (z 2) (z 3)) with h | h <;> rw [h]
  · rcases min_choice (z 0) (z 1) with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rcases min_choice (z 2) (z 3) with h' | h' <;> rw [h']
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem le_tetraDepth {z : Fin 4 → ℝ} {a : ℝ} (h : ∀ i, a ≤ z i) : a ≤ tetraDepth z := by
  obtain ⟨i, hi⟩ := exists_eq_tetraDepth z
  rw [← hi]
  exact h i

theorem continuous_tetraDepth : Continuous tetraDepth := by
  unfold tetraDepth
  exact ((continuous_apply 0).min (continuous_apply 1)).min
    ((continuous_apply 2).min (continuous_apply 3))

theorem tetraDepth_stdCenter : tetraDepth (stdCenter 2) = 1 / 4 :=
  le_antisymm ((tetraDepth_le _ 0).trans (stdCenter_two_apply 0).le)
    (le_tetraDepth fun i => (stdCenter_two_apply i).ge)

theorem tetraDepth_eq_zero {b : Fin 4 → ℝ} (hb : b ∈ stdSimplexBoundary 3) : tetraDepth b = 0 := by
  obtain ⟨hbΔ, i, hi⟩ := hb
  exact le_antisymm ((tetraDepth_le b i).trans hi.le) (le_tetraDepth hbΔ.1)

theorem tetraDepth_tetraRadialPoint {b : Fin 4 → ℝ} (hb : b ∈ stdSimplexBoundary 3) {t : ℝ}
    (ht : 0 ≤ t) : tetraDepth (tetraRadialPoint b t) = (1 - t) / 4 := by
  obtain ⟨hbΔ, i, hi⟩ := hb
  apply le_antisymm
  · calc tetraDepth (tetraRadialPoint b t) ≤ tetraRadialPoint b t i := tetraDepth_le _ i
      _ = (1 - t) / 4 := by
          rw [tetraRadialPoint_apply, hi]
          ring
  · refine le_tetraDepth fun j => ?_
    rw [tetraRadialPoint_apply]
    have := mul_nonneg ht (hbΔ.1 j)
    nlinarith

theorem tetraRadialPoint_mem_stdSimplex {b : Fin 4 → ℝ} (hb : b ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : tetraRadialPoint b t ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) :=
  (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 4)).add_smul_sub_mem
    (openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 2)) hb ⟨ht0, ht1⟩

theorem tetraRadialPoint_mem_openSimplex {b : Fin 4 → ℝ} (hb : b ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) : tetraRadialPoint b t ∈ openSimplex (stdVertices 2) := by
  refine (mem_openSimplex_stdVertices_iff 2).mpr
    ⟨fun i => ?_, (tetraRadialPoint_mem_stdSimplex hb ht0 ht1.le).2⟩
  rw [tetraRadialPoint_apply]
  have := mul_nonneg ht0 (hb.1 i)
  nlinarith

theorem eq_of_tetraRadialPoint_eq {b b' : Fin 4 → ℝ} (hb : b ∈ stdSimplexBoundary 3)
    (hb' : b' ∈ stdSimplexBoundary 3) {t t' : ℝ} (ht : 0 < t) (ht' : 0 ≤ t')
    (h : tetraRadialPoint b t = tetraRadialPoint b' t') : b = b' ∧ t = t' := by
  have htt : t = t' := by
    have h1 := congrArg tetraDepth h
    rw [tetraDepth_tetraRadialPoint hb ht.le, tetraDepth_tetraRadialPoint hb' ht'] at h1
    linarith
  subst htt
  refine ⟨?_, rfl⟩
  funext i
  have h2 := congrFun h i
  rw [tetraRadialPoint_apply, tetraRadialPoint_apply] at h2
  have h3 : t * (b i - b' i) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

theorem dist_tetraRadialPoint_le {b : Fin 4 → ℝ} (hb : b ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) {t : ℝ}
    (ht : t ≤ 1) : dist (tetraRadialPoint b t) b ≤ 1 - t := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  rw [Pi.sub_apply, tetraRadialPoint_apply, Real.norm_eq_abs, abs_le]
  have hb1 : b i ≤ 1 := by
    rw [← hb.2]
    exact Finset.single_le_sum (fun j _ => hb.1 j) (Finset.mem_univ i)
  have hs : 0 ≤ 1 - t := by linarith
  have h1 := mul_nonneg hs (hb.1 i)
  have h2 := mul_nonneg hs (sub_nonneg.mpr hb1)
  constructor <;> nlinarith

theorem tetraRadialProjection_mem {z : Fin 4 → ℝ} (hz : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4))
    (hd : tetraDepth z < 1 / 4) : tetraRadialProjection z ∈ stdSimplexBoundary 3 := by
  have hs : 0 < 1 - 4 * tetraDepth z := by linarith
  have hsne : 1 - 4 * tetraDepth z ≠ 0 := hs.ne'
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [tetraRadialProjection_apply]
    have h1 := tetraDepth_le z i
    have h2 : (1 - 4 * tetraDepth z)⁻¹ * (tetraDepth z - 1 / 4) = -(1 / 4) := by
      field_simp
      ring
    have h3 : (1 - 4 * tetraDepth z)⁻¹ * (tetraDepth z - 1 / 4) ≤
        (1 - 4 * tetraDepth z)⁻¹ * (z i - 1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs.le)
    linarith
  · change ∑ i : Fin 4, tetraRadialProjection z i = 1
    rw [Fin.sum_univ_four, tetraRadialProjection_apply, tetraRadialProjection_apply,
      tetraRadialProjection_apply, tetraRadialProjection_apply]
    have hsum : z 0 + z 1 + z 2 + z 3 = 1 := by
      rw [← Fin.sum_univ_four]
      exact hz.2
    have h4 : (1 - 4 * tetraDepth z)⁻¹ * (z 0 - 1 / 4) +
        (1 - 4 * tetraDepth z)⁻¹ * (z 1 - 1 / 4) + (1 - 4 * tetraDepth z)⁻¹ * (z 2 - 1 / 4) +
        (1 - 4 * tetraDepth z)⁻¹ * (z 3 - 1 / 4) =
        (1 - 4 * tetraDepth z)⁻¹ * (z 0 + z 1 + z 2 + z 3 - 1) := by ring
    rw [hsum, sub_self, mul_zero] at h4
    linarith
  · obtain ⟨i, hi⟩ := exists_eq_tetraDepth z
    refine ⟨i, ?_⟩
    rw [tetraRadialProjection_apply, hi]
    field_simp
    ring

theorem tetraRadialPoint_tetraRadialProjection {z : Fin 4 → ℝ} (hd : tetraDepth z < 1 / 4) :
    tetraRadialPoint (tetraRadialProjection z) (1 - 4 * tetraDepth z) = z := by
  have hsne : 1 - 4 * tetraDepth z ≠ 0 := (by linarith : (0 : ℝ) < 1 - 4 * tetraDepth z).ne'
  funext i
  rw [tetraRadialPoint_apply, tetraRadialProjection_apply]
  field_simp
  ring

theorem tetraRadialProjection_eq_self {b : Fin 4 → ℝ} (hb : b ∈ stdSimplexBoundary 3) :
    tetraRadialProjection b = b := by
  funext i
  rw [tetraRadialProjection_apply, tetraDepth_eq_zero hb]
  ring

theorem continuousAt_tetraRadialProjection {z : Fin 4 → ℝ} (hd : tetraDepth z < 1 / 4) :
    ContinuousAt tetraRadialProjection z := by
  have hsne : 1 - 4 * tetraDepth z ≠ 0 := (by linarith : (0 : ℝ) < 1 - 4 * tetraDepth z).ne'
  unfold tetraRadialProjection
  exact continuousAt_const.add (((continuousAt_const.sub (continuousAt_const.mul
    continuous_tetraDepth.continuousAt)).inv₀ hsne).smul (continuousAt_id.sub continuousAt_const))

section Collar

variable {B : Set (Fin 4 → ℝ)} {τ : (Fin 4 → ℝ) → ℝ}

theorem tetraRadialCollar_subset_stdSimplex (hB : B ⊆ stdSimplexBoundary 3)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) : tetraRadialCollar B τ ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) := by
  rintro _ ⟨b, hb, t, ht1, ht2, rfl⟩
  exact tetraRadialPoint_mem_stdSimplex (hB hb).1 (by linarith [hτ1 b]) ht2

theorem subset_tetraRadialCollar (hτ0 : ∀ b, 0 ≤ τ b) : B ⊆ tetraRadialCollar B τ :=
  fun b hb => ⟨b, hb, 1, by linarith [hτ0 b], le_rfl, tetraRadialPoint_one b⟩

theorem tetraDepth_le_of_mem_tetraRadialCollar (hB : B ⊆ stdSimplexBoundary 3)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) {z : Fin 4 → ℝ} (hz : z ∈ tetraRadialCollar B τ) :
    tetraDepth z ≤ 1 / 8 := by
  obtain ⟨b, hb, t, ht1, ht2, rfl⟩ := hz
  rw [tetraDepth_tetraRadialPoint (hB hb) (by linarith [hτ1 b])]
  linarith [hτ1 b]

theorem stdCenter_notMem_tetraRadialCollar (hB : B ⊆ stdSimplexBoundary 3)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) : stdCenter 2 ∉ tetraRadialCollar B τ := fun hc => by
  have h := tetraDepth_le_of_mem_tetraRadialCollar hB hτ1 hc
  rw [tetraDepth_stdCenter] at h
  norm_num at h

theorem mem_of_mem_tetraRadialCollar_of_notMem_openSimplex (hB : B ⊆ stdSimplexBoundary 3)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) {z : Fin 4 → ℝ} (hz : z ∈ tetraRadialCollar B τ)
    (hzo : z ∉ openSimplex (stdVertices 2)) : z ∈ B := by
  obtain ⟨b, hb, t, ht1, ht2, rfl⟩ := hz
  rcases ht2.lt_or_eq with ht | ht
  · exact absurd (tetraRadialPoint_mem_openSimplex (hB hb).1 (by linarith [hτ1 b]) ht) hzo
  · rw [ht, tetraRadialPoint_one]
    exact hb

theorem exists_dist_le_of_mem_tetraRadialCollar (hB : B ⊆ stdSimplexBoundary 3)
    {z : Fin 4 → ℝ} (hz : z ∈ tetraRadialCollar B τ) : ∃ b ∈ B, dist z b ≤ τ b := by
  obtain ⟨b, hb, t, ht1, ht2, rfl⟩ := hz
  exact ⟨b, hb, (dist_tetraRadialPoint_le (hB hb).1 ht2).trans (by linarith)⟩

theorem mem_of_mem_tetraRadialCollar_of_mem {Z : Set (Fin 4 → ℝ)} (hB : B ⊆ stdSimplexBoundary 3)
    (hτ0 : ∀ b, 0 ≤ τ b) (hτZ : ∀ b, τ b ≤ Metric.infDist b Z / 2) {z : Fin 4 → ℝ}
    (hz : z ∈ tetraRadialCollar B τ) (hzZ : z ∈ Z) : z ∈ B := by
  obtain ⟨b, hb, t, ht1, ht2, rfl⟩ := hz
  rcases (hτ0 b).eq_or_lt with h0 | h0
  · have ht : t = 1 := le_antisymm ht2 (by linarith)
    rw [ht, tetraRadialPoint_one]
    exact hb
  · exfalso
    have hdist := dist_tetraRadialPoint_le (hB hb).1 ht2
    have hinf : Metric.infDist b Z ≤ dist b (tetraRadialPoint b t) :=
      Metric.infDist_le_dist_of_mem hzZ
    rw [dist_comm] at hinf
    have := hτZ b
    linarith

theorem isCompact_tetraRadialCollar (hBc : IsCompact B) (hτ : Continuous τ)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) : IsCompact (tetraRadialCollar B τ) := by
  have hS : IsCompact {p : (Fin 4 → ℝ) × ℝ | p.1 ∈ B ∧ 1 - τ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
    refine (hBc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
    · exact (hBc.isClosed.preimage continuous_fst).inter
        ((isClosed_le (continuous_const.sub (hτ.comp continuous_fst)) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    · intro p hp
      exact ⟨hp.1, by linarith [hτ1 p.1, hp.2.1], hp.2.2⟩
  have heq : tetraRadialCollar B τ = (fun p : (Fin 4 → ℝ) × ℝ => tetraRadialPoint p.1 p.2) ''
      {p : (Fin 4 → ℝ) × ℝ | p.1 ∈ B ∧ 1 - τ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext z
    constructor
    · rintro ⟨b, hb, t, ht1, ht2, rfl⟩
      exact ⟨(b, t), ⟨hb, ht1, ht2⟩, rfl⟩
    · rintro ⟨⟨b, t⟩, ⟨hb, ht1, ht2⟩, rfl⟩
      exact ⟨b, hb, t, ht1, ht2, rfl⟩
  rw [heq]
  refine hS.image ?_
  unfold tetraRadialPoint
  exact continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))

theorem disjoint_tetraRadialCollar {B' : Set (Fin 4 → ℝ)} {τ' : (Fin 4 → ℝ) → ℝ}
    (hB : B ⊆ stdSimplexBoundary 3) (hB' : B' ⊆ stdSimplexBoundary 3) (hτ1 : ∀ b, τ b ≤ 1 / 2)
    (hτ1' : ∀ b, τ' b ≤ 1 / 2) (hd : Disjoint B B') :
    Disjoint (tetraRadialCollar B τ) (tetraRadialCollar B' τ') := by
  rw [disjoint_left]
  rintro _ ⟨b, hb, t, ht1, ht2, rfl⟩ ⟨b', hb', t', ht1', ht2', heq⟩
  have hbb := (eq_of_tetraRadialPoint_eq (hB hb) (hB' hb') (by linarith [hτ1 b])
    (by linarith [hτ1' b']) heq.symm).1
  refine disjoint_left.mp hd hb ?_
  rw [hbb]
  exact hb'

theorem starConvex_sdiff_tetraRadialCollar (hB : B ⊆ stdSimplexBoundary 3)
    (hτ1 : ∀ b, τ b ≤ 1 / 2) :
    StarConvex ℝ (stdCenter 2) (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) \ tetraRadialCollar B τ) := by
  have hcΔ : stdCenter 2 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 2)
  intro y ⟨hyΔ, hyM⟩ a b ha hb hab
  refine ⟨(Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 4)) hcΔ hyΔ ha hb hab, fun hw => ?_⟩
  have hwd := tetraDepth_le_of_mem_tetraRadialCollar hB hτ1 hw
  have ha' : a = 1 - b := by linarith
  subst ha'
  by_cases hyc : tetraDepth y < 1 / 4
  · have hs0 : 0 < 1 - 4 * tetraDepth y := by linarith
    have hsne : 1 - 4 * tetraDepth y ≠ 0 := hs0.ne'
    have hy0 : 0 ≤ tetraDepth y := le_tetraDepth hyΔ.1
    have hπ := tetraRadialProjection_mem hyΔ hyc
    have hweq : (1 - b) • stdCenter 2 + b • y =
        tetraRadialPoint (tetraRadialProjection y) (b * (1 - 4 * tetraDepth y)) := by
      funext i
      rw [tetraRadialPoint_apply, tetraRadialProjection_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdCenter_two_apply]
      field_simp
      ring
    obtain ⟨b₀, hb₀, t₀, ht₀1, ht₀2, hρ⟩ := hw
    rw [hweq] at hρ
    obtain ⟨hbb, htt⟩ := eq_of_tetraRadialPoint_eq (hB hb₀) hπ (by linarith [hτ1 b₀])
      (mul_nonneg hb hs0.le) hρ
    apply hyM
    have hb1 : b ≤ 1 := by linarith
    have hbs : b * (1 - 4 * tetraDepth y) ≤ 1 - 4 * tetraDepth y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hs0.le]
    refine ⟨tetraRadialProjection y, hbb ▸ hb₀, 1 - 4 * tetraDepth y, ?_, by linarith,
      tetraRadialPoint_tetraRadialProjection hyc⟩
    rw [← hbb]
    linarith
  · have hge : ∀ i, 1 / 4 ≤ y i := fun i => (not_lt.mp hyc).trans (tetraDepth_le y i)
    have hw4 : 1 / 4 ≤ tetraDepth ((1 - b) • stdCenter 2 + b • y) := by
      refine le_tetraDepth fun i => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdCenter_two_apply]
      have := mul_le_mul_of_nonneg_left (hge i) hb
      linarith
    linarith

theorem exists_ball_inter_subset_tetraRadialCollar {β : Fin 4 → ℝ}
    (hβ : β ∈ stdSimplexBoundary 3) (hτ : ContinuousAt τ β) (hτβ : 0 < τ β)
    (hBβ : ∀ᶠ b in 𝓝[stdSimplexBoundary 3] β, b ∈ B) :
    ∃ r > 0, Metric.ball β r ∩ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ⊆ tetraRadialCollar B τ := by
  have hd0 : tetraDepth β = 0 := tetraDepth_eq_zero hβ
  have hdlt : tetraDepth β < 1 / 4 := by
    rw [hd0]
    norm_num
  have hπβ : tetraRadialProjection β = β := tetraRadialProjection_eq_self hβ
  have hπc : ContinuousAt tetraRadialProjection β := continuousAt_tetraRadialProjection hdlt
  have hU : {z | tetraDepth z < 1 / 4} ∈ 𝓝 β :=
    (isOpen_lt continuous_tetraDepth continuous_const).mem_nhds hdlt
  have hπ : Tendsto tetraRadialProjection (𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin 4)] β)
      (𝓝[stdSimplexBoundary 3] β) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto tetraRadialProjection (𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin 4)] β)
          (𝓝 (tetraRadialProjection β)) := hπc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hπβ] at h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with z hz hzd
      exact tetraRadialProjection_mem hz hzd
  have h1 : ∀ᶠ z in 𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin 4)] β, tetraRadialProjection z ∈ B := hπ.eventually hBβ
  have hτπ : ContinuousAt (fun z => τ (tetraRadialProjection z)) β := hτ.comp_of_eq hπc hπβ
  have hlt : 1 - τ (tetraRadialProjection β) < 1 - 4 * tetraDepth β := by
    rw [hπβ, hd0]
    linarith
  have h2 : ∀ᶠ z in 𝓝 β, 1 - τ (tetraRadialProjection z) < 1 - 4 * tetraDepth z :=
    (continuousAt_const.sub hτπ).eventually_lt
      (continuousAt_const.sub (continuousAt_const.mul continuous_tetraDepth.continuousAt)) hlt
  have hall : ∀ᶠ z in 𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin 4)] β, z ∈ tetraRadialCollar B τ := by
    filter_upwards [self_mem_nhdsWithin, h1, mem_nhdsWithin_of_mem_nhds hU,
      mem_nhdsWithin_of_mem_nhds h2] with z hz hzB hzd hzτ
    have hz0 : 0 ≤ tetraDepth z := le_tetraDepth hz.1
    exact ⟨tetraRadialProjection z, hzB, 1 - 4 * tetraDepth z, hzτ.le, by linarith,
      tetraRadialPoint_tetraRadialProjection hzd⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hall
  exact ⟨r, hr, hball⟩

end Collar

section Leaves

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

theorem exists_edgeCollarFamily (ht : IsTube K N C D Dbd h N') (V : E3 → Set E3)
    (hV : ∀ v ∈ K.vertices, V v ∈ nhdsSet (h '' C v)) :
    ∃ W : Finset E3 → Set E3, IsEdgeCollarFamily K C D Dbd h V W := by
  have hcont := ht.continuousOn
  have hinj := ht.injOn
  have hVfin := ht.finite_vertices
  have hvert : ∀ e ∈ K.faces, ∀ a ∈ e, a ∈ K.vertices := fun e he a ha =>
    K.down_closed he (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
  have hCN : ∀ a ∈ K.vertices, C a ⊆ N := fun a ha => ht.dualCell_subset ha
  have hCc : ∀ a ∈ K.vertices, IsCompact (C a) := fun a ha =>
    (ht.dualBall a ha).isPolyhedron.isCompact
  have hC'c : ∀ a ∈ K.vertices, IsCompact (h '' C a) := fun a ha =>
    (hCc a ha).image_of_continuousOn (hcont.mono (hCN a ha))
  have hKN : K.space ⊆ N := subset_of_mem_nhdsSet ht.isNeighborhood
  have hKcl : IsClosed (h '' K.space) := by
    have : Finite K.faces := ht.facesFinite.to_subtype
    exact ((isPolyhedron_space K).isCompact.image_of_continuousOn (hcont.mono hKN)).isClosed
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ v ∈ K.vertices, Metric.thickening ε (h '' C v) ⊆ V v := by
    have hev : ∀ v ∈ K.vertices, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Metric.thickening ε (h '' C v) ⊆ V v := by
      intro v hv
      obtain ⟨U, hU, hCU, hUV⟩ := mem_nhdsSet_iff_exists.mp (hV v hv)
      obtain ⟨δ, hδ, hδU⟩ := (hC'c v hv).exists_thickening_subset_open hU hCU
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact (Metric.thickening_mono hε.2.le _).trans (hδU.trans hUV)
    obtain ⟨ε, hε1, hε2⟩ :=
      (((eventually_all_finite hVfin).mpr hev).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε2, hε1⟩
  have hmodel : ∀ a : E3, ∃ g : (Fin 4 → ℝ) → E3, ∃ δ : ℝ, a ∈ K.vertices →
      ContinuousOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∧ InjOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) ∧
      g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 4) = h '' C a ∧ g '' stdSimplexBoundary 3 = frontier (h '' C a) ∧
      g '' openSimplex (stdVertices 2) = interior (h '' C a) ∧ 0 < δ ∧
      ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4), ∀ y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4), dist x y < δ →
        dist (g x) (g y) < ε := by
    intro a
    by_cases ha : a ∈ K.vertices
    · obtain ⟨g, hgc, hgi, hgim, hgbd, hgint⟩ := ht.exists_dualCell_model ha
      obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
        ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 4)).uniformContinuousOn_of_continuous hgc) ε hε
      exact ⟨g, δ, fun _ => ⟨hgc, hgi, hgim, hgbd, hgint, hδ, hδg⟩⟩
    · exact ⟨fun _ => 0, 0, fun h' => absurd h' ha⟩
  choose g δ hg using hmodel
  obtain ⟨τ, hτdef⟩ : ∃ τ : E3 → (Fin 4 → ℝ) → ℝ, τ = fun a b => min (1 / 2) (min (δ a / 2)
      (Metric.infDist b (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space)) / 2)) := ⟨_, rfl⟩
  have hτ1 : ∀ a b, τ a b ≤ 1 / 2 := fun a b => by
    rw [hτdef]
    exact min_le_left _ _
  have hτδ : ∀ a b, τ a b ≤ δ a / 2 := fun a b => by
    rw [hτdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hτZ : ∀ a b, τ a b ≤
      Metric.infDist b (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space)) / 2 := fun a b => by
    rw [hτdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hτ0 : ∀ a ∈ K.vertices, ∀ b, 0 ≤ τ a b := fun a ha b => by
    have hδ := (hg a ha).2.2.2.2.2.1
    have hinf := Metric.infDist_nonneg (x := b)
      (s := Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space))
    rw [hτdef]
    exact le_min (by norm_num) (le_min (by linarith) (by linarith))
  have hτc : ∀ a, Continuous (τ a) := fun a => by
    rw [hτdef]
    exact continuous_const.min (continuous_const.min
      ((Metric.continuous_infDist_pt _).div_const 2))
  obtain ⟨Bs, hBdef⟩ : ∃ Bs : E3 → Finset E3 → Set (Fin 4 → ℝ),
      Bs = fun a e => Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' D e) := ⟨_, rfl⟩
  have hBmem : ∀ a e b, b ∈ Bs a e ↔ b ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∧ g a b ∈ h '' D e := by
    intro a e b
    rw [hBdef]
    exact Iff.rfl
  obtain ⟨M, hMdef⟩ : ∃ M : E3 → Finset E3 → Set (Fin 4 → ℝ),
      M = fun a e => tetraRadialCollar (Bs a e) (τ a) := ⟨_, rfl⟩
  have hMeq : ∀ a e, M a e = tetraRadialCollar (Bs a e) (τ a) := by
    intro a e
    rw [hMdef]
  have hDc : ∀ e ∈ K.faces, e.card = 2 → IsCompact (D e) := fun e he hc => by
    obtain ⟨r, hr, -⟩ := ht.splitCell e he hc
    exact (show IsPLBall 2 (D e) from ⟨r, hr⟩).isPolyhedron.isCompact
  have hDCa : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, D e ⊆ C a := fun e he hc a hae =>
    (ht.splitDisk_subset_frontier (hvert e he a hae) he hc hae).trans
      (hCc a (hvert e he a hae)).isClosed.frontier_subset
  have hDN : ∀ e ∈ K.faces, e.card = 2 → D e ⊆ N := fun e he hc => by
    obtain ⟨a, hae⟩ := K.nonempty_of_mem_faces he
    exact (hDCa e he hc a hae).trans (hCN a (hvert e he a hae))
  have hDfrA : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, h '' D e ⊆ frontier (h '' C a) := by
    intro e he hc a hae
    have ha := hvert e he a hae
    rw [frontier_image_eq_image_frontier_of_isCompact (hCc a ha) (hcont.mono (hCN a ha))
      (hinj.mono (hCN a ha))]
    exact image_mono (ht.splitDisk_subset_frontier ha he hc hae)
  have hBbd : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, Bs a e ⊆ stdSimplexBoundary 3 := by
    intro e he hc a hae b hb
    have ha := hvert e he a hae
    obtain ⟨hbΔ, hbD⟩ := (hBmem a e b).mp hb
    obtain ⟨-, hgi, -, hgbd, -⟩ := hg a ha
    have hfr := hDfrA e he hc a hae hbD
    rw [← hgbd] at hfr
    obtain ⟨b', hb', hbb'⟩ := hfr
    rw [← hgi hb'.1 hbΔ hbb']
    exact hb'
  have hBc : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, IsCompact (Bs a e) := by
    intro e he hc a hae
    have ha := hvert e he a hae
    have hcl : IsClosed (Bs a e) := by
      rw [hBdef]
      exact (hg a ha).1.preimage_isClosed_of_isClosed (Convexity.StdSimplex.isCompact_coordinateSet ℝ _).isClosed
        ((hDc e he hc).image_of_continuousOn (hcont.mono (hDN e he hc))).isClosed
    exact (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 4)).of_isClosed_subset hcl
      fun b hb => ((hBmem a e b).mp hb).1
  have hMsubΔ : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, M a e ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) :=
    fun e he hc a hae => by
      rw [hMeq]
      exact tetraRadialCollar_subset_stdSimplex (hBbd e he hc a hae) (hτ1 a)
  have hBM : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, Bs a e ⊆ M a e := fun e he hc a hae => by
    rw [hMeq]
    exact subset_tetraRadialCollar (hτ0 a (hvert e he a hae))
  have hGsub : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, g a '' M a e ⊆ h '' C a :=
    fun e he hc a hae => by
      rw [← (hg a (hvert e he a hae)).2.2.1]
      exact image_mono (hMsubΔ e he hc a hae)
  have hGc : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, IsCompact (g a '' M a e) :=
    fun e he hc a hae => by
      have hMc : IsCompact (M a e) := by
        rw [hMeq]
        exact isCompact_tetraRadialCollar (hBc e he hc a hae) (hτc a) (hτ1 a)
      exact hMc.image_of_continuousOn ((hg a (hvert e he a hae)).1.mono (hMsubΔ e he hc a hae))
  have hDG : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, h '' D e ⊆ g a '' M a e := by
    intro e he hc a hae y hy
    have ha := hvert e he a hae
    obtain ⟨-, -, -, hgbd, -⟩ := hg a ha
    have hfr := hDfrA e he hc a hae hy
    rw [← hgbd] at hfr
    obtain ⟨β, hβ, hgβ⟩ := hfr
    refine ⟨β, hBM e he hc a hae ((hBmem a e β).mpr ⟨hβ.1, ?_⟩), hgβ⟩
    rw [hgβ]
    exact hy
  have hGbd : ∀ e ∈ K.faces, e.card = 2 → ∀ a ∈ e, ∀ z ∈ g a '' M a e,
      z ∉ interior (h '' C a) → z ∈ h '' D e := by
    intro e he hc a hae z hz hzi
    have ha := hvert e he a hae
    obtain ⟨-, -, -, -, hgint, -, -⟩ := hg a ha
    obtain ⟨w, hw, rfl⟩ := hz
    have hwo : w ∉ openSimplex (stdVertices 2) := by
      intro hwo
      apply hzi
      rw [← hgint]
      exact ⟨w, hwo, rfl⟩
    rw [hMeq] at hw
    exact ((hBmem a e w).mp (mem_of_mem_tetraRadialCollar_of_notMem_openSimplex
      (hBbd e he hc a hae) (hτ1 a) hw hwo)).2
  have hIeqp : ∀ e ∈ K.faces, ∀ a ∈ e, ∀ a' ∈ e, interior (h '' C a ∪ h '' C a') =
      h '' interior (C a ∪ C a') := by
    intro e he a hae a' ha'e
    have ha := hvert e he a hae
    have ha' := hvert e he a' ha'e
    rw [← image_union]
    exact interior_image_eq_image_interior_of_isCompact ((hCc a ha).union (hCc a' ha'))
      (hcont.mono (union_subset (hCN a ha) (hCN a' ha')))
      (hinj.mono (union_subset (hCN a ha) (hCN a' ha')))
  have hFeqp : ∀ e ∈ K.faces, ∀ a ∈ e, ∀ a' ∈ e, frontier (h '' C a ∪ h '' C a') =
      h '' frontier (C a ∪ C a') := by
    intro e he a hae a' ha'e
    have ha := hvert e he a hae
    have ha' := hvert e he a' ha'e
    rw [← image_union]
    exact frontier_image_eq_image_frontier_of_isCompact ((hCc a ha).union (hCc a' ha'))
      (hcont.mono (union_subset (hCN a ha) (hCN a' ha')))
      (hinj.mono (union_subset (hCN a ha) (hCN a' ha')))
  have hDIp : ∀ e ∈ K.faces, ∀ a ∈ e, ∀ a' ∈ e, a ≠ a' →
      h '' (D e \ Dbd e) ⊆ interior (h '' C a ∪ h '' C a') := by
    intro e he a hae a' ha'e haa'
    rw [hIeqp e he a hae a' ha'e]
    exact image_mono (ht.splitDisk_sdiff_subset_interior (hvert e he a hae) (hvert e he a' ha'e)
      haa' he hae ha'e)
  obtain ⟨Wf, hWf⟩ : ∃ Wf : Finset E3 → Set E3, Wf = fun e => ⋃ a ∈ e, g a '' M a e :=
    ⟨_, rfl⟩
  have hWe : ∀ e, Wf e = ⋃ a ∈ e, g a '' M a e := by
    intro e
    rw [hWf]
  refine ⟨Wf, ?_⟩
  intro e he hc
  obtain ⟨u, hue⟩ := K.nonempty_of_mem_faces he
  obtain ⟨v, hve, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) u
  have huv : u ≠ v := Ne.symm hvu
  have hDK : h '' D e ∩ h '' K.space = {h (e.centroid ℝ id)} := by
    rw [← hinj.image_inter (hDN e he hc) hKN, ht.splitMidpoint he hc, image_singleton]
  have hWcl : IsClosed (Wf e) := by
    rw [hWe]
    exact isClosed_biUnion_finset fun a hae => (hGc e he hc a hae).isClosed
  have hWK : Wf e ∩ h '' K.space = {h (e.centroid ℝ id)} := by
    apply Subset.antisymm
    · rintro z ⟨hzW, hzK⟩
      rw [hWe] at hzW
      obtain ⟨a, hae, hza⟩ := mem_iUnion₂.mp hzW
      have ha := hvert e he a hae
      obtain ⟨w, hw, rfl⟩ := hza
      have hwZ : w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space) :=
        ⟨hMsubΔ e he hc a hae hw, hzK⟩
      rw [hMeq] at hw
      have hwB := mem_of_mem_tetraRadialCollar_of_mem (hBbd e he hc a hae) (hτ0 a ha) (hτZ a)
        hw hwZ
      rw [← hDK]
      exact ⟨((hBmem a e w).mp hwB).2, hzK⟩
    · rintro _ rfl
      have hmid : e.centroid ℝ id ∈ D e ∩ K.space := by
        rw [ht.splitMidpoint he hc]
        exact mem_singleton _
      refine ⟨?_, ⟨_, hmid.2, rfl⟩⟩
      rw [hWe]
      exact mem_iUnion₂.mpr ⟨u, hue, hDG e he hc u hue ⟨_, hmid.1, rfl⟩⟩
  have hlocal : ∀ a ∈ e, ∀ a' ∈ e, a ≠ a' → ∀ y ∈ h '' (D e \ Dbd e),
      y ≠ h (e.centroid ℝ id) → ∃ T : Set E3, IsOpen T ∧ y ∈ T ∧ T ∩ h '' C a ⊆ g a '' M a e := by
    intro a hae a' ha'e haa' y hyD hyc
    have ha := hvert e he a hae
    have ha' := hvert e he a' ha'e
    obtain ⟨hgc, hgi, hgim, hgbd, -, hδ, -⟩ := hg a ha
    have hyI := hDIp e he a hae a' ha'e haa' hyD
    have hyD' : y ∈ h '' D e := image_mono sdiff_subset hyD
    have hyfr := hDfrA e he hc a hae hyD'
    rw [← hgbd] at hyfr
    obtain ⟨β, hβ, hgβ⟩ := hyfr
    have hkey : ∀ w ∈ frontier (h '' C a), w ∈ interior (h '' C a ∪ h '' C a') →
        w ∈ h '' D e := by
      intro w hwF hwI
      have hwC : w ∈ h '' C a := (hC'c a ha).isClosed.frontier_subset hwF
      by_contra hwD
      have hwa' : w ∉ h '' C a' := by
        intro hwa'
        apply hwD
        rw [← ht.inter_eq_of_mem_faces ha ha' haa' he hae ha'e,
          hinj.image_inter (hCN a ha) (hCN a' ha')]
        exact ⟨hwC, hwa'⟩
      have hopen : IsOpen (interior (h '' C a ∪ h '' C a') ∩ (h '' C a')ᶜ) :=
        isOpen_interior.inter (hC'c a' ha').isClosed.isOpen_compl
      have hsub : interior (h '' C a ∪ h '' C a') ∩ (h '' C a')ᶜ ⊆ h '' C a := by
        rintro x ⟨hxI, hxa'⟩
        rcases interior_subset hxI with h1 | h1
        · exact h1
        · exact absurd h1 hxa'
      exact hwF.2 (interior_maximal hsub hopen ⟨hwI, hwa'⟩)
    have hBβ : ∀ᶠ b in 𝓝[stdSimplexBoundary 3] β, b ∈ Bs a e := by
      have hyI' : g a β ∈ interior (h '' C a ∪ h '' C a') := by
        rw [hgβ]
        exact hyI
      have h1 : g a ⁻¹' interior (h '' C a ∪ h '' C a') ∈ 𝓝[Convexity.StdSimplex.coordinateSet ℝ (Fin 4)] β :=
        (hgc β hβ.1).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hyI')
      have h2 : g a ⁻¹' interior (h '' C a ∪ h '' C a') ∈ 𝓝[stdSimplexBoundary 3] β :=
        nhdsWithin_mono _ (s := stdSimplexBoundary 3)
          (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) (fun b hb => hb.1) h1
      filter_upwards [h2, self_mem_nhdsWithin] with b hbI hb
      refine (hBmem a e b).mpr ⟨hb.1, hkey _ ?_ hbI⟩
      rw [← hgbd]
      exact ⟨b, hb, rfl⟩
    have hZcl : IsClosed (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space)) :=
      hgc.preimage_isClosed_of_isClosed (Convexity.StdSimplex.isCompact_coordinateSet ℝ _).isClosed hKcl
    have hZne : (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space)).Nonempty := by
      have hha : h a ∈ g a '' Convexity.StdSimplex.coordinateSet ℝ (Fin 4) := by
        rw [hgim]
        exact ⟨a, ht.mem_dualCell ha, rfl⟩
      obtain ⟨w, hw, hwa⟩ := hha
      exact ⟨w, hw, a, Geometry.SimplicialComplex.vertices_subset_space ha, hwa.symm⟩
    have hβZ : β ∉ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) ∩ g a ⁻¹' (h '' K.space) := by
      rintro ⟨-, hβK⟩
      have hyK : y ∈ h '' K.space := by
        rw [← hgβ]
        exact hβK
      have hmem : y ∈ h '' D e ∩ h '' K.space := ⟨hyD', hyK⟩
      rw [hDK] at hmem
      exact hyc hmem
    have hτβ : 0 < τ a β := by
      have hinf := (hZcl.notMem_iff_infDist_pos hZne).mp hβZ
      rw [hτdef]
      exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    obtain ⟨r, hr, hball⟩ := exists_ball_inter_subset_tetraRadialCollar hβ
      (hτc a).continuousAt hτβ hBβ
    obtain ⟨T, hT, hTeq⟩ := exists_isOpen_inter_image_eq_of_isCompact
      (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 4)) hgc hgi (Metric.isOpen_ball (x := β) (ε := r))
    refine ⟨T, hT, ?_, ?_⟩
    · have hmem : g a β ∈ g a '' (Metric.ball β r ∩ Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :=
        ⟨β, ⟨Metric.mem_ball_self hr, hβ.1⟩, rfl⟩
      rw [← hTeq, hgβ] at hmem
      exact hmem.1
    · rw [← hgim, hTeq, hMeq]
      exact image_mono hball
  have hint : h '' (D e \ Dbd e) \ {h (e.centroid ℝ id)} ⊆ interior (Wf e) := by
    rintro y ⟨hyD, hyc⟩
    obtain ⟨Tu, hTu, hyTu, hTuG⟩ := hlocal u hue v hve huv y hyD hyc
    obtain ⟨Tv, hTv, hyTv, hTvG⟩ := hlocal v hve u hue hvu y hyD hyc
    have hyI := hDIp e he u hue v hve huv hyD
    refine mem_interior.mpr ⟨interior (h '' C u ∪ h '' C v) ∩ Tu ∩ Tv, ?_,
      (isOpen_interior.inter hTu).inter hTv, ⟨⟨hyI, hyTu⟩, hyTv⟩⟩
    rintro z ⟨⟨hzI, hzTu⟩, hzTv⟩
    rw [hWe]
    rcases interior_subset hzI with hzu | hzv
    · exact mem_iUnion₂.mpr ⟨u, hue, hTuG ⟨hzTu, hzu⟩⟩
    · exact mem_iUnion₂.mpr ⟨v, hve, hTvG ⟨hzTv, hzv⟩⟩
  have hpair : ∀ a ∈ e, ∀ a' ∈ e, a ≠ a' → Wf e ⊆ h '' C a ∪ h '' C a' ∧
      Wf e ∩ frontier (h '' C a ∪ h '' C a') = h '' Dbd e := by
    intro a hae a' ha'e haa'
    have ha := hvert e he a hae
    have ha' := hvert e he a' ha'e
    have hY₀N : C a ∪ C a' ⊆ N := union_subset (hCN a ha) (hCN a' ha')
    have hsub : Wf e ⊆ h '' C a ∪ h '' C a' := by
      rw [hWe]
      refine iUnion₂_subset fun c hce => ?_
      rcases eq_or_eq_of_mem_of_card_eq_two hc hae ha'e haa' hce with h1 | h1
      · rw [h1]
        rw [h1] at hce
        exact (hGsub e he hc a hce).trans subset_union_left
      · rw [h1]
        rw [h1] at hce
        exact (hGsub e he hc a' hce).trans subset_union_right
    refine ⟨hsub, Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hzW, hzF⟩
      rw [hWe] at hzW
      obtain ⟨c, hce, hzc⟩ := mem_iUnion₂.mp hzW
      have hzD : z ∈ h '' D e := by
        refine hGbd e he hc c hce z hzc fun hzi => hzF.2 ?_
        rcases eq_or_eq_of_mem_of_card_eq_two hc hae ha'e haa' hce with h1 | h1
        · rw [h1] at hzi
          exact interior_mono subset_union_left hzi
        · rw [h1] at hzi
          exact interior_mono subset_union_right hzi
      obtain ⟨x, hxD, rfl⟩ := hzD
      by_contra hxb
      have hxb' : x ∉ Dbd e := fun h' => hxb ⟨x, h', rfl⟩
      exact hzF.2 (hDIp e he a hae a' ha'e haa' ⟨x, ⟨hxD, hxb'⟩, rfl⟩)
    · rintro _ ⟨x, hxb, rfl⟩
      have hxDN : x ∈ D e ∩ frontier N := by
        rw [ht.splitProper e he hc]
        exact hxb
      refine ⟨?_, ?_⟩
      · rw [hWe]
        exact mem_iUnion₂.mpr ⟨a, hae, hDG e he hc a hae ⟨x, hxDN.1, rfl⟩⟩
      · rw [hFeqp e he a hae a' ha'e]
        exact ⟨x, ⟨subset_closure (Or.inl (hDCa e he hc a hae hxDN.1)),
          fun hxint => hxDN.2.2 (interior_mono hY₀N hxint)⟩, rfl⟩
  have hconnV : ∀ a ∈ e, IsConnected (h '' C a \ Wf e) ∧ Wf e ⊆ V a := by
    intro a hae
    have ha := hvert e he a hae
    obtain ⟨hgc, hgi, hgim, -, -, -, -⟩ := hg a ha
    refine ⟨?_, ?_⟩
    · have hWC : Wf e ∩ h '' C a ⊆ g a '' M a e := by
        rintro z ⟨hzW, hzC⟩
        rw [hWe] at hzW
        obtain ⟨c, hce, hzc⟩ := mem_iUnion₂.mp hzW
        by_cases hca : c = a
        · rw [hca] at hzc
          exact hzc
        · have hc' := hvert e he c hce
          have hzD : z ∈ h '' D e := by
            rw [← ht.inter_eq_of_mem_faces hc' ha hca he hce hae,
              hinj.image_inter (hCN c hc') (hCN a ha)]
            exact ⟨hGsub e he hc c hce hzc, hzC⟩
          exact hDG e he hc a hae hzD
      have heq : h '' C a \ Wf e = g a '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 4) \ M a e) := by
        rw [hgi.image_sdiff_subset (hMsubΔ e he hc a hae), hgim]
        apply Subset.antisymm
        · rintro z ⟨hzC, hzW⟩
          refine ⟨hzC, fun hzG => hzW ?_⟩
          rw [hWe]
          exact mem_iUnion₂.mpr ⟨a, hae, hzG⟩
        · rintro z ⟨hzC, hzG⟩
          exact ⟨hzC, fun hzW => hzG (hWC ⟨hzW, hzC⟩)⟩
      rw [heq, hMeq]
      have hsc := starConvex_sdiff_tetraRadialCollar (hBbd e he hc a hae) (hτ1 a)
      have hcM : stdCenter 2 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 4) \ tetraRadialCollar (Bs a e) (τ a) :=
        ⟨openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 2),
          stdCenter_notMem_tetraRadialCollar (hBbd e he hc a hae) (hτ1 a)⟩
      exact ((hsc.isPathConnected hcM).isConnected).image _ (hgc.mono sdiff_subset)
    · rw [hWe]
      refine iUnion₂_subset fun c hce => ?_
      have hc' := hvert e he c hce
      obtain ⟨-, -, -, -, -, hδ', hδg'⟩ := hg c hc'
      rintro _ ⟨w, hw, rfl⟩
      have hwΔ := hMsubΔ e he hc c hce hw
      rw [hMeq] at hw
      obtain ⟨b, hb, hwb⟩ := exists_dist_le_of_mem_tetraRadialCollar (hBbd e he hc c hce) hw
      obtain ⟨hbΔ, hbD⟩ := (hBmem c e b).mp hb
      have hgb : g c b ∈ h '' C a := image_mono (hDCa e he hc a hae) hbD
      refine hεV a ha (Metric.mem_thickening_iff.mpr ⟨g c b, hgb, hδg' w hwΔ b hbΔ ?_⟩)
      linarith [hτδ c b]
  have hdisj : ∀ f ∈ K.faces, f.card = 2 → e ≠ f → Disjoint (Wf e) (Wf f) := by
    intro f hf hfc hef
    have hDD : Disjoint (h '' D e) (h '' D f) := by
      rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter (hDN e he hc) (hDN f hf hfc),
        (ht.splitDisjoint he hc hf hfc hef).inter_eq, image_empty]
    rw [hWe, hWe, disjoint_left]
    intro z hze hzf
    obtain ⟨a, hae, hza⟩ := mem_iUnion₂.mp hze
    obtain ⟨c, hcf, hzc⟩ := mem_iUnion₂.mp hzf
    have ha := hvert e he a hae
    have hc' := hvert f hf c hcf
    by_cases hac : a = c
    · subst hac
      obtain ⟨-, hgi, -, -, -⟩ := hg a ha
      obtain ⟨w, hw, rfl⟩ := hza
      obtain ⟨w', hw', hww'⟩ := hzc
      have hweq : w' = w := hgi (hMsubΔ f hf hfc a hcf hw') (hMsubΔ e he hc a hae hw) hww'
      rw [hweq] at hw'
      rw [hMeq] at hw hw'
      have hBB : Disjoint (Bs a e) (Bs a f) := by
        rw [disjoint_left]
        intro b hbe hbf
        exact disjoint_left.mp hDD ((hBmem a e b).mp hbe).2 ((hBmem a f b).mp hbf).2
      exact disjoint_left.mp (disjoint_tetraRadialCollar (hBbd e he hc a hae)
        (hBbd f hf hfc a hcf) (hτ1 a) (hτ1 a) hBB) hw hw'
    · have hzCa := hGsub e he hc a hae hza
      have hzCc := hGsub f hf hfc c hcf hzc
      have hfr : ∀ p q : E3, p ∈ K.vertices → q ∈ K.vertices → p ≠ q →
          h '' C p ∩ h '' C q ⊆ frontier (h '' C p) := by
        intro p q hp hq hpq
        rw [← hinj.image_inter (hCN p hp) (hCN q hq),
          frontier_image_eq_image_frontier_of_isCompact (hCc p hp) (hcont.mono (hCN p hp))
            (hinj.mono (hCN p hp))]
        exact image_mono (ht.dualCell_inter_subset_frontier hp hq hpq)
      have hzDe := hGbd e he hc a hae z hza fun hzi => (hfr a c ha hc' hac ⟨hzCa, hzCc⟩).2 hzi
      have hzDf := hGbd f hf hfc c hcf z hzc fun hzi =>
        (hfr c a hc' ha (Ne.symm hac) ⟨hzCc, hzCa⟩).2 hzi
      exact disjoint_left.mp hDD hzDe hzDf
  exact ⟨hWcl, hint, hWK, hpair, hconnV, hdisj⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EdgeCollarFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SeparatesOfLocallyEventuallyEq.lean ======
section


open Filter Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem separates_of_locally_eventually_eq {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {M : ℕ → Set X} {L H K : Set X} {p : X}
    (hM : ∀ n, IsClosed (M n)) (hsep : ∀ n, Separates (M n) H K) (hp : ∀ n, p ∈ M n)
    (hH : IsPreconnected H) (hK : IsPreconnected K) (hL : IsClosed L) (hpL : p ∈ L)
    (hloc : ∀ x, x ≠ p → ∃ U ∈ 𝓝 x, ∃ n₀ : ℕ, ∀ n ≥ n₀, M n ∩ U = L ∩ U) :
    Separates L H K := by
  let Z : Set X := closure {p}
  have hpZ : p ∈ Z := subset_closure (mem_singleton p)
  have hZM : ∀ n, Z ⊆ M n := fun n =>
    closure_minimal (singleton_subset_iff.mpr (hp n)) (hM n)
  have hZL : Z ⊆ L := closure_minimal (singleton_subset_iff.mpr hpL) hL
  have hstable : ∀ x ∈ Zᶜ, ∃ U ∈ 𝓝 x, ∃ N : ℕ,
      ∀ n ≥ N, ∀ y ∈ U, (y ∈ M n ↔ y ∈ M N) := by
    intro x hx
    have hxne : x ≠ p := by
      rintro rfl
      exact hx hpZ
    obtain ⟨U, hU, N, hN⟩ := hloc x hxne
    refine ⟨U, hU, N, fun n hn y hy => ?_⟩
    have heq := Set.ext_iff.mp ((hN n hn).trans (hN N le_rfl).symm) y
    simpa only [mem_inter_iff, hy, and_true] using heq
  have hopenPath : ∀ V : Set X, IsOpen V → IsConnected V → IsPathConnected V :=
    fun V hV hVconn => hV.isConnected_iff_isPathConnected.mp hVconn
  obtain ⟨Clim, -, hZlim, hcompact, hseplim⟩ :=
    exists_isClosed_separating_limit_of_locally_eventually_constant
      hopenPath M hM isClosed_closure hZM hstable hH hK hsep
  have hlim : Clim = L := by
    ext x
    by_cases hxZ : x ∈ Z
    · exact iff_of_true (hZlim hxZ) (hZL hxZ)
    · have hxne : x ≠ p := by
        rintro rfl
        exact hxZ hpZ
      obtain ⟨U, hU, N, hN⟩ := hloc x hxne
      obtain ⟨n, hn, hnN⟩ := ((hcompact {x} isCompact_singleton
        (singleton_subset_iff.mpr hxZ)).and (eventually_ge_atTop N)).exists
      have hxU : x ∈ U := mem_of_mem_nhds hU
      have hMlim : x ∈ M n ↔ x ∈ Clim := by
        simpa only [mem_inter_iff, mem_singleton_iff, and_true] using Set.ext_iff.mp hn x
      have hML : x ∈ M n ↔ x ∈ L := by
        simpa only [mem_inter_iff, hxU, and_true] using Set.ext_iff.mp (hN n hnN) x
      exact hMlim.symm.trans hML
  exact hlim ▸ hseplim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SeparatesOfLocallyEventuallyEq.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section32PseudoCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Leaves

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

end Leaves

section Assemblies

open Classical in
theorem moise322_of_moise307 (h307 : Moise307) : Moise322 := by
  intro K N C D Dbd h N' ht u hu v hv huv he W hW hWint hWsub hWfr hWK
  set P' : E3 := h (({u, v} : Finset E3).centroid ℝ id) with hP'
  have hcard : ({u, v} : Finset E3).card = 2 := Finset.card_pair huv
  obtain ⟨Bu, hBuc, hBucon, hBuu, hBuC, hBuD, hBuF⟩ :=
    exists_compact_connected_to_freeFace ht hu he hcard (Finset.mem_insert_self u {v})
  obtain ⟨Bv, hBvc, hBvcon, hBvv, hBvC, hBvD, hBvF⟩ :=
    exists_compact_connected_to_freeFace ht hv he hcard
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  obtain ⟨φ, Pt, Dp, Dpint, J, A, S, T, S'', T'', htw, hZ⟩ :=
    exists_canonicalTower ht hu hv huv he hP' hW hWint hWsub hWfr hWK h307
      (hBuc.isClosed.union hBvc.isClosed) (Disjoint.union_left hBuD hBvD)
  have havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3) := fun i =>
    (hZ i).mono_right (insert_subset_iff.mpr
      ⟨mem_union_left _ hBuu, singleton_subset_iff.mpr (mem_union_right _ hBvv)⟩)
  obtain ⟨hcl₁, hsep₁⟩ := separates_initialSurface ht hu hv huv he hP' htw havoid
  obtain ⟨H, B, Jlo, Jhi, M, hch, -, hMcl, hMsep, hMP, hLcl, hloc⟩ :=
    exists_descentSequence ht hu hv huv he hP' htw havoid hcl₁ hsep₁ moise303 moise286 moise267
      moise314
  have hP'U : P' ∈ annularChain H B P' := by
    change P' ∈ (⋃ i, H i ∪ B i) ∪ {P'}
    exact mem_union_right _ (mem_singleton _)
  have hsing : ∀ y : E3,
      IsPreconnected (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {y}) := by
    intro y
    refine Set.Subsingleton.isPreconnected ?_
    intro a ha b hb
    exact Subtype.ext ((mem_singleton_iff.mp (mem_preimage.mp ha)).trans
      (mem_singleton_iff.mp (mem_preimage.mp hb)).symm)
  have hsepU : Separates
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' annularChain H B P')
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v}) := by
    have : LocallyPathConnectedSpace (interior (h '' C u ∪ h '' C v)) :=
      isOpen_interior.locallyPathConnectedSpace
    refine separates_of_locally_eventually_eq (p := ⟨P', htw.centerMemInterior⟩) hMcl hMsep
      (fun n => hMP n) (hsing (h u)) (hsing (h v)) hLcl hP'U ?_
    rintro ⟨x, hxI⟩ hxp
    have hxP : x ≠ P' := fun hx => hxp (Subtype.ext hx)
    obtain ⟨U, hU, n₀, hn⟩ := hloc x hxI hxP
    refine ⟨((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' U,
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU, n₀, fun n hn' => ?_⟩
    simp only [← preimage_inter, hn n hn']
  obtain ⟨hcell, hlp, hclos, hpairs⟩ :=
    isOpenTopologicalCell_annularChain ht hu hv huv he hP' htw hch hsepU
  have hsph : IsTopologicalSphere 1 (h '' Dbd {u, v}) :=
    isTopologicalSphere_image_splitRim ht he hcard
  have hmid : ({u, v} : Finset E3).centroid ℝ id ∈ D {u, v} ∩ K.space := by
    rw [ht.splitMidpoint he hcard]
    exact mem_singleton _
  have hP'K : P' ∈ h '' K.space := ⟨_, hmid.2, hP'.symm⟩
  have hP'D : P' ∈ h '' D {u, v} := ⟨_, hmid.1, hP'.symm⟩
  have hP'W : P' ∈ W := by
    have hmem : P' ∈ W ∩ h '' K.space := by
      rw [hWK]
      exact mem_singleton _
    exact hmem.1
  have hDbdD : h '' Dbd {u, v} ⊆ h '' D {u, v} := by
    refine image_mono ?_
    rw [← ht.splitProper _ he hcard]
    exact inter_subset_left
  have hDbdfr : h '' Dbd {u, v} ⊆ frontier (h '' C u ∪ h '' C v) := by
    rw [← hWfr]
    exact inter_subset_right
  have hUI : annularChain H B P' ⊆ interior (h '' C u ∪ h '' C v) := by
    change (⋃ i, H i ∪ B i) ∪ {P'} ⊆ _
    refine union_subset (iUnion_subset fun i => union_subset ?_ ?_)
      (singleton_subset_iff.mpr htw.centerMemInterior)
    · exact (hch.halfSubsetTorus i).trans (htw.subsetInterior _)
    · exact (hch.bridgeSubset i).trans (union_subset
        (union_subset (htw.subsetInterior _) (htw.subsetInterior _)) (htw.subsetInterior _))
  have hUW : annularChain H B P' ∪ h '' Dbd {u, v} ⊆ W := by
    refine union_subset ?_ ?_
    · change (⋃ i, H i ∪ B i) ∪ {P'} ⊆ W
      refine union_subset (iUnion_subset fun i => union_subset ?_ ?_)
        (singleton_subset_iff.mpr hP'W)
      · exact (hch.halfSubsetTorus i).trans (htw.subsetW _)
      · exact (hch.bridgeSubset i).trans (union_subset
          (union_subset (htw.subsetW _) (htw.subsetW _)) (htw.subsetW _))
    · rw [← hWfr]
      exact inter_subset_left
  have hEK : (annularChain H B P' ∪ h '' Dbd {u, v}) ∩ h '' K.space = {P'} := by
    refine Subset.antisymm (fun x hx => ?_)
      (singleton_subset_iff.mpr ⟨mem_union_left _ hP'U, hP'K⟩)
    rw [← hWK]
    exact ⟨hUW hx.1, hx.2⟩
  have hE : IsPseudoCell (annularChain H B P' ∪ h '' Dbd {u, v}) (annularChain H B P')
      (h '' Dbd {u, v}) P' :=
    ⟨rfl, hcell, hsph, disjoint_interior_frontier.mono hUI hDbdfr, hclos, hP'U, hlp⟩
  have hdisjE : ∀ Bx : Set E3, Bx ⊆ Bu ∪ Bv → Disjoint Bx (h '' D {u, v}) →
      Disjoint Bx (annularChain H B P' ∪ h '' Dbd {u, v}) := by
    intro Bx hBx hBxD
    have hBxS : ∀ i, Disjoint Bx (φ '' S i) := fun i => ((hZ i).mono_right hBx).symm
    refine disjoint_union_right.mpr ⟨?_, hBxD.mono_right hDbdD⟩
    change Disjoint Bx ((⋃ i, H i ∪ B i) ∪ {P'})
    refine disjoint_union_right.mpr ⟨disjoint_iUnion_right.mpr fun i => ?_,
      disjoint_singleton_right.mpr fun hP => disjoint_left.mp hBxD hP hP'D⟩
    refine disjoint_union_right.mpr ⟨(hBxS _).mono_right (hch.halfSubsetTorus i), ?_⟩
    exact Disjoint.mono_right (hch.bridgeSubset i) (disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hBxS _, hBxS _⟩, hBxS _⟩)
  obtain ⟨U₁, U₂, hU₁, hU₂, hc₁, hc₂, hd, hcover, hpre, hf₁, hf₂, hF₁, hF₂⟩ :=
    exists_twoComponents_of_pseudoCell ht hu hv huv he hP' hWsub hWfr hE rfl hUW hsepU hpairs
      ⟨hBuc, hBucon, hBuu, hBuC, hdisjE Bu subset_union_left hBuD, hBuF⟩
      ⟨hBvc, hBvcon, hBvv, hBvC, hdisjE Bv subset_union_right hBvD, hBvF⟩
  exact ⟨_, _, _, U₁, U₂, hE, rfl, hUW, hsepU, hEK, hU₁, hU₂, hc₁, hc₂, hd, hcover, hpre,
    hf₁, hf₂, hF₁, hF₂⟩

theorem moise321_of_moise307 (h307 : Moise307) : Moise321 := by
  intro K N C D Dbd h N' ht u hu v hv huv he W hW hWint hWsub hWfr hWK
  obtain ⟨Ec, Eint, Ebd, -, -, hpc, hbd, hsub, hsep, hK, -⟩ :=
    moise322_of_moise307 h307 K N C D Dbd h N' ht u hu v hv huv he W hW hWint hWsub
      hWfr hWK
  exact ⟨Ec, Eint, Ebd, hpc, hbd, hsub, hsep, hK⟩

open Classical in
theorem moise323_of_moise307 (h307 : Moise307) : Moise323 := by
  intro K N C D Dbd h N' ht V hV
  obtain ⟨W, hW⟩ := exists_edgeCollarFamily ht V hV
  have hall : ∀ e : Finset E3, ∃ Ec Eint Ebd : Set E3, e ∈ K.faces → e.card = 2 →
      ∃ u v : E3, u ∈ K.vertices ∧ v ∈ K.vertices ∧ u ≠ v ∧ e = {u, v} ∧
        SplitsDualCellsAlong K N C Dbd h (W e) Ec Eint Ebd u v := by
    intro e
    by_cases hedge : e ∈ K.faces ∧ e.card = 2
    · obtain ⟨he, hc⟩ := hedge
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
      have hu : u ∈ K.vertices := K.down_closed he
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v}))
        (Finset.singleton_nonempty u)
      have hv : v ∈ K.vertices := K.down_closed he
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
        (Finset.singleton_nonempty v)
      obtain ⟨hWcl, hWint, hWK, hWpair, -, -⟩ := hW _ he hc
      obtain ⟨hWsub, hWfr⟩ := hWpair u (Finset.mem_insert_self u {v}) v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
      obtain ⟨Ec, Eint, Ebd, hS⟩ :=
        (moise322_of_moise307 h307).exists_splitsDualCellsAlong ht hu hv huv he hWcl
          hWint hWsub hWfr hWK
      exact ⟨Ec, Eint, Ebd, fun _ _ => ⟨u, v, hu, hv, huv, rfl, hS⟩⟩
    · exact ⟨∅, ∅, ∅, fun he hc => absurd ⟨he, hc⟩ hedge⟩
  choose Ec Eint Ebd hE using hall
  obtain ⟨hone, hcover, hedge, hnonedge⟩ := isHandleDecomposition_of_edgeCollars ht hW hE
  have hsub := handlePiece_subset_of_edgeCollars ht hW hE
  refine ⟨Ec, Eint, Ebd, handlePiece K N' Ec h,
    ⟨ht, ?_, ?_, ?_, ?_, ?_, hone, hcover, fun _ _ => rfl, hedge, hnonedge⟩, ?_⟩
  · intro e he hc
    obtain ⟨u, v, -, -, -, rfl, hS⟩ := hE e he hc
    exact hS.1
  · intro e he hc
    obtain ⟨u, v, -, -, -, rfl, hS⟩ := hE e he hc
    exact hS.2.1
  · intro e he hc
    obtain ⟨u, v, hu, hv, huv, rfl, hS⟩ := hE e he hc
    obtain ⟨-, -, -, hWpair, -, -⟩ := hW _ he hc
    obtain ⟨hWsub, hWfr⟩ := hWpair u (Finset.mem_insert_self u {v}) v
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    have hY : h '' C u ∪ h '' C v ⊆ N' := by
      rw [ht.imageEq, ← image_union]
      exact image_mono (union_subset (ht.dualCell_subset hu) (ht.dualCell_subset hv))
    refine Subset.antisymm ?_ ?_
    · intro x hx
      have hxW : x ∈ W {u, v} := hS.2.2.1 hx.1
      have hxY : x ∈ h '' C u ∪ h '' C v := hWsub hxW
      have hxc : x ∈ closure (h '' C u ∪ h '' C v)ᶜ :=
        closure_mono (compl_subset_compl.mpr hY)
          (frontier_eq_closure_inter_closure.subset hx.2).2
      have hxfr : x ∈ frontier (h '' C u ∪ h '' C v) := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hxY, hxc⟩
      rw [hS.2.1, ← hWfr]
      exact ⟨hxW, hxfr⟩
    · intro x hx
      have hxE : x ∈ Ec {u, v} := by
        rw [hS.1.carrierEq]
        exact Or.inr hx
      have hxN' : x ∈ N' := hY (hWsub (hS.2.2.1 hxE))
      have hN'cl : IsClosed N' := by
        rw [ht.imageEq]
        exact (ht.isCompact.image_of_continuousOn ht.continuousOn).isClosed
      refine ⟨hxE, ?_⟩
      rw [frontier, hN'cl.closure_eq]
      refine ⟨hxN', fun hint => ?_⟩
      rw [hS.2.1] at hx
      exact disjoint_left.mp (ht.disjoint_image_rim_interior he hc) hx hint
  · intro e he hc
    obtain ⟨u, v, -, -, -, rfl, hS⟩ := hE e he hc
    exact hS.2.2.2.2.1
  · intro e he hc f hf hfc hef
    obtain ⟨-, -, -, -, -, hdisj⟩ := hW e he hc
    refine (hdisj f hf hfc hef).mono ?_ ?_
    · obtain ⟨u, v, -, -, -, rfl, hS⟩ := hE e he hc
      exact hS.2.2.1
    · obtain ⟨u, v, -, -, -, rfl, hS⟩ := hE f hf hfc
      exact hS.2.2.1
  · intro v hv
    refine (hsub v hv).trans (union_subset (subset_of_mem_nhdsSet (hV v hv))
      (iUnion₂_subset fun e he => ?_))
    obtain ⟨he₁, he₂, he₃⟩ := he
    obtain ⟨-, -, -, -, hVe, -⟩ := hW e he₁ he₂
    exact (hVe v he₃).2

theorem moise324 : Moise324 := by
  intro Ec Eint Ebd P hE δ hδ
  obtain ⟨Bl, Dc, Dcint, hBl, hBδ, hPB, hDc, hDcE, hDcδ, hPDc, hBE, hgp⟩ :=
    exists_generalPosition_ball_pseudoCell hE hδ
  obtain ⟨Δ, Δbd, r, hr, hΔbd, hΔδ, hΔE, DJ, DJint, hDJ, hDJE, hDJbd, hPDJ⟩ :=
    exists_reducedDisk_of_crossesPseudoCell hE hBl hPB hDc hDcE hPDc hBE hgp
      Metric.isOpen_ball hBδ hDcδ
  exact ⟨Δ, Δbd, r, hr, hΔbd, hΔδ, hΔE, DJ, DJint, hDJ, hDJE, hDJbd, hPDJ⟩

theorem moise322 : Moise322 :=
  moise322_of_moise307 moise307

theorem moise321 : Moise321 :=
  moise321_of_moise307 moise307

theorem moise323 : Moise323 :=
  moise323_of_moise307 moise307

end Assemblies

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section32PseudoCell.lean ======
