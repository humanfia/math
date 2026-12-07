-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34TorusInessentialDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionPullback.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceGeneralPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SupportedSurfaceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskTraceDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskSurgery.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCoincidentPush.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskCancellation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceTraceReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostSubdisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCutTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCutDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeSurfaceDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CylindricalCircle
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteSupportedModification
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34RelativeSphereSurgery
import Submission.DG.Topology.PiecewiseLinear.Section34SphereDiskNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34RelativeCoincidentPush
import Submission.DG.Topology.PiecewiseLinear.Section34SurfaceInessentialFilling
import Submission.DG.Topology.PiecewiseLinear.Section34InnermostDisk
import Submission.DG.Topology.PiecewiseLinear.CylinderCut
import Submission.DG.Topology.PiecewiseLinear.CylindricalMeridian
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalMeridianBarrier
import Submission.DG.Topology.PiecewiseLinear.SolidTorusProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TorusInessentialDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLTorus.exists_cylindrical_diagram_of_nonseparating_circle
    {T J : Set E3} (hT : IsPLTorus T) (hJ : IsPLSphere 1 J) (hJT : J ⊆ T)
    (hconn : IsPreconnected (T \ J)) :
    ∃ g : (Fin 3 → ℝ) × ℝ → E3, IsCylindricalDiagram g (stdSimplexBoundary 2) T ∧
      (∀ x ∈ stdSimplexBoundary 2, g (x, 0) = g (x, 1)) ∧
      g '' (stdSimplexBoundary 2 ×ˢ {(3 / 4 : ℝ)}) = J := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hLo := hL.isOrientable_euclidean_three L hLc
  have hβ := hT.bettiOne_le_two
  rw [← hLT] at hβ
  have hχ := hL.eulerChar_eq_two_sub_bettiOne_of_isOrientable L hLc hLo
  have hJL : J ⊆ L.space := hLT ▸ hJT
  have hnonsep : IsPreconnected (L.space \ J) := hLT ▸ hconn
  have hU : L.space ∈ 𝓝ˢ[L.space] J :=
    mem_nhdsSetWithin.mpr ⟨univ, isOpen_univ, subset_univ _, inter_subset_right⟩
  obtain ⟨R, hRfin, hR, -, hRc, hRχ, W, ρ, -, -, -, -, hρ, hzero, -, -, hRbd,
      hWR, hcover, hGm, hGp, hdis⟩ :=
    hL.exists_connected_annulus_complement L hLo hJ hJL hnonsep hU
  let _ : Finite R.faces := hRfin.to_subtype
  have hRbd' := hRbd.trans (show ρ '' (J ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (J ×ˢ {(-1 : ℝ)}) ∪ ρ '' (J ×ˢ {(1 : ℝ)}) by
    rw [← singleton_union, prod_union, image_union])
  have hRχ0 : eulerChar R = 0 := by
    have hle := hR.eulerChar_nonpos_of_boundary_eq_union R hRc hGm hGp hdis hRbd'
    omega
  obtain ⟨h, hh, hh0, hh1⟩ :=
    hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero R hRc hRχ0 hGm hGp hdis hRbd'
  obtain ⟨g, hg, -, hgJ⟩ :=
    exists_isCylindricalDiagram_of_annulus_bicollar hh hh0 hh1 hJ.isPolyhedron hρ hzero hWR
  have hRW : R.space ∪ W = T := by rw [union_comm, hcover, hLT]
  obtain ⟨g', hg', hends, heq⟩ := hg.exists_eq_ends_of_isOrientable L
    hL.isCombinatorialManifoldWithBoundary hLo (hRW.trans hLT.symm).subset
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨g', hRW ▸ hg', hends, ?_⟩
  rw [image_congr (s := stdSimplexBoundary 2 ×ˢ ({3 / 4} : Set ℝ)) fun z hz => heq z ⟨hz.1, by
    rw [mem_singleton_iff.mp hz.2]
    norm_num⟩, hgJ]

theorem IsPLTorus.not_nullhomotopic_inclusion_of_nonseparating_circle
    {T J : Set E3} (hT : IsPLTorus T) (hJ : IsPLSphere 1 J) (hJT : J ⊆ T)
    (hconn : IsPreconnected (T \ J)) :
    ¬ (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)).Nullhomotopic := by
  obtain ⟨g, hg, hends, hgJ⟩ :=
    hT.exists_cylindrical_diagram_of_nonseparating_circle hJ hJT hconn
  have ht : (3 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hBpoly : IsPolyhedron (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  have hB : IsPLSphere 1 (stdSimplexBoundary 2) := ⟨id, hBpoly.isPLHomeomorphOn_id⟩
  have hmem : ∀ x ∈ stdSimplexBoundary 2, g (x, (3 / 4 : ℝ)) ∈ J :=
    fun x hx => hgJ ▸ ⟨(x, 3 / 4), ⟨hx, rfl⟩, rfl⟩
  let p : C(stdSimplexBoundary 2, J) :=
    ⟨fun x => ⟨g (x, 3 / 4), hmem x x.2⟩,
      (hg.isPiecewiseAffineOn.continuousOn.comp_continuous
        (continuous_subtype_val.prodMk continuous_const)
        (fun x => ⟨x.2, ht⟩)).subtype_mk _⟩
  intro hnull
  exact hg.not_nullhomotopic_slice hB hends ht (hnull.comp_left p)

theorem IsPLTorus.exists_isPLHomeomorphOn_disk_of_nullhomotopic_inclusion
    {T J : Set E3} (hT : IsPLTorus T) (hJ : IsPLSphere 1 J) (hJT : J ⊆ T)
    (hnull : (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)).Nullhomotopic) :
    ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ T ∧
        J = r '' stdSimplexBoundary 2 := by
  exact hT.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hJ hJT
    (fun hconn => hT.not_nullhomotopic_inclusion_of_nonseparating_circle hJ hJT hconn hnull)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TorusInessentialDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionPullback.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_pullback_disk_of_not_bounding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : E → E} (hΦ : IsPLHomeomorphOn Φ univ univ)
    {K U Q : Set E} {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q) (hQU : Q ⊆ Φ '' U)
    (htrace : Q ∩ Φ '' K = q '' stdSimplexBoundary 2)
    (hnot : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ Φ '' K ∧
        r '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ K = r '' stdSimplexBoundary 2 ∧
      (¬ ∃ (A : Set E) (a : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn a (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧ A ⊆ K ∧
          a '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2) ∧
      Φ '' D = Q ∧ ∀ x, Φ (r x) = q x := by
  let ψ := Function.invFunOn Φ univ
  have hleft : Function.LeftInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.1 (mem_univ x)
  have hright : Function.RightInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.2 (mem_univ x)
  have hψ : IsPLHomeomorphOn ψ univ univ := hΦ.symm
  have hψi : Function.Injective ψ :=
    fun x y hxy => hψ.bijOn.injOn (mem_univ x) (mem_univ y) hxy
  have hback (S : Set E) : ψ '' (Φ '' S) = S := by
    rw [image_image, show (fun x => ψ (Φ x)) = id from funext hleft, image_id]
  have hforward (S : Set E) : Φ '' (ψ '' S) = S := by
    rw [image_image, show (fun x => Φ (ψ x)) = id from funext hright, image_id]
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  have hr : IsPLHomeomorphOn (ψ ∘ q) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (ψ '' Q) :=
    hq.trans (hψ.restrict hQ.isPolyhedron (subset_univ _))
  have hsupport : ψ '' Q ⊆ U := by
    exact (image_mono hQU).trans (hback U).subset
  have hmeet : (ψ '' Q) ∩ K = (ψ ∘ q) '' stdSimplexBoundary 2 := by
    calc
      (ψ '' Q) ∩ K = (ψ '' Q) ∩ ψ '' (Φ '' K) := by rw [hback]
      _ = ψ '' (Q ∩ Φ '' K) := (image_inter hψi).symm
      _ = ψ '' (q '' stdSimplexBoundary 2) := by rw [htrace]
      _ = (ψ ∘ q) '' stdSimplexBoundary 2 := (image_comp ψ q _).symm
  refine ⟨ψ '' Q, ψ ∘ q, hr, hsupport, hmeet, ?_, hforward Q, fun x => hright (q x)⟩
  rintro ⟨A, a, ha, hAK, hab⟩
  have hA : IsPLBall 2 A := ⟨a, ha⟩
  refine hnot ⟨Φ '' A, Φ ∘ a, ha.trans (hΦ.restrict hA.isPolyhedron (subset_univ _)),
    image_mono hAK, ?_⟩
  rw [image_comp, hab, image_comp, hforward]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskMotionPullback.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceGeneralPosition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.exists_relative_general_position_circles
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifold 2 K) (hL : IsCombinatorialManifold 2 L)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hKΩ : K.space ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (n : ℕ) (J : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Ωᶜ ∧
      (∀ x, dist (H x) x < ε) ∧ N.faces.Finite ∧ IsCombinatorialManifold 2 N ∧
      N.space = H '' K.space ∧ N.space ⊆ Ω ∧
      (∀ x ∈ N.space ∩ L.space, HasPLCrossingAt N.space L.space x) ∧
      (∀ i, IsPLSphere 1 (J i)) ∧ (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      N.space ∩ L.space = ⋃ i, J i := by
  classical
  obtain ⟨a, h, -, hh, hclose, hfix, hspace, htrans⟩ :=
    exists_small_homeomorph_transverse_affineImage K L hΩ hKΩ hε
  let H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := h
      invFun := Function.invFunOn h univ
      left_inv := fun x => hh.bijOn.invOn_invFunOn.1 (mem_univ x)
      right_inv := fun x => hh.bijOn.invOn_invFunOn.2 (mem_univ x)
      continuous_toFun := continuousOn_univ.mp hh.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hh.isPiecewiseAffineOn_invFunOn.continuousOn }
  let N := affineImage K (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) a)
  have hNfin : N.faces.Finite := affineImage_faces_finite K _
  let _ : Finite N.faces := hNfin.to_subtype
  have hN : IsCombinatorialManifold 2 N :=
    hK.of_isPLHomeomorphOn (isPLHomeomorphOn_affineImage K _)
  have hNΩ : N.space ⊆ Ω := by
    rw [hspace]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have heq : h x = x := hh.bijOn.injOn (mem_univ (h x)) (mem_univ x) (hfix hn)
    exact hn (heq.symm ▸ hKΩ hx)
  obtain ⟨hcross, ι, hι, C, hC, hdis, hcover⟩ :=
    exists_isPLSphere_cover_inter_of_transverse_faces (by simp) N L hN hL htrans
  let _ : Finite ι := hι
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨H, N, n, fun i => C (e.symm i), hh, hfix, hclose, hNfin, hN,
    hspace, hNΩ, hcross, fun i => hC (e.symm i), ?_, ?_⟩
  · intro i j hij
    exact hdis (fun heq => hij (e.symm.injective heq))
  · rw [hcover]
    exact e.symm.surjective.iUnion_comp C |>.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceGeneralPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SupportedSurfaceTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.supported_image_preserving_carrier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S K N : Geometry.SimplicialComplex ℝ E)
    [Finite S.faces] [Finite K.faces] [Finite N.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hKS : K.space ⊆ interior S.space) (hgen : CarriesFundamentalGroupOnto K.space S.space)
    {Φ : E → E} (hΦ : IsPLHomeomorphOn Φ univ univ)
    (hfix : EqOn Φ id (interior S.space)ᶜ) (hNspace : N.space = Φ '' K.space) :
    IsCombinatorialManifold 2 N ∧ IsConnected N.space ∧ IsCompact N.space ∧
      N.space ⊆ interior S.space ∧ CarriesFundamentalGroupOnto N.space S.space ∧
      Φ '' S.space = S.space ∧ Φ '' interior S.space = interior S.space := by
  let H : E ≃ₜ E :=
    { toFun := Φ
      invFun := Function.invFunOn Φ univ
      left_inv := fun x => hΦ.bijOn.invOn_invFunOn.1 (mem_univ x)
      right_inv := fun x => hΦ.bijOn.invOn_invFunOn.2 (mem_univ x)
      continuous_toFun := continuousOn_univ.mp hΦ.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hΦ.isPiecewiseAffineOn_invFunOn.continuousOn }
  have hHS : Φ '' S.space = S.space :=
    image_eq_of_homeomorph_eqOn_compl_of_subset H hfix interior_subset
  have hHint : Φ '' interior S.space = interior S.space :=
    (H.image_interior S.space).trans (congrArg interior hHS)
  have hKN : IsPLHomeomorphOn Φ K.space N.space := by
    rw [hNspace]
    exact hΦ.restrict (isPolyhedron_space K) (subset_univ K.space)
  have hNconn : IsConnected N.space := by
    rw [hNspace]
    exact hconn.image H H.continuous.continuousOn
  have hNint : N.space ⊆ interior S.space := by
    rw [hNspace, ← hHint]
    exact image_mono hKS
  have hNgen := hgen.image_of_compact (isPolyhedron_space S).isCompact
    H.continuous.continuousOn H.injective.injOn
  change CarriesFundamentalGroupOnto (Φ '' K.space) (Φ '' S.space) at hNgen
  rw [hHS, ← hNspace] at hNgen
  exact ⟨hK.of_isPLHomeomorphOn hKN, hNconn, (isPolyhedron_space N).isCompact,
    hNint, hNgen, hHS, hHint⟩

theorem IsCombinatorialManifold.exists_supported_image_preserving_carrier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S K : Geometry.SimplicialComplex ℝ E) [Finite S.faces] [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hKS : K.space ⊆ interior S.space) (hgen : CarriesFundamentalGroupOnto K.space S.space)
    {Φ : E → E} (hΦ : IsPLHomeomorphOn Φ univ univ)
    (hfix : EqOn Φ id (interior S.space)ᶜ) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧ N.space = Φ '' K.space ∧
      IsCombinatorialManifold 2 N ∧ IsConnected N.space ∧ IsCompact N.space ∧
      N.space ⊆ interior S.space ∧ CarriesFundamentalGroupOnto N.space S.space ∧
      Φ '' S.space = S.space ∧ Φ '' interior S.space = interior S.space := by
  have hΦK := hΦ.isPiecewiseAffineOn.mono_of_isPolyhedron
    (isPolyhedron_space K) (subset_univ K.space)
  obtain ⟨N, hNfin, hNspace, -⟩ := exists_isPLHomeomorphOn_image K hΦK
    (hΦ.bijOn.injOn.mono (subset_univ K.space))
  let _ : Finite N.faces := hNfin.to_subtype
  exact ⟨N, hNfin, hNspace,
    hK.supported_image_preserving_carrier S K N hconn hKS hgen hΦ hfix hNspace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SupportedSurfaceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskTraceDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_strict_trace_subfamily_after_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {ι : Type*} [Finite ι] {D : Set E} {J : ι → Set E}
    (i : ι) {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hbd : r '' stdSimplexBoundary 2 = J i) (hDK : D ⊆ K.space)
    (hJ : ∀ j, IsPLSphere 1 (J j)) (hJK : ∀ j, J j ⊆ K.space)
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) :
    ∃ I : Set ι, Nat.card I < Nat.card ι ∧
      ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 ∧
      (∀ j : I, Disjoint D (J j.1)) ∧ IsClosed ((⋃ j, J j) \ D) := by
  have hiD : J i ⊆ D := by
    rw [← hbd, ← hr.image_eq]
    exact image_mono fun _ hx => hx.1
  let I : Set ι := {j | Disjoint D (J j)}
  have hi : i ∉ I := by
    intro hi
    obtain ⟨x, hx⟩ := (hJ i).nonempty
    exact disjoint_left.mp hi (hiD hx) hx
  have hcard : Nat.card I < Nat.card ι := Set.ncard_lt_card (fun h => hi (h ▸ mem_univ i))
  have htrace : ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 := by
    ext x
    constructor
    · rintro ⟨hx, hxD⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      have hji : j ≠ i := fun hji => hxD (hiD (hji ▸ hxj))
      have hjbd : Disjoint (J j) (r '' stdSimplexBoundary 2) := hbd.symm ▸ hdis hji
      rcases hK.subset_or_disjoint_disk K hr hDK (hJ j).isConnected.isPreconnected
        (hJK j) hjbd with hsub | hsep
      · exact (hxD (hsub hxj)).elim
      · exact mem_iUnion.mpr ⟨⟨j, hsep⟩, hxj⟩
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨j.1, hxj⟩, fun hxD => disjoint_left.mp j.2 hxD hxj⟩
  refine ⟨I, hcard, htrace, fun j => j.2, ?_⟩
  rw [htrace]
  exact isClosed_iUnion_of_finite fun j => (hJ j.1).isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskTraceDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskSurgery.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_relative_surface_disk_surgery
    {C U : Set (EuclideanSpace ℝ (Fin 3))} (hball : IsPLBall 3 C)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hD : IsPLBall 2 (K.space ∩ C))
    (hDC : K.space ∩ C ⊆ frontier C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn φ univ univ ∧ EqOn φ id Uᶜ ∧
      EqOn φ id (closure (K.space \ C)) ∧
      φ '' K.space = closure (K.space \ C) ∪ closure (frontier C \ K.space) := by
  have hC := hasPushProperty_of_isSimplyEmbedded_frontier hball
    hball.isPLSphere_frontier.isSimplyEmbedded
  let D := K.space ∩ C
  let A := closure (K.space \ D)
  have hDS : D ⊆ K.space := inter_subset_left
  have hA : IsPolyhedron A := (isPolyhedron_space K).closure_sdiff hD.isPolyhedron
  obtain ⟨f, hf⟩ := hD
  have hJ : D ∩ A = f '' stdSimplexBoundary 2 :=
    hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hf hDS
  have hAS : A ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hCA : C ∩ A ⊆ f '' stdSimplexBoundary 2 := by
    rintro x ⟨hxC, hxA⟩
    rw [← hJ]
    exact ⟨⟨hAS hxA, hxC⟩, hxA⟩
  have hdense : A ⊆ closure (A \ C) := by
    apply closure_mono
    rintro x ⟨hxS, hxD⟩
    exact ⟨subset_closure ⟨hxS, hxD⟩, fun hxC => hxD ⟨hxS, hxC⟩⟩
  obtain ⟨h, hh, -, hfixA, hfixU, himage⟩ :=
    (hC.2 D ⟨f, hf⟩ hDC).exists_homeomorph_fixed_on_of_inter_subset hf hA hCA hdense hU hCU
  have hcover : D ∪ A = K.space := by
    apply Subset.antisymm (union_subset hDS hAS)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  have hAeq : A = closure (K.space \ C) := by
    apply congrArg closure
    ext x
    simp only [D, mem_sdiff, mem_inter_iff]
    tauto
  have hside : closure (frontier C \ D) = closure (frontier C \ K.space) := by
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      exact ⟨hxC, fun hxS => hxD ⟨hxS, hC.1.isPolyhedron.isClosed.frontier_subset hxC⟩⟩
    · rintro ⟨hxC, hxS⟩
      exact ⟨hxC, fun hxD => hxS hxD.1⟩
  rw [hAeq] at hfixA
  rw [hcover, hside, hAeq, union_comm] at himage
  exact ⟨h, hh, hfixU, hfixA, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskSurgery.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.exists_disk_chart_around_disk
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ ∧ Γ ⊆ K.space ∧
      D ⊆ r '' openSimplex (stdVertices 1) ∧
      p ∈ Γ \ r '' stdSimplexBoundary 2 ∧ p ∉ D ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ y ∈ K.space := by
  classical
  obtain ⟨R, A, L, φ, ψ, hR, hRfin, hAR, hAfin, hAD, hLfin, hL, hIso, -⟩ :=
    exists_isSubdivision_subcomplex_isGlueIso_planar K hD hDK
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let N := PiecewiseLinear.derivedNeighborhood R A
  have hRM := hK.isCombinatorialManifoldWithBoundary.of_isSubdivision hR
  have hNball : IsPLBall 2 N.space :=
    hRM.isPLBall_derivedNeighborhood_of_isGlueIso_planar_subcomplex_in_surface hAR hL hIso
  have hNK : N.space ⊆ K.space :=
    (derivedNeighborhood_space_subset R A).trans hR.space_eq.subset
  have hnhds : ∀ x ∈ D, N.space ∈ 𝓝[K.space] x := by
    intro x hx
    have h := derivedNeighborhood_mem_nhdsWithin hAR (hAD.symm ▸ hx)
    rwa [hR.space_eq] at h
  obtain ⟨r, hr⟩ := hNball
  have hDint : D ⊆ r '' openSimplex (stdVertices 1) := by
    rw [hr.image_openSimplex_stdVertices]
    intro x hx
    refine ⟨mem_of_mem_nhdsWithin (hDK hx) (hnhds x hx), ?_⟩
    intro hxbd
    have hbd := hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK
    have hxcl := (hbd.superset hxbd).2
    obtain ⟨O, hO, hxO, hON⟩ := mem_nhdsWithin.mp (hnhds x hx)
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff_nhds.mp hxcl O (hO.mem_nhds hxO)
    exact hy.2 (hON ⟨hyO, hy.1⟩)
  obtain ⟨p, hpN, hpD⟩ :=
    hr.exists_interior_point_outside_closed_disk_subset hD.isPolyhedron.isClosed hDint
  refine ⟨N.space, r, p, hr, hNK, hDint, hpN, hpD, ?_⟩
  intro x hx
  obtain ⟨O, hO, hxO, hON⟩ := mem_nhdsWithin.mp (hnhds x hx)
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact ⟨fun hyN => hNK hyN, fun hyK => hON ⟨hy, hyK⟩⟩

theorem IsCombinatorialManifold.exists_disk_neighborhood_of_disk_subset
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {D Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) M ∧ M ⊆ K.space ∩ Ω ∧
      D ⊆ r '' openSimplex (stdVertices 1) ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ K.space := by
  obtain ⟨Γ, q, p, hq, hΓK, hDΓ, hpΓ, hpD, hag⟩ :=
    hK.exists_disk_chart_around_disk K hD hDK
  have hpc := hq.isPseudoCell_of_mem_interior hpΓ
  have hDE : D ⊆ (Γ \ q '' stdSimplexBoundary 2) \ {p} := by
    intro x hx
    exact ⟨hq.image_openSimplex_stdVertices ▸ hDΓ hx, fun hxp => hpD (hxp ▸ hx)⟩
  obtain ⟨M, r, hr, hMΓ, hMΩ, hDM, hMgerm⟩ := hpc.exists_disk_neighborhood hD hDE hΩ hDΩ
  refine ⟨M, r, hr, fun x hx => ⟨hΓK (hMΓ hx).1.1, hMΩ hx⟩, hDM, ?_⟩
  intro x hx
  filter_upwards [hMgerm x hx, hag x hx] with y h₁ h₂
  exact h₁.trans h₂

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCoincidentPush.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.exists_relative_push_of_coincident_disk_of_pseudo_cell
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    {S₂ D T Ω E Eint Ebd : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (h₁ : IsCombinatorialManifold 2 K)
    (hpc : IsPseudoCell E Eint Ebd p) (hD : IsPLBall 2 D)
    (hD₁ : D ⊆ K.space) (hDE : D ⊆ Eint \ {p}) (hE₂ : E ⊆ S₂)
    (hEg : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ S₂)
    (hT : IsClosed T) (hDT : Disjoint D T)
    (htrace : K.space ∩ S₂ ⊆ D ∪ T) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Ωᶜ ∧ EqOn Φ id T ∧
      Φ '' K.space ⊆ K.space ∪ Ω ∧ Φ '' K.space ∩ S₂ = (K.space \ D) ∩ S₂ := by
  obtain ⟨Γ, r, -, hr, hΓ₁, hDΓ, -, -, hΓg⟩ := h₁.exists_disk_chart_around_disk K hD hD₁
  let W := (Ω ∩ {x | ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ y ∈ K.space}) ∩
    {x | ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ S₂}
  have hW : IsOpen W := (hΩ.inter isOpen_setOfPred_eventually_nhds).inter
    isOpen_setOfPred_eventually_nhds
  have hDW : D ⊆ W := fun x hx => ⟨⟨hDΩ hx, hΓg x hx⟩, hEg x hx⟩
  have hWΩ : W ⊆ Ω := fun _ hx => hx.1.1
  have hΓE : Γ ∩ E ⊆ D ∪ T := fun _ hx => htrace ⟨hΓ₁ hx.1, hE₂ hx.2⟩
  obtain ⟨Φ, hΦ, hfix, hfixT, -, -, hlocal⟩ :=
    hpc.exists_relative_push_of_coincident_patch_neighborhood hr hD hDΓ hDE hT hDT
      hΓE hW hDW
  have hmap : MapsTo Φ W W := by
    intro y hy
    by_contra hn
    have hyy := hΦ.bijOn.injOn (mem_univ y) (mem_univ (Φ y)) (hfix hn).symm
    exact hn (hyy ▸ hy)
  refine ⟨Φ, hΦ, hfix.mono (compl_subset_compl.mpr hWΩ), hfixT, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxW : x ∈ W
    · exact Or.inr (hWΩ (hmap hxW))
    · rw [hfix hxW]
      exact Or.inl hx
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hy₂⟩
      by_cases hyW : y ∈ W
      · have hyΓ := hyW.1.2.self_of_nhds.mpr hy
        have hΦyW := hmap hyW
        have hyE := hΦyW.2.self_of_nhds.mpr hy₂
        have hrem := hlocal.subset ⟨⟨y, hyΓ, rfl⟩, hyE⟩
        exact ⟨⟨hΓ₁ hrem.1.1, hrem.1.2⟩, hy₂⟩
      · rw [hfix hyW] at hy₂ ⊢
        exact ⟨⟨hy, fun hyD => hyW (hDW hyD)⟩, hy₂⟩
    · rintro ⟨⟨hx₁, hxD⟩, hx₂⟩
      by_cases hxW : x ∈ W
      · have hxΓ := hxW.1.2.self_of_nhds.mpr hx₁
        have hxE := hxW.2.self_of_nhds.mpr hx₂
        obtain ⟨⟨y, hyΓ, hyx⟩, -⟩ := hlocal.superset ⟨⟨hxΓ, hxD⟩, hxE⟩
        exact ⟨⟨y, hΓ₁ hyΓ, hyx⟩, hx₂⟩
      · exact ⟨⟨x, hx₁, hfix hxW⟩, hx₂⟩

theorem IsCombinatorialManifold.exists_relative_push_of_coincident_disk
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces] {D T Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L) (hD : IsPLBall 2 D)
    (hD₁ : D ⊆ K.space) (hD₂ : D ⊆ L.space) (hT : IsClosed T) (hDT : Disjoint D T)
    (htrace : K.space ∩ L.space ⊆ D ∪ T) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Ωᶜ ∧ EqOn Φ id T ∧
      Φ '' K.space ⊆ K.space ∪ Ω ∧ Φ '' K.space ∩ L.space = (K.space \ D) ∩ L.space := by
  obtain ⟨E, s, p, hs, hE₂, hDE, hpE, hpD, hEg⟩ :=
    h₂.exists_disk_chart_around_disk L hD hD₂
  have hpc := hs.isPseudoCell_of_mem_interior hpE
  have hDE' : D ⊆ (E \ s '' stdSimplexBoundary 2) \ {p} := by
    intro x hx
    exact ⟨hs.image_openSimplex_stdVertices ▸ hDE hx, fun hxp => hpD (hxp ▸ hx)⟩
  exact h₁.exists_relative_push_of_coincident_disk_of_pseudo_cell K hpc hD hD₁ hDE' hE₂ hEg
    hT hDT htrace hΩ hDΩ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCoincidentPush.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_relative_surface_disk_cancellation
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Ωᶜ ∧
      EqOn Φ id ((K.space \ C) ∩ L.space) ∧ Φ '' K.space ∩ L.space = (K.space \ C) ∩ L.space := by
  let D := K.space ∩ C
  let A := closure (K.space \ C)
  let F := closure (frontier C \ K.space)
  have hclosedC := hC.isPolyhedron.isClosed
  have hAS : A ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hFC : F ⊆ C := closure_minimal
    (sdiff_subset.trans hclosedC.frontier_subset) hclosedC
  have hAde : A = closure (K.space \ D) := by
    dsimp only [A]
    apply congrArg closure
    ext x
    simp only [D, mem_sdiff, mem_inter_iff]
    tauto
  have hFde : F = closure (frontier C \ D) := by
    dsimp only [F]
    apply congrArg closure
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun hxD => hx.2 hxD.1⟩
    · exact fun hx => ⟨hx.1, fun hxS => hx.2 ⟨hxS, hclosedC.frontier_subset hx.1⟩⟩
  have hF : IsPLBall 2 F := hFde ▸ hC.isPLSphere_frontier.isPLBall_closure_sdiff hD hDC
  obtain ⟨r, hr⟩ := hD
  have hACF : A ∩ C ⊆ F := by
    intro x hx
    have hxJ : x ∈ r '' stdSimplexBoundary 2 :=
      (h₁.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr inter_subset_left).subset
        ⟨⟨hAS hx.1, hx.2⟩, hAde ▸ hx.1⟩
    have hxF := (hC.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
      hr hDC).superset hxJ
    exact hFde.symm ▸ hxF.2
  have hFR : Disjoint F ((K.space \ C) ∩ L.space) :=
    disjoint_left.mpr fun _ hxF hxR => hxR.1.2 (hFC hxF)
  obtain ⟨φ, hφ, hfix, hfixA, himage⟩ :=
    hC.exists_relative_surface_disk_surgery K h₁ ⟨r, hr⟩ hDC hΩ hCΩ
  have hφK := hφ.restrict (isPolyhedron_space K) (subset_univ _)
  have hpoly := (isPolyhedron_space K).image_of_isPiecewiseAffineOn
    hφK.isPiecewiseAffineOn hφK.bijOn.injOn
  obtain ⟨N, hNfin, hNspace⟩ := hpoly.exists_simplicialComplex
  let _ : Finite N.faces := hNfin.to_subtype
  have hφKN : IsPLHomeomorphOn φ K.space N.space := hNspace.symm ▸ hφK
  have hnew := h₁.of_isPLHomeomorphOn hφKN
  have hFnew : F ⊆ φ '' K.space := himage.symm ▸ subset_union_right
  have htrace : (φ '' K.space) ∩ L.space ⊆ F ∪ ((K.space \ C) ∩ L.space) := by
    rw [himage]
    rintro x ⟨hxA | hxF, hx₂⟩
    · by_cases hxC : x ∈ C
      · exact Or.inl (hACF ⟨hxA, hxC⟩)
      · exact Or.inr ⟨⟨hAS hxA, hxC⟩, hx₂⟩
    · exact Or.inl hxF
  obtain ⟨ψ, hψ, hψfix, hψrest, -, hψtrace⟩ :=
    hnew.exists_relative_push_of_coincident_disk N L h₂ hF (hNspace.symm ▸ hFnew)
      hcap hrest hFR (by rwa [hNspace]) hΩ (hFC.trans hCΩ)
  rw [hNspace] at hψtrace
  refine ⟨ψ ∘ φ, hφ.trans hψ, ?_, ?_, ?_⟩
  · intro x hx
    change ψ (φ x) = x
    rw [hfix hx]
    exact hψfix hx
  · intro x hx
    change ψ (φ x) = x
    rw [hfixA (subset_closure hx.1)]
    exact hψrest hx
  · rw [image_comp, hψtrace, himage]
    ext x
    constructor
    · rintro ⟨⟨hxA | hxF, hxnotF⟩, hx₂⟩
      · exact ⟨⟨hAS hxA, fun hxC => hxnotF (hACF ⟨hxA, hxC⟩)⟩, hx₂⟩
      · exact (hxnotF hxF).elim
    · rintro ⟨⟨hxS, hxC⟩, hx₂⟩
      exact ⟨⟨Or.inl (subset_closure ⟨hxS, hxC⟩), fun hxF => hxC (hFC hxF)⟩, hx₂⟩

theorem IsPLBall.exists_relative_surface_disk_cancellation_fixed_near_trace
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3)))
      (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ C ⊆ O ∧ closure O ⊆ Ω ∧
      Disjoint (closure O) ((K.space \ C) ∩ L.space) ∧
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id Oᶜ ∧
      (∀ x ∈ (K.space \ C) ∩ L.space, Φ =ᶠ[𝓝 x] id) ∧
      Φ '' K.space ∩ L.space = (K.space \ C) ∩ L.space := by
  have hCV : C ⊆ Ω \ ((K.space \ C) ∩ L.space) :=
    fun _ hx => ⟨hCΩ hx, fun hxR => hxR.1.2 hx⟩
  obtain ⟨O, hO, hCO, hOV⟩ := hC.isPolyhedron.isCompact.exists_isOpen_closure_subset
    ((hΩ.sdiff hrest).mem_nhdsSet.mpr hCV)
  obtain ⟨Φ, hΦ, hfix, -, htrace⟩ := hC.exists_relative_surface_disk_cancellation
    K L h₁ h₂ hD hDC hcap hrest hO hCO
  have hdis : Disjoint (closure O) ((K.space \ C) ∩ L.space) :=
    disjoint_left.mpr fun _ hx hxR => (hOV hx).2 hxR
  refine ⟨O, Φ, hO, hCO, hOV.trans sdiff_subset, hdis, hΦ, hfix, ?_, htrace⟩
  intro x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
    (disjoint_right.mp hdis hx)] with y hy
  exact hfix (fun hyO => hy (subset_closure hyO))

theorem IsPLBall.exists_relative_second_surface_disk_cancellation
    {C Ω : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsPLBall 3 C)
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (h₁ : IsCombinatorialManifold 2 K) (h₂ : IsCombinatorialManifold 2 L)
    (hD : IsPLBall 2 (K.space ∩ C)) (hDC : K.space ∩ C ⊆ frontier C)
    (hcap : closure (frontier C \ K.space) ⊆ L.space)
    (hrest : IsClosed ((K.space \ C) ∩ L.space)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3)))
      (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ C ⊆ O ∧ closure O ⊆ Ω ∧
      Disjoint (closure O) ((K.space \ C) ∩ L.space) ∧
      IsPLHomeomorphOn ψ univ univ ∧ EqOn ψ id Oᶜ ∧
      (∀ x ∈ (K.space \ C) ∩ L.space, ψ =ᶠ[𝓝 x] id) ∧
      K.space ∩ ψ '' L.space = (K.space \ C) ∩ L.space := by
  obtain ⟨O, Φ, hO, hCO, hOΩ, hdis, hΦ, hfix, hgerm, htrace⟩ :=
    hC.exists_relative_surface_disk_cancellation_fixed_near_trace
      K L h₁ h₂ hD hDC hcap hrest hΩ hCΩ
  let ψ := Function.invFunOn Φ univ
  have hleft : Function.LeftInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.1 (mem_univ x)
  have hright : Function.RightInverse ψ Φ := fun x => hΦ.bijOn.invOn_invFunOn.2 (mem_univ x)
  have hfix' {x : EuclideanSpace ℝ (Fin 3)} (hx : Φ x = x) : ψ x = x := by
    exact (congrArg ψ hx.symm).trans (hleft x)
  refine ⟨O, ψ, hO, hCO, hOΩ, hdis, hΦ.symm, fun _ hx => hfix' (hfix hx), ?_, ?_⟩
  · intro x hx
    exact (hgerm x hx).mono fun _ hy => hfix' hy
  · ext x
    constructor
    · rintro ⟨hx₁, y, hy₂, hyx⟩
      have hx₂ : Φ x ∈ L.space := by rw [← hyx, hright]; exact hy₂
      have hxR := htrace.subset ⟨⟨x, hx₁, rfl⟩, hx₂⟩
      have heq : Φ x = x := hΦ.bijOn.injOn (mem_univ (Φ x)) (mem_univ x)
        ((hgerm (Φ x) hxR).self_of_nhds)
      exact heq ▸ hxR
    · intro hx
      exact ⟨hx.1.1, x, hx.2, hfix' (hgerm x hx).self_of_nhds⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceDiskCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceTraceReduction.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_strict_surface_trace_reduction_of_inessential_disk
    (S K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite S.faces] [Finite K.faces] [Finite L.faces]
    (hS : IsCombinatorialManifoldWithBoundary 3 S) (hsolid : IsTopologicalSolidTorus S.space)
    (hK : IsCombinatorialManifold 2 K) (hL : IsCombinatorialManifold 2 L)
    (hconn : IsConnected K.space) (hKS : K.space ⊆ interior S.space)
    (hgen : CarriesFundamentalGroupOnto K.space S.space)
    {ι : Type*} [Finite ι] {J : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ j, IsPLSphere 1 (J j)) (hdis : Pairwise fun j k => Disjoint (J j) (J k))
    (htrace : K.space ∩ L.space = ⋃ j, J j) (i : ι)
    {D E : Set (EuclideanSpace ℝ (Fin 3))}
    {d e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (he : IsPLHomeomorphOn e (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E)
    (hdJ : d '' stdSimplexBoundary 2 = J i) (heJ : e '' stdSimplexBoundary 2 = J i)
    (hDS : D ⊆ L.space ∩ interior S.space) (hEK : E ⊆ K.space)
    (hDK : D ∩ K.space = J i) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (I : Set ι),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id (interior S.space)ᶜ ∧
      Nat.card I < Nat.card ι ∧ Φ '' K.space ∩ L.space = ⋃ j : I, J j.1 := by
  have hJK (j : ι) : J j ⊆ K.space :=
    fun _ hx => (htrace.superset (mem_iUnion.mpr ⟨j, hx⟩)).1
  obtain ⟨I, hcard, hrest, -, hclosed⟩ :=
    hK.exists_strict_trace_subfamily_after_disk K i he heJ hEK hJ hJK hdis
  obtain ⟨C, hC, hCS, hfront, hmeet, hcap⟩ :=
    exists_surface_inessential_disk_filling_in_solid_torus S K hS hsolid hK hconn hKS hgen
      hd he (heJ.trans hdJ.symm) (hDS.trans inter_subset_right) hEK (hDK.trans hdJ.symm)
  have hdiff : (K.space \ C) ∩ L.space = (⋃ j, J j) \ E := by
    rw [← htrace, ← hmeet]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hEC : K.space ∩ C ⊆ frontier C := by
    rw [hmeet, hfront]
    exact subset_union_right
  have hball : IsPLBall 2 (K.space ∩ C) := hmeet.symm ▸ ⟨e, he⟩
  obtain ⟨Φ, hΦ, hfix, -, hnew⟩ := hC.exists_relative_surface_disk_cancellation
    K L hK hL hball hEC (hcap ▸ hDS.trans inter_subset_left)
      (hdiff.symm ▸ hclosed) isOpen_interior hCS
  exact ⟨Φ, I, hΦ, hfix, hcard, hnew.trans (hdiff.trans hrest)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceTraceReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostSubdisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_disk_in_disk_sdiff_boundary {S D J : Set E}
    (hS : IsPLSphere 2 S) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hJ : IsPLSphere 1 J) (hJD : J ⊆ D \ r '' stdSimplexBoundary 2) :
    ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ D \ r '' stdSimplexBoundary 2 ∧ q '' stdSimplexBoundary 2 = J := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D := by
    rw [← hr.image_eq]
    exact image_mono fun _ hx => hx.1
  have hbdJ : Disjoint (r '' stdSimplexBoundary 2) J :=
    disjoint_left.mpr fun x hx hy => (hJD hy).2 hx
  obtain ⟨Q, q, hq, hQS, hdis, hqJ⟩ :=
    hS.exists_isPLBall_with_boundary_disjoint_of_isPreconnected
      hr.isPLSphere_image_stdSimplexBoundary.isConnected.isPreconnected
      (hbdD.trans hDS) hJ ((hJD.trans sdiff_subset).trans hDS) hbdJ
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  have hJQ : J ⊆ Q := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun _ hx => hx.1
  have hcover : Q ⊆ D ∪ closure (S \ D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hQS hx, hxD⟩)
  have hinter : D ∩ closure (S \ D) = r '' stdSimplexBoundary 2 :=
    hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hr hDS
  have havoid : Q ∩ (D ∩ closure (S \ D)) = ∅ := by
    rw [hinter]
    exact hdis.symm.inter_eq
  have hQD : Q ⊆ D := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hQ.isConnected.isPreconnected
        D (closure (S \ D)) hD.isPolyhedron.isClosed isClosed_closure hcover havoid with h | h
    · exact h
    · obtain ⟨x, hx⟩ := hJ.nonempty
      exact ((hJD hx).2 (hinter.subset ⟨(hJD hx).1, h (hJQ hx)⟩)).elim
  exact ⟨Q, q, hq, fun x hx => ⟨hQD hx, fun hxB => disjoint_left.mp hdis hxB hx⟩, hqJ⟩

theorem IsPLSphere.exists_innermost_subdisk {S D : Set E} (hS : IsPLSphere 2 S)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDS : D ⊆ S) {ι : Type*} [Finite ι] [Nonempty ι] {J : ι → Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hJD : ∀ i, J i ⊆ D \ r '' stdSimplexBoundary 2)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j)) :
    ∃ (i : ι) (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ D \ r '' stdSimplexBoundary 2 ∧ q '' stdSimplexBoundary 2 = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Q, q, hq, hQD, hqJ⟩ := hS.exists_disk_in_disk_sdiff_boundary hr hDS (hJ i) (hJD i)
  exact hS.exists_innermost_disk_subset (sdiff_subset.trans hDS) hJ
    (fun j => ((hJD j).trans sdiff_subset).trans hDS) hdisj ⟨i, Q, q, hq, hQD, hqJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostSubdisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCutTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_inter_interior_union_subset_inter {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    frontier A ∩ interior (A ∪ B) ⊆ A ∩ B := by
  rintro x ⟨hxA, hxS⟩
  refine ⟨hA.frontier_subset hxA, ?_⟩
  by_contra hxB
  have hsub : interior (A ∪ B) \ B ⊆ A :=
    fun y hy => (interior_subset hy.1).resolve_right hy.2
  exact hxA.2 (interior_maximal hsub (isOpen_interior.sdiff hB) ⟨hxS, hxB⟩)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.inter_cut_frontier_subset_slices
    {f : E × ℝ → F} {P : Set E} {S K : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P) (hKS : K ⊆ interior S) :
    K ∩ frontier (f '' (P ×ˢ Icc (0 : ℝ) (1 / 2))) ⊆
      f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 / 2 : ℝ)}) := by
  obtain ⟨A, B, -, -, hA, hB, hAsp, -, hcover, hinter, -⟩ :=
    hf.exists_ball_pair_with_boundary hP (a := 1 / 2) (by norm_num)
  rw [← hAsp, ← hinter]
  intro x hx
  apply frontier_inter_interior_union_subset_inter hA.isPolyhedron.isClosed
    hB.isPolyhedron.isClosed
  exact ⟨hx.2, hcover.symm ▸ hKS hx.1⟩

theorem IsCylindricalDiagram.inter_cut_frontier_nonempty_of_carrier
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P : Set E}
    {S K : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hK : IsCompact K) (hne : K.Nonempty)
    (hgen : CarriesFundamentalGroupOnto K S) :
    (K ∩ frontier (f '' (P ×ˢ Icc (0 : ℝ) (1 / 2)))).Nonempty := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨A, B, hAfin, -, hA, hB, hAsp, -, hcover, -, -, -, -, h₀A, -⟩ :=
    hf.exists_ball_pair_with_boundary hP (a := 1 / 2) (by norm_num)
  let _ : Finite A.faces := hAfin.to_subtype
  have hSpoly : IsPolyhedron S := hcover ▸ hA.isPolyhedron.union hB.isPolyhedron
  have hu := isPLHomeomorphInto_id_of_isPolyhedron hSpoly
  have htor : IsTopologicalSolidTorus (id '' S) := by
    simpa only [image_id] using hf.isTopologicalSolidTorus_of_eq_ends hP hends
  have hgen' : CarriesFundamentalGroupOnto K (id '' S) := by
    simpa only [image_id] using hgen
  obtain ⟨x, hxK, hxD⟩ := hu.inter_nonempty_cylindrical_meridian_of_carrier hP hf
    Subset.rfl htor hK hne hgen'
  rw [image_id] at hxD
  have hbd : (boundaryComplex 3 A).space = frontier A.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (by simp) A
      hA.isCombinatorialManifoldWithBoundary).symm
  exact ⟨x, hxK, hAsp ▸ hbd ▸ h₀A hxD⟩

open Classical in
theorem IsCylindricalDiagram.exists_innermost_cut_disk
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ (boundaryComplex 2 D).space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {K : Set F} (hKS : K ⊆ interior M.space)
    {ι : Type*} [Finite ι] [Nonempty ι] {J : ι → Set F}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (htrace : K ∩ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) = ⋃ i, J i) :
    ∃ (i : ι) (Q : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) ∩ interior M.space ∧
      q '' stdSimplexBoundary 2 = J i ∧ Q ∩ K = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  classical
  obtain ⟨A, B, hAfin, -, hA, -, hAsp, -, -, -, hD₀, hD₁, hdis, h₀A, h₁A, -⟩ :=
    hf.exists_ball_pair_with_boundary hD (a := 1 / 2) (by norm_num)
  let _ : Finite A.faces := hAfin.to_subtype
  have hbdA : (boundaryComplex 3 A).space = frontier A.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank hdim A
      hA.isCombinatorialManifoldWithBoundary).symm
  rw [hbdA] at h₀A h₁A
  have hS : IsPLSphere 2 (frontier A.space) := by
    rw [← hbdA]
    exact isPLSphere_boundaryComplex_space_of_isPLBall A hA
  have hJS (i : ι) : J i ⊆ frontier A.space := by
    intro x hx
    rw [hAsp]
    exact (htrace.superset (mem_iUnion.mpr ⟨i, hx⟩)).2
  have hJK (i : ι) : J i ⊆ K :=
    fun _ hx => (htrace.superset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hplace (i : ι) : J i ⊆ f '' (D.space ×ˢ {(0 : ℝ)}) ∨
      J i ⊆ f '' (D.space ×ˢ {(1 / 2 : ℝ)}) := by
    have hsub := (htrace.superset.trans (hf.inter_cut_frontier_subset_slices hD hKS))
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (hJ i).isConnected.isPreconnected
      _ _ hD₀.isPolyhedron.isClosed hD₁.isPolyhedron.isClosed
      ((subset_iUnion J i).trans hsub)
    rw [hdis.inter_eq, inter_empty]
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hside : f '' (D.space ×ˢ {t}) ⊆ frontier A.space) {i : ι}
      (hi : J i ⊆ f '' (D.space ×ˢ {t})) :
      ∃ (Q : Set F) (q : (Fin 3 → ℝ) → F),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
        Q ⊆ frontier A.space ∩ interior M.space ∧ q '' stdSimplexBoundary 2 = J i := by
    obtain ⟨r, hr, hrbd, -, -, hmeet, -, hinside, -⟩ :=
      hf.exists_essential_slice_disk D M hD hM hends hdim ht
    have hi' : J i ⊆ f '' (D.space ×ˢ {t}) \ r '' stdSimplexBoundary 2 := by
      intro x hx
      refine ⟨hi hx, ?_⟩
      rw [hrbd]
      intro hxrim
      exact (hmeet.superset hxrim).1.2 (hKS (hJK i hx))
    obtain ⟨Q, q, hq, hQD, hqJ⟩ := hS.exists_disk_in_disk_sdiff_boundary hr hside (hJ i) hi'
    have hQint : Q ⊆ interior M.space := by
      apply (hQD.trans ?_).trans hinside
      rw [hrbd]
    exact ⟨Q, q, hq, fun x hx => ⟨hside (hQD hx).1, hQint hx⟩, hqJ⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hex : ∃ (i : ι) (Q : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier A.space ∩ interior M.space ∧ q '' stdSimplexBoundary 2 = J i := by
    rcases hplace i with hi | hi
    · obtain ⟨Q, q, hq⟩ := hslice 0 (by norm_num) h₀A hi
      exact ⟨i, Q, q, hq⟩
    · obtain ⟨Q, q, hq⟩ := hslice (1 / 2) (by norm_num) h₁A hi
      exact ⟨i, Q, q, hq⟩
  obtain ⟨i, Q, q, hq, hQS, hqJ, hQother⟩ :=
    hS.exists_innermost_disk_subset inter_subset_left hJ hJS hdisj hex
  have hJKQ : J i ⊆ Q := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun _ hx => hx.1
  have hQK : Q ∩ K = J i := by
    apply Subset.antisymm
    · rintro x ⟨hxQ, hxK⟩
      have hxtrace : x ∈ ⋃ j, J j := htrace.subset ⟨hxK, hAsp ▸ (hQS hxQ).1⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxtrace
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hQother j hji) hxQ hxj).elim
    · exact fun x hx => ⟨hJKQ hx, hJK i hx⟩
  exact ⟨i, Q, q, hq, hAsp ▸ hQS, hqJ, hQK, hQother⟩

open Classical in
theorem IsCylindricalDiagram.exists_innermost_cut_disk_of_carrier
    (D : Geometry.SimplicialComplex ℝ E)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hne : K.Nonempty)
    (hKS : K ⊆ interior M.space) (hgen : CarriesFundamentalGroupOnto K M.space)
    {ι : Type*} [Finite ι] {J : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (htrace : K ∩ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) = ⋃ i, J i) :
    ∃ (i : ι) (Q : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) ∩ interior M.space ∧
      q '' stdSimplexBoundary 2 = J i ∧ Q ∩ K = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  obtain ⟨x, hx⟩ := hf.inter_cut_frontier_nonempty_of_carrier hD hends hK hne hgen
  obtain ⟨i, -⟩ := mem_iUnion.mp (htrace.subset hx)
  let _ : Nonempty ι := ⟨i⟩
  exact hf.exists_innermost_cut_disk D M hD hM
    (fun x hx => hends x (boundaryComplex_space_subset 2 D hx)) (by simp) hKS hJ hdisj htrace

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalCutTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCutDescent.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_supported_surface_nonbounding_disk
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Geometry.SimplicialComplex ℝ E)
    (S K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite D.faces] [Finite S.faces] [Finite K.faces] [Finite L.faces]
    (hD : IsPLBall 2 D.space) (hS : IsCombinatorialManifoldWithBoundary 3 S)
    (hK : IsCombinatorialManifold 2 K) (hL : IsCombinatorialManifold 2 L)
    (hconn : IsConnected K.space) (hKS : K.space ⊆ interior S.space)
    (hgen : CarriesFundamentalGroupOnto K.space S.space)
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : IsCylindricalDiagram f D.space S.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hLspace : L.space = frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2)))) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Q : Set (EuclideanSpace ℝ (Fin 3))) (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn Φ univ univ ∧ EqOn Φ id (interior S.space)ᶜ ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧ Q ⊆ interior S.space ∧
      Q ∩ Φ '' K.space = q '' stdSimplexBoundary 2 ∧
      ¬ ∃ (B : Set (EuclideanSpace ℝ (Fin 3)))
        (b : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn b (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧ B ⊆ Φ '' K.space ∧
          b '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 := by
  classical
  let P (m : ℕ) : Prop :=
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (J : Fin m → Set (EuclideanSpace ℝ (Fin 3))),
      N.faces.Finite ∧ IsPLHomeomorphOn Φ univ univ ∧
      EqOn Φ id (interior S.space)ᶜ ∧ N.space = Φ '' K.space ∧
      (∀ i, IsPLSphere 1 (J i)) ∧ (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      N.space ∩ L.space = ⋃ i, J i
  have hex : ∃ m, P m := by
    obtain ⟨H, N, m, J, hH, hfix, -, hNfin, -, hNspace, -, -, hJ, hdis, htrace⟩ :=
      hK.exists_relative_general_position_circles K L hL isOpen_interior hKS
        (ε := 1) zero_lt_one
    exact ⟨m, H, N, J, hNfin, hH, hfix, hNspace, hJ, hdis, htrace⟩
  obtain ⟨Φ, N, J, hNfin, hΦ, hfix, hNspace, hJ, hdis, htrace⟩ := Nat.find_spec hex
  let _ : Finite N.faces := hNfin.to_subtype
  obtain ⟨hN, hNconn, hNcpt, hNS, hNgen, -, -⟩ :=
    hK.supported_image_preserving_carrier S K N hconn hKS hgen hΦ hfix hNspace
  have htrace' : N.space ∩ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) = ⋃ i, J i :=
    hLspace ▸ htrace
  obtain ⟨i, Q, q, hq, hQS, hqJ, hQN, -⟩ := hf.exists_innermost_cut_disk_of_carrier
    D S hD hS hends hNcpt hNconn.nonempty hNS hNgen hJ hdis htrace'
  have hQL : Q ⊆ L.space ∩ interior S.space := hLspace.symm ▸ hQS
  have hnot : ¬ ∃ (B : Set (EuclideanSpace ℝ (Fin 3)))
      (b : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn b (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧ B ⊆ N.space ∧
        b '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 := by
    rintro ⟨B, b, hb, hBN, hbq⟩
    obtain ⟨Ψ, I, hΨ, hΨfix, hcard, hnew⟩ :=
      exists_strict_surface_trace_reduction_of_inessential_disk S N L hS
        (hf.isTopologicalSolidTorus_of_eq_ends hD hends) hN hL hNconn hNS hNgen
        hJ hdis htrace i hq hb hqJ (hbq.trans hqJ) hQL hBN hQN
    obtain ⟨N', hN'fin, hN'space, -⟩ :=
      hN.exists_supported_image_preserving_carrier S N hNconn hNS hNgen hΨ hΨfix
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
    have hm : m < Nat.find hex := by
      have heq := Nat.card_congr e
      simpa only [Nat.card_fin, heq] using hcard
    apply Nat.find_min hex hm
    refine ⟨Ψ ∘ Φ, N', fun j => J (e.symm j).1, hN'fin, hΦ.trans hΨ, ?_, ?_,
      fun j => hJ (e.symm j).1, ?_, ?_⟩
    · intro x hx
      change Ψ (Φ x) = x
      rw [hfix hx]
      exact hΨfix hx
    · rw [image_comp, ← hNspace]
      exact hN'space
    · intro j k hjk
      exact hdis (fun heq => hjk (e.symm.injective (Subtype.ext heq)))
    · rw [hN'space, hnew]
      exact (e.symm.surjective.iUnion_comp (fun j : I => J j.1)).symm
  refine ⟨Φ, Q, q, hΦ, hfix, hq, hQS.trans inter_subset_right, ?_, ?_⟩
  · rw [← hNspace, hQN, hqJ]
  · rwa [← hNspace]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SurfaceCutDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeSurfaceDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_essential_disk_of_interior_torus_carrier
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Geometry.SimplicialComplex ℝ E)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite D.faces] [Finite S.faces] (hD : IsPLBall 2 D.space)
    (hS : IsCombinatorialManifoldWithBoundary 3 S)
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : IsCylindricalDiagram f D.space S.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsPLTorus T)
    (hTS : T ⊆ interior S.space) (hgen : CarriesFundamentalGroupOnto T S.space) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 3))) (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧ Q ⊆ interior S.space ∧
      Q ∩ T = q '' stdSimplexBoundary 2 ∧
      ∃ hb : q '' stdSimplexBoundary 2 ⊆ T,
        ¬ (⟨inclusion hb, continuous_inclusion hb⟩ :
          C(q '' stdSimplexBoundary 2, T)).Nullhomotopic := by
  classical
  obtain ⟨K, hKfin, hK, hconn, hKT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  have hKS : K.space ⊆ interior S.space := hKT ▸ hTS
  have hKgen : CarriesFundamentalGroupOnto K.space S.space := hKT ▸ hgen
  obtain ⟨A, B, hAfin, -, hA, -, hAsp, -⟩ :=
    hf.exists_ball_pair_with_boundary hD (a := 1 / 2) (by norm_num)
  let _ : Finite A.faces := hAfin.to_subtype
  let L := boundaryComplex 3 A
  let _ : Finite L.faces := (boundaryComplex_faces_finite 3 A).to_subtype
  have hLspace : L.space = frontier A.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (by simp) A
      hA.isCombinatorialManifoldWithBoundary).symm
  have hL : IsCombinatorialManifold 2 L :=
    (show IsPLSphere 2 L.space from hLspace.symm ▸ hA.isPLSphere_frontier).isCombinatorialManifold
  obtain ⟨Φ, Q, q, hΦ, hfix, hq, hQS, hmeet, hnot⟩ :=
    hf.exists_supported_surface_nonbounding_disk D S K L hD hS hK hL hconn hKS hKgen
      hends (hLspace.trans (congrArg frontier hAsp))
  obtain ⟨N, -, -, -, -, -, -, -, -, hΦint⟩ :=
    hK.exists_supported_image_preserving_carrier S K hconn hKS hKgen hΦ hfix
  obtain ⟨Q', q', hq', hQ'S, hmeet', hnot', -, -⟩ :=
    hΦ.exists_pullback_disk_of_not_bounding hq (hΦint.symm ▸ hQS) hmeet hnot
  rw [hKT] at hmeet' hnot'
  have hb : q' '' stdSimplexBoundary 2 ⊆ T := hmeet'.symm.subset.trans inter_subset_right
  refine ⟨Q', q', hq', hQ'S, hmeet', hb, ?_⟩
  intro hnull
  obtain ⟨C, c, hc, hCT, hend⟩ := hT.exists_isPLHomeomorphOn_disk_of_nullhomotopic_inclusion
    hq'.isPLSphere_image_stdSimplexBoundary hb hnull
  exact hnot' ⟨C, c, hc, hCT, hend.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeSurfaceDisk.lean ======
