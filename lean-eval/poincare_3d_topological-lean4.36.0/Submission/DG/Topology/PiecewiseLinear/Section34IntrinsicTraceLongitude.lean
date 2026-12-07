-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLModelHomologyCarrying.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceLongitude.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
import Submission.DG.Topology.PiecewiseLinear.PLModelTopology
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicMeridianSystem
import Submission.DG.Topology.PiecewiseLinear.TorusMeridianLongitude

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLModelHomologyCarrying.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem bijective_fundamentalGroup_map_homeomorph
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (e : C(X, Y)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (e : C(X, Y))
    (rfl : e x = e x)) at h
  have heq : FundamentalGroup.mapOfEq (e : C(X, Y)) (rfl : e x = e x) =
      FundamentalGroup.map (e : C(X, Y)) x := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

theorem IsPLHomeomorphInto.carriesFundamentalGroupOnto_of_image
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P J : Set E3} (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    (hJ : IsPolyhedron J) (hJP : J ⊆ P)
    (hcarry : CarriesFundamentalGroupOnto (u '' J) (u '' P)) :
    CarriesFundamentalGroupOnto J P := by
  have huJ : IsPLHomeomorphInto 3 u J :=
    (hu.isPLOn.mono_of_isPolyhedron hJ hJP).isPLHomeomorphInto_of_isCompact
      hJ.isCompact (hu.injOn.mono hJP)
  let eP := hu.compactModelHomeomorph hP
  let eJ := huJ.compactModelHomeomorph hJ.isCompact
  refine ⟨hJP, fun hsub x γ => ?_⟩
  let i : C(J, P) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  let j : C(u '' J, u '' P) :=
    ⟨inclusion (image_mono hsub), continuous_inclusion (image_mono hsub)⟩
  have hmap (a : FundamentalGroup J x) :
      FundamentalGroup.map j (eJ x) (FundamentalGroup.map (eJ : C(J, u '' J)) x a) =
        FundamentalGroup.map (eP : C(P, u '' P)) (i x) (FundamentalGroup.map i x a) := by
    obtain ⟨a⟩ := a
    refine Quotient.inductionOn a ?_
    intro p
    rfl
  obtain ⟨β, hβ⟩ := hcarry.2 (image_mono hsub) (eJ x)
    (FundamentalGroup.map (eP : C(P, u '' P)) (i x) γ)
  obtain ⟨α, hα⟩ := (bijective_fundamentalGroup_map_homeomorph eJ x).2 β
  refine ⟨α, (bijective_fundamentalGroup_map_homeomorph eP (i x)).1 ?_⟩
  rw [← hmap, hα]
  exact hβ

theorem IsCombinatorialSolidTorus.carriesFirstHomologyOnto_of_image
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u : E3 → M} {P J : Set E3} (hP : IsCombinatorialSolidTorus P)
    (hu : IsPLHomeomorphInto 3 u P) (hJ : IsPolyhedron J) (hconn : IsPathConnected J)
    (hJP : J ⊆ P) (hcarry : CarriesFirstHomologyOnto (u '' J) (u '' P)) :
    CarriesFirstHomologyOnto J P := by
  have htop := hP.isTopologicalSolidTorus_image hu
  have htarget := htop.carriesFundamentalGroupOnto_of_carriesFirstHomologyOnto hcarry
      (hconn.image' (hu.continuousOn.mono hJP))
  have hmodel := hu.carriesFundamentalGroupOnto_of_image
    hP.isPolyhedron.isCompact hJ hJP htarget
  exact hmodel.carriesFirstHomologyOnto hconn.nonempty hP.1.isPathConnected

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLModelHomologyCarrying.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceLongitude.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

theorem exists_primitive_intrinsic_marked_meridian_coordinates
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hJ : IsPLSphere 1 J) (hJΘ : J ⊆ frontier P)
    (hcarry : CarriesFirstHomologyOnto (u '' J)
      (section34FaceTorus (section34VertexBallImage src f₁) s)) :
    ∃ (M Q : Set E3) (f : E3 × E3 → E3)
      (hf : IsPLHomeomorphOn f (M ×ˢ Q) (frontier P))
      (p : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1} → Q)
      (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
      (eQ : integralSingularHomology 1 Q ≃ₗ[ℤ] ℤ),
      IsPLSphere 1 M ∧ IsPLSphere 1 Q ∧ Function.Injective p ∧
        (∀ e, Function.invFunOn u P '' section34SplitDiskImage srcBd f₁ e.1 =
          f '' (M ×ˢ {(p e : E3)})) ∧
        let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
        let ρ := ContinuousMap.snd.comp ((φ.symm : C(_, M × Q)).comp
          (⟨inclusion hJΘ, continuous_inclusion hJΘ⟩ : C(J, _)))
        (∀ x : J, Function.Surjective (FundamentalGroup.map ρ x)) ∧
          (eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = 1 ∨
            eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = -1) := by
  obtain ⟨M, Q, f, p, hM, hQ, hf, hp, hpinj, hmarked, hdisks⟩ :=
    split_disks_form_intrinsic_marked_meridian_system hcut hf₁ s hP hu hUP
  let φ : (M × Q) ≃ₜ frontier P :=
    (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  let p' : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1} → Q :=
    fun e => ⟨p e, hp e⟩
  have hp'inj : Function.Injective p' := by
    intro a b hab
    exact hpinj (congrArg Subtype.val hab)
  obtain ⟨-, hsubdiv, hmap, -⟩ := id hcut
  obtain ⟨n, v, -, hv, -⟩ :=
    exists_cycle_order_intrinsic_face_vertex_balls hcut hf₁ s hu hUP
  obtain ⟨e, _, _, he, _, _⟩ :=
    exists_section34EdgeIndex_pair_of_incident hsubdiv hmap s (v 0) ((hv _).mpr ⟨0, rfl⟩)
  let i : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1} := ⟨e, he⟩
  let D := Function.invFunOn u P '' section34SplitDiskImage src f₁ e
  obtain ⟨r, hr, -⟩ := (hcut.intrinsic_splitDisk_meridian hf₁ s hu hUP e he).1
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hDP : D ⊆ P := (hdisks i).1
  have hfiber : ∀ m : M, (φ (m, p' i) : E3) ∈ D := by
    intro m
    apply image_mono (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
    rw [hmarked i]
    exact ⟨((m : E3), p i), ⟨m.property, rfl⟩, rfl⟩
  have hJP : J ⊆ P := hJΘ.trans hP.isPolyhedron.isClosed.frontier_subset
  have hmodelcarry : CarriesFirstHomologyOnto J P :=
    hP.carriesFirstHomologyOnto_of_image hu hJ.isPolyhedron hJ.isPathConnected_one hJP
      (by rw [hUP]; exact hcarry)
  obtain ⟨eJ, eQ, hdegree⟩ := exists_primitive_longitude_coordinates_of_meridian_disk
    hP.1 hJ hQ φ hJΘ hmodelcarry hD hDP (p' i) hfiber
  refine ⟨M, Q, f, hf, p', eJ, eQ, hM, hQ, hp'inj, hmarked, ?_⟩
  exact ⟨fun x => surjective_longitude_fundamentalGroup_of_meridian_disk
    hP.1 hJ hQ φ hJΘ hmodelcarry hD hDP (p' i) hfiber x, hdegree⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceLongitude.lean ======
