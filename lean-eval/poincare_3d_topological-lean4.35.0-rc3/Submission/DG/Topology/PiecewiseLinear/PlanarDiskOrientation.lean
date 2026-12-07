-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/BoundarySphereDegree.lean, DifferentialGeometry/Topology/LocalDegree/CompactSupportOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleDegreeOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleLocalDegreeOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskLocalDegreeOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.Euclidean
import Mathlib.Topology.Instances.RealVectorSpace
import Submission.DG.Topology.LocalDegree.EmbeddingParity
import Mathlib.Analysis.Complex.OperatorNorm
import Submission.DG.Topology.PiecewiseLinear.CylinderEndExtension
import Submission.DG.Topology.PiecewiseLinear.CircleAnnulusOrientation
import Submission.DG.Topology.LocalDegree.OrthogonalDegree
import Submission.DG.Topology.PiecewiseLinear.AmbientPointMove
import Submission.DG.Topology.PiecewiseLinear.HoledSphereExtension
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.JordanDiskPasting
import Submission.DG.Topology.LocalDegree.HomeomorphConjugation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/BoundarySphereDegree.lean ======
section


open Set Metric

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

def IsolatingRadius.boundarySphereMap {f : E → E} (h : IsolatingRadius f 0 1)
    (hm : MapsTo f (sphere 0 1) (sphere 0 1)) : C(EuclideanSphere d, EuclideanSphere d) :=
  ⟨fun z => ⟨f z, hm z.2⟩,
    ((h.continuousOn.mono sphere_subset_closedBall).domRestrict).subtype_mk _⟩

theorem euclideanLocalDegree_eq_boundarySphereDegree {f : E → E}
    (h : IsolatingRadius f 0 1) (hm : MapsTo f (sphere 0 1) (sphere 0 1)) :
    euclideanLocalDegree f 0 ⟨1, h⟩ = euclideanSphereDegree (h.boundarySphereMap hm) := by
  erw [euclideanLocalDegree_eq_sphereDegree _ h ⟨1, by norm_num, le_rfl⟩]
  congr 1
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rw [sphereMap_apply, zero_add, one_smul]
  change ‖f z‖⁻¹ • f z = f z
  rw [mem_sphere_zero_iff_norm.mp (hm z.2), inv_one, one_smul]

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/BoundarySphereDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/CompactSupportOrientation.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact
    {f : E → E} (hf : Continuous f) (hinj : Function.Injective f)
    {K : Set E} (hK : IsCompact K) (hfix : EqOn f id Kᶜ) (x : E) :
    euclideanLocalDegree (fun z => f z - f x) x
      (isolatedZero_sub_of_injOn isOpen_univ hf.continuousOn hinj.injOn (mem_univ x)) = 1 := by
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hK.ne_univ
  have heq : f =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy) (fun z hz => hfix hz)
  have hzero := embeddingOrientationParity_congr isOpen_univ isOpen_univ
    hf.continuousOn hinj.injOn continuousOn_id (injOn_id univ)
    (mem_univ y) (mem_univ y) heq
  rw [embeddingOrientationParity_id] at hzero
  apply (embeddingOrientationParity_eq_zero_iff isOpen_univ hf.continuousOn
    hinj.injOn ⟨x, mem_univ x⟩).mp
  exact (embeddingOrientationParity_eq_of_isPreconnected isOpen_univ hf.continuousOn
    hinj.injOn isPreconnected_univ Subset.rfl (mem_univ x) (mem_univ y)).trans hzero

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/CompactSupportOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleDegreeOrientation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "S1" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem euclideanSphereDegree_sphereReflection :
    euclideanSphereDegree sphereReflection.toHomotopyEquiv.toFun = -1 := by
  have heq : sphereReflection.toHomotopyEquiv.toFun =
      linearSphereMap planarReflection.toContinuousLinearEquiv := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    rw [linearSphereMap_apply]
    change planarReflection z = ‖planarReflection z‖⁻¹ • planarReflection z
    rw [planarReflection.norm_map, norm_eq_of_mem_sphere z, inv_one, one_smul]
  have hdet : LinearMap.det planarReflection.toLinearMap = -1 := by
    have he := LinearMap.det_conj Complex.conjLIE.toLinearMap
      Complex.orthonormalBasisOneI.repr.toLinearEquiv
    exact he.trans Complex.det_conjLIE
  rw [heq, euclideanSphereDegree_linearIsometryEquiv, hdet]
  norm_num

theorem euclideanSphereDegree_eq_one_of_hasIncreasingCircleLift
    (τ : S1 ≃ₜ S1)
    (hτ : HasIncreasingCircleLift
      (fun θ => planarCircleParam.symm (τ (planarCircleParam θ)))) :
    euclideanSphereDegree τ.toHomotopyEquiv.toFun = 1 := by
  let ψ : loopCircle ≃ₜ loopCircle :=
    (planarCircleParam.trans τ).trans planarCircleParam.symm
  obtain ⟨H, hH, -, hH0, hH1⟩ := exists_isotopy_circle_of_hasIncreasingCircleLift ψ hτ
  let K : (ContinuousMap.id S1).Homotopy τ.toHomotopyEquiv.toFun := {
    toFun := fun p => planarCircleParam (H p.1 (planarCircleParam.symm p.2))
    continuous_toFun := planarCircleParam.continuous.comp
      (hH.comp (continuous_fst.prodMk (planarCircleParam.symm.continuous.comp continuous_snd)))
    map_zero_left := fun z => by
      rw [hH0]
      exact planarCircleParam.apply_symm_apply z
    map_one_left := fun z => by
      rw [hH1]
      change planarCircleParam (planarCircleParam.symm
        (τ (planarCircleParam (planarCircleParam.symm z)))) = τ z
      rw [planarCircleParam.apply_symm_apply, planarCircleParam.apply_symm_apply] }
  exact (euclideanSphereDegree_eq_of_homotopy K).symm.trans euclideanSphereDegree_id

theorem euclideanSphereDegree_eq_one_iff_hasIncreasingCircleLift
    (τ : S1 ≃ₜ S1) :
    euclideanSphereDegree τ.toHomotopyEquiv.toFun = 1 ↔
      HasIncreasingCircleLift
        (fun θ => planarCircleParam.symm (τ (planarCircleParam θ))) := by
  constructor
  · intro hdeg
    by_contra hneg
    have hp := (hasIncreasingCircleLift_reflect_iff τ).mpr hneg
    have h := euclideanSphereDegree_eq_one_of_hasIncreasingCircleLift
      (τ.trans sphereReflection) hp
    have heq : (τ.trans sphereReflection).toHomotopyEquiv.toFun =
        sphereReflection.toHomotopyEquiv.toFun.comp τ.toHomotopyEquiv.toFun := rfl
    rw [heq, euclideanSphereDegree_comp, euclideanSphereDegree_sphereReflection, hdeg] at h
    norm_num at h
  · exact euclideanSphereDegree_eq_one_of_hasIncreasingCircleLift τ

noncomputable def circleSphereHomeomorph {F : Type*} [NormedAddCommGroup F]
    {S : Set F} {g : loopCircle → F} (hgc : Continuous g) (hgb : BijOn g univ S)
    {u : F → F} (hcu : ContinuousOn u S) (hbu : BijOn u S S) : S1 ≃ₜ S1 :=
  (planarCircleParam.symm.trans (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (circleConj g u) (bijective_circleConj hgb hbu))
    (continuous_circleConj hgc hgb hcu hbu.mapsTo))).trans planarCircleParam

theorem isPLCirclePositive_iff_euclideanSphereDegree_eq_one
    {F : Type*} [NormedAddCommGroup F]
    {S : Set F} {g : loopCircle → F} (hgc : Continuous g) (hgb : BijOn g univ S)
    {u : F → F} (hcu : ContinuousOn u S) (hbu : BijOn u S S) :
    IsPLCirclePositive S u ↔
      euclideanSphereDegree (circleSphereHomeomorph hgc hgb hcu hbu).toHomotopyEquiv.toFun = 1 := by
  have heq : (fun θ => planarCircleParam.symm
      (circleSphereHomeomorph hgc hgb hcu hbu (planarCircleParam θ))) = circleConj g u := by
    funext θ
    change planarCircleParam.symm (planarCircleParam
      (circleConj g u (planarCircleParam.symm (planarCircleParam θ)))) = circleConj g u θ
    rw [planarCircleParam.symm_apply_apply, planarCircleParam.symm_apply_apply]
  rw [euclideanSphereDegree_eq_one_iff_hasIncreasingCircleLift, heq]
  exact ⟨fun hpos => hpos.forall_param hbu.mapsTo hgc hgb, fun hpos => ⟨g, hgc, hgb, hpos⟩⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleDegreeOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleLocalDegreeOrientation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_unitSphere_iff_localDegree_eq_one
    {f : Plane → Plane} (h : IsolatingRadius f 0 1) (hb : BijOn f S1 S1) :
    IsPLCirclePositive S1 f ↔ euclideanLocalDegree f 0 ⟨1, h⟩ = 1 := by
  let g : loopCircle → Plane := fun θ => planarCircleParam θ
  have hgc : Continuous g := continuous_subtype_val.comp planarCircleParam.continuous
  have hgb : BijOn g univ S1 := by
    refine ⟨fun θ _ => (planarCircleParam θ).2, ?_, ?_⟩
    · intro a _ b _ hab
      exact planarCircleParam.injective (Subtype.ext hab)
    · intro z hz
      refine ⟨planarCircleParam.symm ⟨z, hz⟩, mem_univ _, ?_⟩
      exact congrArg Subtype.val (planarCircleParam.apply_symm_apply ⟨z, hz⟩)
  have hfc : ContinuousOn f S1 := h.continuousOn.mono sphere_subset_closedBall
  have heq : (circleSphereHomeomorph hgc hgb hfc hb).toHomotopyEquiv.toFun =
      h.boundarySphereMap hb.mapsTo := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    have hval := circleConj_spec hgb hb.mapsTo (planarCircleParam.symm z)
    change (planarCircleParam (circleConj g f (planarCircleParam.symm z)) : Plane) =
      f (planarCircleParam (planarCircleParam.symm z)) at hval
    rw [planarCircleParam.apply_symm_apply] at hval
    exact hval
  rw [isPLCirclePositive_iff_euclideanSphereDegree_eq_one hgc hgb hfc hb, heq,
    euclideanLocalDegree_eq_boundarySphereDegree h hb.mapsTo]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleLocalDegreeOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskLocalDegreeOrientation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : Plane) 1
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_iff_localDegree_sub_eq_one
    {f : Plane → Plane} (hf : ContinuousOn f D) (hinj : InjOn f D)
    (hB : MapsTo f B B) (hS : BijOn f S1 S1) {x : Plane} (hx : x ∈ B) :
    IsPLCirclePositive S1 f ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn isOpen_ball (hf.mono ball_subset_closedBall)
          (hinj.mono ball_subset_closedBall) hx) = 1 := by
  have h0 : (0 : Plane) ∈ B := mem_ball_self (by norm_num)
  obtain ⟨H, -, hfix, hmove⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    isOpen_ball (convex_ball (0 : Plane) 1).isPreconnected (hB h0) h0
  let F : Plane → Plane := H ∘ f
  have hF0 : F 0 = 0 := hmove
  have hR : IsolatingRadius F 0 1 := {
    pos := by norm_num
    continuousOn := H.continuous.comp_continuousOn hf
    zero_iff := fun z hz => by
      constructor
      · intro hz0
        exact hinj hz (mem_closedBall_self (by norm_num))
          (H.injective (hz0.trans hmove.symm))
      · intro hzero
        simpa only [hzero] using hF0 }
  have hEq : EqOn F f S1 := by
    intro z hz
    change H (f z) = f z
    apply hfix
    have hs := hS.mapsTo hz
    rw [mem_sphere_zero_iff_norm] at hs
    rw [mem_compl_iff, mem_ball_zero_iff, hs]
    exact lt_irrefl 1
  have hFS : BijOn F S1 S1 := hS.congr hEq.symm
  have hFixD : EqOn H id Dᶜ :=
    hfix.mono (compl_subset_compl.mpr ball_subset_closedBall)
  have hHdeg := euclideanLocalDegree_sub_eq_one_of_eqOn_compl_isCompact
    H.continuous H.injective (isCompact_closedBall 0 1) hFixD (f 0)
  have hcomp := euclideanLocalDegree_sub_comp_of_injOn isOpen_ball isOpen_univ
    (hf.mono ball_subset_closedBall) (hinj.mono ball_subset_closedBall)
    H.continuous.continuousOn H.injective.injOn (mapsTo_univ f B) h0
  rw [hHdeg, mul_one] at hcomp
  have hFdeg : euclideanLocalDegree F 0 ⟨1, hR⟩ =
      euclideanLocalDegree (fun z => f z - f 0) 0
        (isolatedZero_sub_of_injOn isOpen_ball (hf.mono ball_subset_closedBall)
          (hinj.mono ball_subset_closedBall) h0) := by
    simpa only [F, Function.comp_def, hmove, sub_zero] using hcomp
  have hconst := euclideanLocalDegree_sub_eq_of_injOn isOpen_ball
    (convex_ball (0 : Plane) 1).isPreconnected
    (hf.mono ball_subset_closedBall) (hinj.mono ball_subset_closedBall) h0 hx
  have hpos : IsPLCirclePositive S1 f ↔ IsPLCirclePositive S1 F :=
    ⟨fun h => h.of_eqOn hEq, fun h => h.of_eqOn hEq.symm⟩
  rw [hpos, isPLCirclePositive_unitSphere_iff_localDegree_eq_one hR hFS, hFdeg, hconst]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskLocalDegreeOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskOrientation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D1" => closedBall (0 : Plane) 1
local notation "B1" => ball (0 : Plane) 1
local notation "S1" => sphere (0 : Plane) 1

theorem isPLCirclePositive_frontier_iff_orientationParity_eq_zero
    {P : Set Plane} (hP : IsPLBall 2 P) {f : Plane → Plane}
    (hf : ContinuousOn f P) (hfi : InjOn f P)
    (hB : MapsTo f (interior P) (interior P)) (hS : BijOn f (frontier P) (frontier P))
    {x : Plane} (hx : x ∈ interior P) :
    IsPLCirclePositive (frontier P) f ↔
      embeddingOrientationParity isOpen_interior (hf.mono interior_subset)
        (hfi.mono interior_subset) ⟨x, hx⟩ = 0 := by
  obtain ⟨e, heS, heP, heB⟩ := exists_homeomorph_image_closure_inside_eq_closedBall
    (isJordanCurve_of_isPLSphere_one hP.isPLSphere_frontier)
  rw [← hP.interior_eq_inside_frontier, hP.closure_interior] at heP
  rw [← hP.interior_eq_inside_frontier] at heB
  have hback (T T' : Set Plane) (hTT' : e '' T = T') : MapsTo e.symm T' T := by
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hTT'.symm.subset hy
    rwa [e.symm_apply_apply]
  have hPS : BijOn e (frontier P) S1 := by
    rw [← heS]
    exact e.injective.injOn.bijOn_image
  have hSP : BijOn e.symm S1 (frontier P) :=
    ⟨hback _ _ heS, e.symm.injective.injOn,
      fun z hz => ⟨e z, hPS.mapsTo hz, e.symm_apply_apply z⟩⟩
  let g : Plane → Plane := e ∘ f ∘ e.symm
  have hg : ContinuousOn g D1 := e.continuous.comp_continuousOn
    (hf.comp e.symm.continuous.continuousOn (hback _ _ heP))
  have hgi : InjOn g D1 := fun y hy z hz hyz =>
    e.symm.injective (hfi (hback _ _ heP hy) (hback _ _ heP hz) (e.injective hyz))
  have hgB : MapsTo g B1 B1 := by
    intro y hy
    rw [← heB]
    exact ⟨f (e.symm y), hB (hback _ _ heB hy), rfl⟩
  have hgS : BijOn g S1 S1 := hPS.comp (hS.comp hSP)
  have hyB : e x ∈ B1 := heB ▸ mem_image_of_mem e hx
  have hpos : IsPLCirclePositive (frontier P) f ↔ IsPLCirclePositive S1 g := by
    constructor
    · intro hp
      have hp' := hp.conj hS.mapsTo e.continuous.continuousOn hPS
      apply hp'.of_eqOn
      intro y hy
      have hi : Function.invFunOn e (frontier P) y = e.symm y :=
        e.injective ((hPS.invOn_invFunOn.2 hy).trans (e.apply_symm_apply y).symm)
      exact congrArg (fun z => e (f z)) hi.symm
    · intro hp
      have hp' := hp.conj hgS.mapsTo e.symm.continuous.continuousOn hSP
      apply hp'.of_eqOn
      intro y hy
      have hi : Function.invFunOn e.symm S1 y = e y :=
        e.symm.injective ((hSP.invOn_invFunOn.2 hy).trans (e.symm_apply_apply y).symm)
      simp only [Function.comp_apply, hi, g, e.symm_apply_apply]
  have hgV : ContinuousOn g (e.symm ⁻¹' interior P) :=
    e.continuous.comp_continuousOn
      ((hf.mono interior_subset).comp e.symm.continuous.continuousOn (fun _ hz => hz))
  have hgiV : InjOn g (e.symm ⁻¹' interior P) := fun y hy z hz hyz =>
    e.symm.injective (hfi (interior_subset hy) (interior_subset hz) (e.injective hyz))
  have hyV : e x ∈ e.symm ⁻¹' interior P := by
    simpa only [mem_preimage, e.symm_apply_apply] using hx
  have hconj : embeddingOrientationParity (isOpen_interior.preimage e.symm.continuous)
      hgV hgiV ⟨e x, hyV⟩ =
      embeddingOrientationParity isOpen_interior (hf.mono interior_subset)
        (hfi.mono interior_subset) ⟨x, hx⟩ :=
    embeddingOrientationParity_conj_homeomorph e isOpen_interior
      (hf.mono interior_subset) (hfi.mono interior_subset) ⟨x, hx⟩
  have hrestrict := embeddingOrientationParity_congr isOpen_ball
    (isOpen_interior.preimage e.symm.continuous)
    (hg.mono ball_subset_closedBall) (hgi.mono ball_subset_closedBall)
    hgV hgiV hyB hyV Filter.EventuallyEq.rfl
  have hround := (isPLCirclePositive_iff_localDegree_sub_eq_one hg hgi hgB hgS hyB).trans
    (embeddingOrientationParity_eq_zero_iff isOpen_ball
      (hg.mono ball_subset_closedBall) (hgi.mono ball_subset_closedBall) ⟨e x, hyB⟩).symm
  rw [hpos, hround, hrestrict, hconj]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskOrientation.lean ======
