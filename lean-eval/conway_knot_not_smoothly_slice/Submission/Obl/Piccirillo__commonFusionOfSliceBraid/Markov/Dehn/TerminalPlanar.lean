import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ParameterFrame
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.BarycentricPlane
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.TerminalCap
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.TowerSpans

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralPairs

theorem BoundaryCap.spans {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} {N : TerminalRegion A W} (H : BoundaryCap N) : SpansIn A A.lift W := by
  classical
  obtain ⟨I⟩ := H.intrinsic
  let d := H.parameter.trans H.chart
  obtain ⟨F,forms⟩ := A.formulas
  obtain ⟨p,fixed,G,pieces⟩ := I.mark_triangle barycentric_planar_models H.basis d
    (F.image (fun M => M.comp H.affine)) (by
      intro x hx
      have rim := H.chart_fixed _ ((H.rim x).mpr hx)
      obtain ⟨M,hm,eq⟩ := forms (H.parameter x).val
      exact ⟨M.comp H.affine,Finset.mem_image_of_mem _ hm,(congrArg A.lift.projection rim).trans
        ((A.lift.projects _).trans (eq.trans (congrArg M (H.affineParameter x))))⟩)
  obtain ⟨n,undo⟩ := plane_retraction H.affine H.affineInjective
  refine ⟨H.carrier,H.parameter.symm.trans p,fun y hy => ⟨(H.within hy).1,(H.within hy).2.1⟩,?_,
    G.image (fun M => M.comp n),?_⟩
  · intro x hx
    let z := H.parameter.symm x
    have ez : H.parameter z = x := H.parameter.apply_symm_apply _
    have zr := (H.rim z).mp (ez.symm ▸ hx)
    exact (congrArg Subtype.val (fixed z zr)).trans
      ((congrArg (fun w : D => (H.chart w).val) ez).trans (H.chart_fixed x hx))
  · intro x
    let z := H.parameter.symm x
    have e := congrArg Subtype.val (H.parameter.apply_symm_apply x)
    have ex : H.affine z.val = x.val := (H.affineParameter z).symm.trans e
    obtain ⟨M,hm,read⟩ := pieces z
    exact ⟨M.comp n,Finset.mem_image_of_mem _ hm,read.trans (congrArg M ((undo _).symm.trans (congrArg n ex)))⟩

/-- Every physical neighborhood of the meridian has a finite tower whose
last level contains a marked, piecewise-affinely parametrized spanning disk
inside every eligible lifted neighborhood. -/
theorem tetrahedral_terminal_span (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) (D : Set R3) (h : R3 ≃ₜ R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (reg : ∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) {U : Set R3} (op : IsOpen U) (inU : h '' D ⊆ U) :
    ∃ A : PreparedMeridian D (solid t) U h, SpansNear A A.lift := by
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨A⟩ := tetrahedral_meridian_tower t D h mid reg op inU
  refine ⟨A,fun W opened inside => ?_⟩
  have hd : IsCompact D := mid.symm ▸ (((finite_singleton (t 3)).insert (t 2)).insert (midpoint ℝ (t 0) (t 1))).isCompact_convexHull ℝ
  have cd : Convex ℝ D := mid.symm ▸ convex_convexHull ..
  let := isPathConnected_iff_pathConnectedSpace.mp (cd.isPathConnected A.domainNonempty)
  obtain ⟨N⟩ := terminal_meridian_region b h A hd reg opened inside
  obtain ⟨H⟩ := cap_of_spherical_frontier b h A N mid N.component_sphere
  exact H.spans

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
