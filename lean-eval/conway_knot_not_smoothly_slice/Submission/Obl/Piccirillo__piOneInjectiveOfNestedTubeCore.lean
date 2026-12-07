import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralTorus
import Submission.Lib.TorusRegions
import Submission.Lib.SquareTubeGeometry.Shrink
import Submission.Lib.TorusChartGluing
import Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore.Coordinates

/-! Injectivity of the frontier of a nested tube with the same core. -/

noncomputable section

namespace Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.SquareTubeGeometry
  Submission.Lib.TorusChartGluing Set

variable (p : Chart tube) (hm : p.mark = core)

/-- The chart carries the punctured model onto the carrier with the common core deleted. -/
def chartParam : Radius × Angles ≃ₜ ↥(p.carrier \ core) :=
  puncturedParam.trans (p.coord.homeomorphOfImageSubsetSource
    (sdiff_subset.trans p.definedOn) (by
      calc
        _ = p.carrier \ p.mark := (p.coord.injOn.mono p.definedOn).image_sdiff_subset
          (fun x (hx : depth x = 0) => hx.le.trans zero_le_one)
        _ = _ := by rw [hm]))

include hm in
theorem frontier_sub_punctured : frontier p.carrier ⊆ p.carrier \ core :=
  fun _ hx => ⟨(chart_carrier_compact p).isClosed.frontier_subset hx,
    fun hcore => hx.2 (chart_mark_interior p (hm.symm ▸ hcore))⟩

private def outerRadius : Radius := ⟨1, zero_lt_one, le_rfl⟩

private theorem chartParam_frontier (q : Radius × Angles) :
    (chartParam p hm q).val ∈ frontier p.carrier ↔ q.1.val = 1 := by
  have him : p.coord.IsImage tube p.carrier :=
    fun {_} hx => p.coord.injOn.mem_image_iff p.definedOn hx
  change p.coord (pointAt q).val ∈ frontier p.carrier ↔ _
  have hf : frontier tube = {x | depth x = 1} := frontier_sublevel zero_lt_one (by norm_num)
  rw [him.frontier (p.definedOn (pointAt q).property.1), hf]
  change depth (pointAt q).val = 1 ↔ _
  rw [pointAt_depth q.1 q.2]

/-- At radius one the two angles parametrize the ambient frontier of the chart. -/
def chartBoundaryParam : Angles ≃ₜ frontier p.carrier := by
  let e := chartParam p hm
  let i := ContinuousMap.inclusion (frontier_sub_punctured p hm)
  have hr (x : frontier p.carrier) : (e.symm (i x)).1 = outerRadius := by
    apply Subtype.ext
    apply (chartParam_frontier p hm (e.symm (i x))).mp
    change (e (e.symm (i x))).val ∈ frontier p.carrier
    rw [e.apply_symm_apply]
    exact x.property
  exact {
    toFun := fun a => ⟨(e (outerRadius,a)).val, (chartParam_frontier p hm _).mpr rfl⟩
    invFun := fun x => (e.symm (i x)).2
    left_inv := fun a => congrArg Prod.snd (e.symm_apply_apply (outerRadius,a))
    right_inv := fun x => Subtype.ext (by
      change (e (outerRadius, (e.symm (i x)).2)).val = x.val
      rw [← hr x]
      exact congrArg Subtype.val (e.apply_symm_apply (i x)))
    continuous_toFun := by fun_prop
    continuous_invFun := (e.symm.continuous.comp i.continuous).snd }

/-- Choose a small ambient tube inside the chart and a chart shell inside that ambient tube. -/
private theorem interleaved_radii :
    ∃ r s : Radius, sublevel r ⊆ p.carrier ∧
      ∀ a : Angles, (chartParam p hm (s,a)).val ∈ sublevel r := by
  obtain ⟨t, ht, _, hsub⟩ := exists_thicker_sublevel (r := 0) (by norm_num)
    isOpen_interior (sublevel_zero ▸ hm ▸ chart_mark_interior p)
  let r : Radius := ⟨min t 1, lt_min ht zero_lt_one, min_le_right _ _⟩
  have hmark : p.mark ⊆ {x | depth x < r.val} := by
    rw [hm]
    exact fun _ (hx : _ = 0) => hx.trans_lt r.property.1
  obtain ⟨b, hb, hb₁, hsmall⟩ := chartLevel_small p (isOpen_lt continuous_depth continuous_const) hmark
  let s : Radius := ⟨b, hb, hb₁.le⟩
  refine ⟨r, s, (sublevel_mono (min_le_left _ _)).trans (hsub.trans interior_subset), ?_⟩
  intro a
  have hx : (chartParam p hm (s,a)).val ∈ chartLevel p b :=
    ⟨(pointAt (s,a)).val, (pointAt_depth s a).le, rfl⟩
  exact (show depth _ < r.val from hsmall hx).le

include hm in
/-- The inclusion of the frontier into the punctured ambient tube admits a homotopy left inverse. -/
theorem frontier_homotopy_left_inverse :
    ∃ (h : frontier p.carrier ⊆ tube \ core) (back : C(PuncturedTube, ↥(frontier p.carrier))),
      (back.comp (ContinuousMap.inclusion h)).Homotopic (.id _) := by
  obtain ⟨r, s, hr, hs⟩ := interleaved_radii p hm
  let e := chartParam p hm
  let boundary := chartBoundaryParam p hm
  have hinc : p.carrier \ core ⊆ tube \ core :=
    fun _ hx => ⟨interior_subset (p.inside hx.1), hx.2⟩
  let inc := ContinuousMap.inclusion hinc
  let incl := ContinuousMap.inclusion ((frontier_sub_punctured p hm).trans hinc)
  -- First cap the ambient radius, so the result is in the domain of the inverse chart.
  let clip : C(PuncturedTube, ↥(p.carrier \ core)) :=
    ⟨fun x => ⟨(capRadius r x).val, hr (capRadius_mem r x), (capRadius r x).property.2⟩,
      by fun_prop⟩
  have hclip (y : ↥(p.carrier \ core)) (hy : y.val ∈ sublevel r) : clip (inc y) = y :=
    Subtype.ext (congrArg (fun x : PuncturedTube => x.val) (capRadius_fixed r (inc y) hy))
  -- Project in chart coordinates to radius one.
  let back : C(PuncturedTube, frontier p.carrier) :=
    (boundary : C(_, _)).comp (ContinuousMap.snd.comp ((e.symm : C(↥(p.carrier \ core), Radius × Angles)).comp clip))
  -- Slide the boundary down to the small chart shell, where clipping fixes every point.
  let _ : PathConnectedSpace Radius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc (𝕜 := ℝ) 0 1).isPathConnected ⟨1, outerRadius.property⟩)
  let path := PathConnectedSpace.somePath outerRadius s
  let slide : C(unitInterval × ↥(frontier p.carrier), PuncturedTube) :=
    inc.comp ((e : C(_, _)).comp ((path.toContinuousMap.comp ContinuousMap.fst).prodMk
      ((boundary.symm : C(↥(frontier p.carrier), Angles)).comp ContinuousMap.snd)))
  have hom : (back.comp incl).Homotopy (.id _) := {
    toContinuousMap := back.comp slide
    map_zero_left := by
      intro x
      apply congrArg back
      change inc (e (path 0, boundary.symm x)) = incl x
      rw [path.source]
      exact Subtype.ext (congrArg (fun y : frontier p.carrier => y.val) (boundary.apply_symm_apply x))
    map_one_left := by
      intro x
      change boundary (e.symm (clip (inc (e (path 1, boundary.symm x))))).2 = x
      rw [path.target, hclip _ (hs _), e.symm_apply_apply, boundary.apply_symm_apply] }
  exact ⟨_, back, ⟨hom⟩⟩

open CategoryTheory in
private theorem map_injective_of_homotopy_left_inverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (g : C(Y, X)) (H : (g.comp f).Homotopy (.id X)) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  have iso : FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g ≅
      𝟭 (FundamentalGroupoid X) := by
    simpa only [FundamentalGroupoid.map_comp, FundamentalGroupoid.map_id] using
      asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)
  let _ : (FundamentalGroupoid.map f).Faithful := Functor.Faithful.of_comp_iso iso
  intro a b hab
  exact End.ext ((FundamentalGroupoid.map f).map_injective (congrArg End.asHom hab))

end Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore

open Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore in
theorem Submission.Piccirillo.piOneInjectiveOfNestedTubeCore :
    ∀ p : Submission.Lib.PolyhedralTorus.Chart Submission.Lib.PolyhedralTorus.tube,
      Submission.Lib.PolyhedralTorus.Chart.mark p = Submission.Lib.PolyhedralTorus.core →
      Submission.Lib.TorusRegions.PiOneInjective (frontier (Submission.Lib.PolyhedralTorus.Chart.carrier p))
        (Submission.Lib.PolyhedralTorus.tube \ Submission.Lib.PolyhedralTorus.core) := by
  intro p hm
  obtain ⟨h, back, ⟨hom⟩⟩ := frontier_homotopy_left_inverse p hm
  exact ⟨h, map_injective_of_homotopy_left_inverse back hom⟩
