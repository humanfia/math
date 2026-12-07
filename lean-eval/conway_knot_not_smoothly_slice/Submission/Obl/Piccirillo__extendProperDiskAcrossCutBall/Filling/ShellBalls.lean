-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/ShellBalls.lean.
import Submission.Lib.SquareTubeGeometry.Concentric
import Submission.Lib.RoundTubeGeometry.Square
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters

/-! An ambient ball filling a sphere in the open model shell lies in that shell. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Topology Function LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
  Submission.Lib.SquareTubeGeometry

private theorem interior_tube_iff (x : R3) : x ∈ interior tube ↔ depth x < 1 := by
  rw [← sublevel_one, interior_sublevel zero_lt_one (by norm_num)]
  rfl

/-- A connected set disjoint from a frontier lies in the interior as soon as
it contains one point of the enclosed set. -/
private theorem inside_of_meets {X : Type*} [TopologicalSpace X] {K B : Set X}
    (hc : IsPreconnected K) (avoid : Disjoint K (frontier B)) (meet : (K ∩ B).Nonempty) :
    K ⊆ interior B := by
  apply (hc.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_left.mpr (fun _ h hi => (interior_subset (s := Bᶜ) hi) (interior_subset h))) ?_).resolve_right
  · obtain ⟨x,hx,hb⟩ := meet
    intro h
    exact interior_subset (s := Bᶜ) (h hx) hb
  · rw [← compl_frontier_eq_union_interior]
    exact disjoint_left.mp avoid

private def vertical (x : R3) (t : ℝ) : R3 :=
  horizontalHeight.symm ((horizontalHeight x).1,
    if 0 ≤ (horizontalHeight x).2 then (horizontalHeight x).2 + t else (horizontalHeight x).2 - t)

private theorem vertical_continuous (x : R3) : Continuous (vertical x) := by
  unfold vertical
  split_ifs <;> fun_prop

private theorem vertical_zero (x : R3) : vertical x 0 = x := by
  simp [vertical]

private theorem vertical_abs (x : R3) {t : ℝ} (ht : 0 ≤ t) :
    |(horizontalHeight (vertical x t)).2| = |(horizontalHeight x).2| + t := by
  simp only [vertical, horizontalHeight.apply_symm_apply]
  split_ifs with h
  · rw [abs_of_nonneg (add_nonneg h ht), abs_of_nonneg h]
  · have hz := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (hz.trans ht)), abs_of_nonpos hz]
    ring

private theorem le_depth_vertical (x : R3) {t : ℝ} (ht : 0 ≤ t) :
    depth x ≤ depth (vertical x t) := by
  change max |‖(horizontalHeight x).1‖ - 2| |(horizontalHeight x).2| ≤
    max |‖(horizontalHeight (vertical x t)).1‖ - 2| |(horizontalHeight (vertical x t)).2|
  rw [vertical_abs x ht]
  simp only [vertical, horizontalHeight.apply_symm_apply]
  exact max_le_max le_rfl (le_add_of_nonneg_right ht)

/-- Each point outside the open tube has a vertical ray to infinity avoiding
it. A compact set with frontier inside the open tube therefore lies inside. -/
theorem compact_inside_tube_of_frontier {B : Set R3} (hB : IsCompact B)
    (hf : frontier B ⊆ interior tube) : B ⊆ interior tube := by
  intro x hx
  by_contra h
  let K := vertical x '' Ici 0
  have hxK : x ∈ K := ⟨0, self_mem_Ici, vertical_zero x⟩
  have hi : K ⊆ interior B := inside_of_meets
    (isPreconnected_Ici.image _ (vertical_continuous x).continuousOn)
    (disjoint_left.mpr (by
      rintro _ ⟨t,ht,rfl⟩ hy
      exact h ((interior_tube_iff x).mpr ((le_depth_vertical x ht).trans_lt
        ((interior_tube_iff _).mp (hf hy)))))) ⟨x,hxK,hx⟩
  obtain ⟨y,_,hy⟩ := hB.exists_isMaxOn ⟨x,hx⟩ (horizontalHeight.continuous.snd.abs.continuousOn)
  let t := |(horizontalHeight y).2| + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz := hy (interior_subset (hi (mem_image_of_mem _ ht)))
  change |(horizontalHeight (vertical x t)).2| ≤ |(horizontalHeight y).2| at hz
  rw [vertical_abs x ht] at hz
  dsimp [t] at hz
  linarith [abs_nonneg (horizontalHeight x).2]

private theorem sublevel_preconnected {r : ℝ} (hr : r < 2) : IsPreconnected (sublevel r) := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  have hS := isPreconnected_univ.image e.symm e.symm.continuous.continuousOn
  rw [image_univ, e.symm.surjective.range_eq] at hS
  rw [← squareChart_image_disk hr]
  exact (hS.prod (convex_closedBall (0 : Plane) r).isPreconnected).image _
    (squareChart.continuousOn.mono (productDisk_source hr))

/-- The core is a section of angular projection. No contractible subset of
the tube can contain the whole core. -/
theorem core_not_subset_contractible {B : Set R3} [ContractibleSpace B] (hb : B ⊆ tube) :
    ¬ core ⊆ B := by
  intro hc
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  let q : Circle → Square × Plane := fun a => (e.symm a,0)
  have hq (a : Circle) : q a ∈ squareChart.source := by change 0 < (2:ℝ) + 0; norm_num
  have hcore (a : Circle) : squareChart (q a) ∈ core := by
    change depth (squareChart (q a)) = 0
    rw [squareChart_depth (hq a)]
    exact norm_zero
  let i : C(Circle,B) := ⟨fun a => ⟨squareChart (q a),hc (hcore a)⟩,
    (squareChart.continuousOn.comp_continuous (e.symm.continuous.prodMk continuous_const) hq).subtype_mk _⟩
  let p : C(B,Circle) := ⟨fun x => e (squareChart.symm x.val).1, e.continuous.comp
    (squareChart.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun x => sublevel_target (by norm_num : (1:ℝ) < 2) (hb x.2))).fst⟩
  have he (a : Circle) : p (i a) = a := by
    change e (squareChart.symm (squareChart (q a))).1 = a
    rw [squareChart.left_inv (hq a)]
    exact e.apply_symm_apply _
  have hnull := ((id_nullhomotopic B).comp_left i).comp_right p
  have heq : p.comp ((ContinuousMap.id B).comp i) = ContinuousMap.id Circle := ContinuousMap.ext he
  rw [heq] at hnull
  obtain ⟨a,ha⟩ := hnull
  have hj : (ContinuousMap.const Circle 1).Homotopic (.const Circle a) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)
  obtain ⟨g,hg⟩ := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.exists_log_of_nullhomotopic
    (ContinuousMap.id Circle) (hj.trans ha.symm)
  have hn := Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.zpow_log_eq_zero 1 g
    (fun z => by simpa using hg z)
  norm_num at hn

/-- A compact contractible region bounding a sphere in the open shell stays
between the two ends. This transports ambient ball recognition to the shell. -/
theorem compact_contractible_inside_shell {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : Set R3} (hB : IsCompact B) [ContractibleSpace B]
    (hf : frontier B ⊆ interior tube \ sublevel r) : B ⊆ interior tube \ sublevel r := by
  have outer := compact_inside_tube_of_frontier hB (hf.trans sdiff_subset)
  intro x hx
  refine ⟨outer hx, fun hxr => ?_⟩
  have inner : sublevel r ⊆ interior B := inside_of_meets
    (sublevel_preconnected (hr₁.trans (by norm_num)))
    (disjoint_left.mpr (fun _ hz hb => (hf hb).2 hz)) ⟨x,hxr,hx⟩
  exact core_not_subset_contractible (outer.trans interior_subset)
    ((sublevel_zero ▸ sublevel_mono hr).trans (inner.trans interior_subset))

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
