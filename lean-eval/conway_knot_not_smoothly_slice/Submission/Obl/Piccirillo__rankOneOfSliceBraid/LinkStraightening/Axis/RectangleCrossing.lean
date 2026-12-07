-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleCrossing.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleReduction

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

private def xy (x y : ℝ) : R3 := !₂[x,y,0]

private theorem norm_xy_gt {x y : ℝ} (large : 1 < |x| ∨ 1 < |y|) : 1 < ‖xy x y‖ := by
  rcases large with hx | hy
  · exact hx.trans_le (PiLp.norm_apply_le (xy x y) 0)
  · exact hy.trans_le (PiLp.norm_apply_le (xy x y) 1)

/-- Removing the closed diameter from the rectangular perimeter leaves one
connected open arc. The corners belong to their neighboring edges. -/
theorem exterior_rectangle_preconnected :
    IsPreconnected (modelRectangle ∩ {x : R3 | 1 < ‖x‖}) := by
  let A := xy 0 '' Ioc (1:ℝ) 3
  let B := (fun t => xy t 3) '' Icc (0:ℝ) 4
  let C := xy 4 '' Icc (-5:ℝ) 3
  let D := (fun t => xy t (-5)) '' Icc (0:ℝ) 4
  let E := xy 0 '' Ico (-5:ℝ) (-1)
  have ver (x : ℝ) : Continuous (xy x) := by unfold xy; fun_prop
  have hor (y : ℝ) : Continuous (fun t => xy t y) := by unfold xy; fun_prop
  have connAB : IsPreconnected (A ∪ B) := IsPreconnected.union (xy 0 3)
    ⟨3,by norm_num,rfl⟩ ⟨0,by norm_num,rfl⟩
    (isPreconnected_Ioc.image _ (ver 0).continuousOn) (isPreconnected_Icc.image _ (hor 3).continuousOn)
  have connC : IsPreconnected (A ∪ B ∪ C) := IsPreconnected.union (xy 4 3)
    (Or.inr ⟨4,by norm_num,rfl⟩) ⟨3,by norm_num,rfl⟩
    connAB (isPreconnected_Icc.image _ (ver 4).continuousOn)
  have connD : IsPreconnected (A ∪ B ∪ C ∪ D) := IsPreconnected.union (xy 4 (-5))
    (Or.inr ⟨-5,by norm_num,rfl⟩) ⟨4,by norm_num,rfl⟩
    connC (isPreconnected_Icc.image _ (hor (-5)).continuousOn)
  have connected : IsPreconnected (A ∪ B ∪ C ∪ D ∪ E) := IsPreconnected.union (xy 0 (-5))
    (Or.inr ⟨0,by norm_num,rfl⟩) ⟨-5,by norm_num,rfl⟩
    connD (isPreconnected_Ico.image _ (ver 0).continuousOn)
  suffices eq : modelRectangle ∩ {x : R3 | 1 < ‖x‖} = A ∪ B ∪ C ∪ D ∪ E by rwa [eq]
  apply Subset.antisymm
  · rintro x ⟨⟨z,edge⟩,large⟩
    have coord : xy (x 0) (x 1) = x := by ext i; fin_cases i <;> simp [xy,z]
    rcases edge with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · obtain ⟨yl,yu⟩ := abs_le.mp hy
      rcases hx with hx | hx
      · rw [hx] at coord
        have ht : 1 < |x 1| := by
          calc
            1 < ‖x‖ := large
            _ = ‖axialPoint (x 1)‖ := congrArg norm coord.symm
            _ = _ := axial_norm _
        rcases lt_abs.mp ht with lo | hi
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x 1,⟨lo,by linarith⟩,coord⟩)))
        · exact Or.inr ⟨x 1,⟨by linarith,by linarith⟩,coord⟩
      · exact Or.inl (Or.inl (Or.inr ⟨x 1,⟨by linarith,by linarith⟩,hx ▸ coord⟩))
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 4)).mp hy with t | t
      · have e : x 1 = 3 := by linarith
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x 0,hx,e ▸ coord⟩)))
      · have e : x 1 = -5 := by linarith
        exact Or.inl (Or.inr ⟨x 0,hx,e ▸ coord⟩)
  · rintro _ ((((⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩)
    · exact ⟨⟨rfl,Or.inl ⟨Or.inl rfl,abs_le.mpr ⟨by change -4 ≤ t+1; linarith [ht.1],by change t+1 ≤ 4; linarith [ht.2]⟩⟩⟩,
        norm_xy_gt (Or.inr (ht.1.trans_le (le_abs_self t)))⟩
    · exact ⟨⟨rfl,Or.inr ⟨ht,by norm_num [xy]⟩⟩,norm_xy_gt (Or.inr (by norm_num))⟩
    · exact ⟨⟨rfl,Or.inl ⟨Or.inr rfl,abs_le.mpr ⟨by change -4 ≤ t+1; linarith [ht.1],by change t+1 ≤ 4; linarith [ht.2]⟩⟩⟩,
        norm_xy_gt (Or.inl (by norm_num))⟩
    · exact ⟨⟨rfl,Or.inr ⟨ht,by norm_num [xy]⟩⟩,norm_xy_gt (Or.inr (by norm_num))⟩
    · exact ⟨⟨rfl,Or.inl ⟨Or.inl rfl,abs_le.mpr ⟨by change -4 ≤ t+1; linarith [ht.1],by change t+1 ≤ 4; linarith [ht.2]⟩⟩⟩,
        norm_xy_gt (Or.inr (by rw [abs_of_neg (by linarith [ht.2] : t < 0)]; linarith [ht.2]))⟩

private theorem axial_rectangle {t : ℝ} (lo : -5 ≤ t) (hi : t ≤ 3) : axialPoint t ∈ modelRectangle := by
  exact ⟨rfl,Or.inl ⟨Or.inl rfl,abs_le.mpr ⟨by change -4 ≤ t+1; linarith,by change t+1 ≤ 4; linarith⟩⟩⟩

/-- Two intersections and the side of a single marked germ determine the
inside and outside of the entire reference perimeter. -/
theorem rectangle_crossing_sides (f : R3 → ℝ) (cf : Continuous f) {r : ℝ} (hr : 0 < r)
    (germ : f =ᶠ[𝓝 (axialPoint 1)] fun x => r * ‖x‖)
    (cross : ∀ x ∈ modelRectangle, f x = r → ‖x‖ = 1) :
    (∀ x ∈ openAxis, f x < r) ∧ ∀ x ∈ modelRectangle, 1 < ‖x‖ → r < f x := by
  have ca : Continuous axialPoint := by change Continuous fun t : ℝ => WithLp.toLp 2 ![0,t,0]; fun_prop
  obtain ⟨d,hd,localEq⟩ := Metric.mem_nhds_iff.mp (ca.continuousAt.preimage_mem_nhds germ)
  obtain ⟨e,he,esm⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨ed,e₁⟩ := lt_min_iff.mp esm
  let p := axialPoint (1-e)
  let q := axialPoint (1+e)
  have np : ‖p‖ = 1-e := (axial_norm _).trans (abs_of_nonneg (by linarith))
  have nq : ‖q‖ = 1+e := (axial_norm _).trans (abs_of_nonneg (by linarith))
  have inP : p ∈ openAxis := ⟨mem_ball_zero_iff.mpr (by rw [np]; linarith),mem_range_self _⟩
  have inQ : q ∈ modelRectangle ∩ {x : R3 | 1 < ‖x‖} :=
    ⟨axial_rectangle (by linarith) (by linarith),by change 1 < ‖q‖; rw [nq]; linarith⟩
  have fp : f p < r := by
    have eq : f p = r * ‖p‖ := localEq (show 1-e ∈ ball 1 d by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [eq,np]; nlinarith
  have fq : r < f q := by
    have eq : f q = r * ‖q‖ := localEq (show 1+e ∈ ball 1 d by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [eq,nq]; nlinarith
  have axes : openAxis = axialPoint '' Ioo (-1:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨small,t,rfl⟩
      exact ⟨t,abs_lt.mp ((axial_norm _).symm ▸ mem_ball_zero_iff.mp small),rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨mem_ball_zero_iff.mpr ((axial_norm _).symm ▸ abs_lt.mpr ht),mem_range_self _⟩
  have inner : IsPreconnected openAxis := axes ▸ isPreconnected_Ioo.image _ ca.continuousOn
  constructor
  · intro x hx
    by_contra! bad
    obtain ⟨u,hu,eq⟩ := inner.intermediate_value inP hx cf.continuousOn (show r ∈ Icc (f p) (f x) from ⟨fp.le,bad⟩)
    obtain ⟨t,ht,rfl⟩ := axes ▸ hu
    have m := axial_rectangle (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    exact (mem_ball_zero_iff.mp hu.1).ne (cross _ m eq)
  · intro x hx large
    by_contra! bad
    have inX : x ∈ modelRectangle ∩ {z : R3 | 1 < ‖z‖} := ⟨hx,large⟩
    obtain ⟨u,hu,eq⟩ := exterior_rectangle_preconnected.intermediate_value inX inQ cf.continuousOn
      (show r ∈ Icc (f x) (f q) from ⟨bad,fq.le⟩)
    exact (show 1 < ‖u‖ from hu.2).ne' (cross _ hu.1 eq)

/-- Build the required inner-radius comparison from a marked setwise
rectangle whose image meets the dividing sphere only at the two marks. -/
theorem marked_rectangle_of_crossings (h Q : R3 ≃ₜ R3) {r : ℝ} (hr : 0 < r)
    (left : ⇑Q =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x))
    (right : ⇑Q =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x))
    (polygon : TraceFormulasOn (fun t : ℝ => Q (axialPoint t)) (Icc (-1) 1))
    (cross : ∀ x ∈ modelRectangle, ‖h.symm (Q x)‖ = r → ‖x‖ = 1) :
    Nonempty (MarkedRectangleAt h r) := by
  have sides := rectangle_crossing_sides (fun x => ‖h.symm (Q x)‖)
    (h.symm.continuous.comp Q.continuous).norm hr (by
      filter_upwards [right] with x eq
      rw [eq,h.symm_apply_apply,norm_smul,Real.norm_of_nonneg hr.le]) cross
  exact ⟨⟨Q,left,right,polygon,sides.1,sides.2⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
