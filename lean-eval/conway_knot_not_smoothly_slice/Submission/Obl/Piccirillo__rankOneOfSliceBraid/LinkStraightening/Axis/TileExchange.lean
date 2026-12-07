-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TileExchange.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MarkedPlaneDisk
import Submission.Lib.KirbyIsotopy.Triangle

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open _root_.Schoenflies.Plane (closedSquare)

noncomputable section

/-- The copy of a planar set at height zero in an ambient product chart. -/
def sheet (chart : R3 ≃ₜ Plane × ℝ) (p : Plane) : R3 := chart.symm (p,0)

private def coords : R3 ≃ₜ Plane × ℝ where
  toFun x := (_root_.Schoenflies.Plane.mk (x 0) (x 1),x 2)
  invFun v := !₂[v.1 0,v.1 1,v.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv v := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact (EuclideanSpace.proj _).continuous
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((EuclideanSpace.proj _).continuous).comp continuous_fst
    · exact ((EuclideanSpace.proj _).continuous).comp continuous_fst
    · exact continuous_snd

private def liftPlane : Plane →ₗ[ℝ] R3 where
  toFun := sheet coords
  map_add' x y := by ext i; fin_cases i <;> simp [sheet,coords]
  map_smul' t x := by ext i; fin_cases i <;> simp [sheet,coords]

private def atOne (I : TopAmbientIsotopy) : R3 ≃ₜ R3 :=
  ⟨⟨I.H 1,I.Hinv 1,I.inv_left 1,I.inv_right 1⟩,
    I.continuous.comp (.prodMk_right 1),I.continuous_inv.comp (.prodMk_right 1)⟩

private theorem push_corner {Q : Set R3} (closed : IsClosed Q)
    (meet : Q ∩ liftPlane '' closedSquare 0 1 ⊆ {liftPlane cornerNE,liftPlane cornerSW})
    (c : Plane) (hc : c ∈ closedSquare 0 1) (H : R3 →L[ℝ] ℝ)
    (zero : H (liftPlane cornerSW-liftPlane cornerNE) = 0)
    (one : H (liftPlane c-liftPlane cornerNE) = 1) :
    ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧
      e '' segment ℝ (liftPlane cornerNE) (liftPlane cornerSW) =
        liftPlane '' (segment ℝ cornerNE c ∪ segment ℝ c cornerSW) := by
  let K : R3 →L[ℝ] ℝ := (-1/2 : ℝ) • EuclideanSpace.proj 0
  have hk : K (liftPlane cornerSW-liftPlane cornerNE) = 1 := by
    change (-1/2 : ℝ) * (-1-1) = 1
    norm_num
  have convex : Convex ℝ (liftPlane '' closedSquare 0 1) :=
    (_root_.Schoenflies.Plane.convex_closedSquare 0 1).linear_image liftPlane
  have insideSq : convexHull ℝ ({liftPlane cornerNE,liftPlane cornerSW,liftPlane c} : Set R3) ⊆
      liftPlane '' closedSquare 0 1 := by
    apply convexHull_min _ convex
    apply insert_subset (mem_image_of_mem _ (modelCurve_subset_closedSquare cornerNE_mem_modelCurve))
    apply insert_subset _ (singleton_subset_iff.mpr (mem_image_of_mem _ hc))
    apply mem_image_of_mem _ (modelCurve_subset_closedSquare _)
    rw [modelCurve_eq_sides]
    exact Or.inl isArcBetween_upperSides.right_mem
  obtain ⟨I,img,fix⟩ := Submission.Lib.KirbyIsotopy.triangle_isotopy _ _ _ K H hk zero one closed
    (fun x hx => meet ⟨hx.1,insideSq hx.2⟩)
  refine ⟨atOne I,fix 1,?_⟩
  change I.H 1 '' _ = _
  rw [img,image_union,show liftPlane '' segment ℝ cornerNE c = _ from
    image_segment ℝ liftPlane.toAffineMap cornerNE c,
    show liftPlane '' segment ℝ c cornerSW = _ from image_segment ℝ liftPlane.toAffineMap c cornerSW]
  rfl

private theorem exchange_square {Q : Set R3} (closed : IsClosed Q)
    (meet : Q ∩ liftPlane '' closedSquare 0 1 ⊆ {liftPlane cornerNE,liftPlane cornerSW}) :
    ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧
      e '' (liftPlane '' (sideTop ∪ sideLeft)) = liftPlane '' (sideBottom ∪ sideRight) := by
  let H : R3 →L[ℝ] ℝ := (1/2 : ℝ) • (EuclideanSpace.proj 1 - EuclideanSpace.proj 0)
  have zero : H (liftPlane cornerSW-liftPlane cornerNE) = 0 := by
    change (1/2 : ℝ) * ((-1-1)-(-1-1)) = 0
    norm_num
  have upper : H (liftPlane cornerNW-liftPlane cornerNE) = 1 := by
    change (1/2 : ℝ) * ((1-1)-(-1-1)) = 1
    norm_num
  have lower : (-H) (liftPlane cornerSE-liftPlane cornerNE) = 1 := by
    change -((1/2 : ℝ) * ((-1-1)-(1-1))) = 1
    norm_num
  have nw : cornerNW ∈ closedSquare 0 1 := by
    apply modelCurve_subset_closedSquare
    rw [modelCurve_eq_sides]
    exact Or.inl (Or.inl isArcBetween_sideTop.right_mem)
  have se : cornerSE ∈ closedSquare 0 1 := by
    apply modelCurve_subset_closedSquare
    rw [modelCurve_eq_sides]
    exact Or.inr (Or.inl isArcBetween_sideBottom.right_mem)
  obtain ⟨u,fu,iu⟩ := push_corner closed meet cornerNW nw H zero upper
  obtain ⟨v,fv,iv⟩ := push_corner closed meet cornerSE se (-H) (by rw [neg_apply,zero,neg_zero]) lower
  refine ⟨u.symm.trans v,fun x hx => ?_,?_⟩
  · change v (u.symm x) = x
    rw [show u.symm x = x from u.symm_apply_eq.mpr (fu hx).symm]
    exact fv hx
  · change (v ∘ u.symm) '' (liftPlane '' (segment ℝ cornerNE cornerNW ∪ segment ℝ cornerNW cornerSW)) = _
    rw [image_comp,← iu]
    rw [(show Function.LeftInverse u.symm u from u.symm_apply_apply).image_image,iv]
    rw [sideBottom,sideRight,segment_symm ℝ cornerSE cornerSW,segment_symm ℝ cornerNE cornerSE,union_comm]

/-- The two boundary arcs of a Jordan disk in a coordinate plane are related
by an ambient homeomorphism fixing both ends and every point of a closed
obstacle that meets the disk only at those ends. -/
theorem exchange (chart : R3 ≃ₜ Plane × ℝ) {A B : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) (hB : IsArcBetween B q p)
    (common : ∀ z ∈ A, z ∈ B → z = p ∨ z = q) {Q : Set R3} (closed : IsClosed Q)
    (meet : Q ∩ sheet chart '' ((A ∪ B) ∪ inside (A ∪ B)) ⊆ {sheet chart p,sheet chart q}) :
    ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧ e (sheet chart p) = sheet chart p ∧
      e (sheet chart q) = sheet chart q ∧ e '' (sheet chart '' A) = sheet chart '' B := by
  obtain ⟨j,hp,hq,hU,hV,hD⟩ := MarkedPlaneDisk.marked_square hA hB common
  let F := (coords.trans (j.prodCongr (Homeomorph.refl ℝ))).trans chart.symm
  have base (x : Plane) : F (liftPlane x) = sheet chart (j x) := by
    change chart.symm (j (coords (coords.symm (x,0))).1, (coords (coords.symm (x,0))).2) = _
    rw [coords.apply_symm_apply]
    rfl
  have img (S : Set Plane) : F '' (liftPlane '' S) = sheet chart '' (j '' S) := by
    rw [image_image,image_image]
    exact image_congr (fun _ _ => base _)
  let a := sheet chart p
  let b := sheet chart q
  have fa : F (liftPlane cornerNE) = a := (base _).trans (congrArg _ hp)
  have fb : F (liftPlane cornerSW) = b := (base _).trans (congrArg _ hq)
  let C := Q ∪ ({a,b} : Set R3)
  have free : (F ⁻¹' C) ∩ liftPlane '' closedSquare 0 1 ⊆ {liftPlane cornerNE,liftPlane cornerSW} := by
    intro x hx
    have disk : F x ∈ sheet chart '' ((A ∪ B) ∪ inside (A ∪ B)) := by
      rw [← hD,← img]
      exact mem_image_of_mem _ hx.2
    have ends : F x ∈ ({a,b} : Set R3) := hx.1.elim (fun h => meet ⟨h,disk⟩) id
    rcases ends with ea | eb
    · exact Or.inl (F.injective (ea.trans fa.symm))
    · exact Or.inr (F.injective ((mem_singleton_iff.mp eb).trans fb.symm))
  obtain ⟨g,fix,swap⟩ := exchange_square ((closed.union ((finite_singleton b).insert a).isClosed).preimage F.continuous) free
  let e := (F.symm.trans g).trans F
  have fixed {y : R3} (hy : y ∈ C) : e y = y := by
    change F (g (F.symm y)) = y
    rw [show g (F.symm y) = F.symm y from fix (by simpa using hy : F.symm y ∈ F ⁻¹' C), F.apply_symm_apply]
  refine ⟨e,fun x hx => fixed (Or.inl hx),fixed (Or.inr (Or.inl rfl)),fixed (Or.inr (Or.inr rfl)),?_⟩
  rw [← hU,← img,← hV,← img]
  change (F ∘ g ∘ F.symm) '' _ = _
  rw [image_comp,image_comp,(show Function.LeftInverse F.symm F from F.symm_apply_apply).image_image,swap]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange
