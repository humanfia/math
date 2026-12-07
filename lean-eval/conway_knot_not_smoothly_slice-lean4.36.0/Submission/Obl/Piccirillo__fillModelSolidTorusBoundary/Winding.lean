import Submission.Lib.SolidTorusSlopes
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Boundary
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Collar

/-! The longitudinal projection extends across the meridian disk and therefore
annihilates the meridian in the winding matrix of a boundary action. -/

noncomputable section
namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Metric LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
open Submission.Lib.SolidTorusSlopes (Angle Torus squareParam boundaryPoint IsBoundaryAction slope)

def includeSquare (w : Square) : Disk := ⟨w.val, sphere_subset_closedBall w.property⟩

theorem boundaryPoint_coordinates (z : Torus) :
    boundaryPoint z = coordinates.symm (squareParam z.1, includeSquare (squareParam z.2)) := rfl

theorem boundaryPoint_rimPoint (z : Torus) :
    boundaryPoint z = rimPoint (squareParam z.1, squareParam z.2) := by
  rw [boundaryPoint_coordinates, rimPoint]
  apply congrArg coordinates.symm
  refine Prod.ext rfl (Subtype.ext ?_)
  change (squareParam z.2).val = (1 : ℝ) • (squareParam z.2).val
  rw [one_smul]

def boundaryChart : Torus ≃ₜ {x : tube // x.val ∈ frontier tube} := by
  let j (z : Torus) : {x : tube // x.val ∈ frontier tube} :=
    ⟨boundaryPoint z, boundaryPoint_rimPoint z ▸ rimPoint_frontier _⟩
  have hi : Function.Injective j := by
    intro a b h
    have h₁ := congrArg (fun q : {x : tube // x.val ∈ frontier tube} => coordinates q.val) h
    change coordinates (boundaryPoint a) = coordinates (boundaryPoint b) at h₁
    simp only [boundaryPoint_coordinates, Homeomorph.apply_symm_apply] at h₁
    exact Prod.ext (squareParam.injective (congrArg Prod.fst h₁))
      (squareParam.injective (Subtype.ext (congrArg (fun p : Square × Disk => p.2.val) h₁)))
  have hs : Function.Surjective j := by
    rintro ⟨x,hx⟩
    obtain ⟨⟨a,b⟩, hab⟩ := exists_rimPoint x hx
    refine ⟨(squareParam.symm a, squareParam.symm b), Subtype.ext ?_⟩
    simpa only [j, boundaryPoint_rimPoint, Homeomorph.apply_symm_apply] using hab
  have hc : Continuous j := by
    apply Continuous.subtype_mk
    change Continuous (fun z : Torus => coordinates.symm (squareParam z.1, includeSquare (squareParam z.2)))
    apply coordinates.symm.continuous.comp
    refine (squareParam.continuous.comp continuous_fst).prodMk ?_
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (squareParam.continuous.comp continuous_snd)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j ⟨hi,hs⟩) hc

theorem exists_boundary_action (u : tube ≃ₜ tube) :
    ∃ b : Torus ≃ₜ Torus, IsBoundaryAction u b := by
  let h := u.subtype (p := fun x => x.val ∈ frontier tube) (q := fun x => x.val ∈ frontier tube)
    (frontier_iff u)
  let b := (boundaryChart.trans h).trans boundaryChart.symm
  refine ⟨b, fun z => ?_⟩
  exact congrArg Subtype.val (boundaryChart.apply_symm_apply (h (boundaryChart z))).symm

private abbrev angleCircle : Angle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
private abbrev circles : Torus ≃ₜ Circle × Circle := angleCircle.prodCongr angleCircle

private def mixDisk (t : unitInterval) (x y : Square) : Disk :=
  ⟨AffineMap.lineMap x.val y.val (t : ℝ), (convex_closedBall (0 : Plane) 1).lineMap_mem
    (sphere_subset_closedBall x.property) (sphere_subset_closedBall y.property) t.property⟩

private theorem fst_homotopic (u : tube ≃ₜ tube) (b : Torus ≃ₜ Torus) (hb : IsBoundaryAction u b) :
    let f := (circles.symm.trans b).trans circles
    (ContinuousMap.fst.comp (f : C(Circle × Circle, Circle × Circle))).Homotopic
      ((ContinuousMap.fst.comp (f : C(Circle × Circle, Circle × Circle))).comp baseOnly) := by
  let q := angleCircle.symm.trans squareParam
  let J (t : unitInterval) (z : Circle × Circle) : tube :=
    coordinates.symm (q z.1, mixDisk t (q z.2) (q 1))
  let p (x : tube) := q.symm (coordinates x).1
  have hc : Continuous (fun v : unitInterval × (Circle × Circle) => J v.1 v.2) := by
    apply coordinates.symm.continuous.comp
    refine (q.continuous.comp (continuous_fst.comp continuous_snd)).prodMk ?_
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have hq := (continuous_subtype_val.comp q.continuous).comp
      (continuous_snd.comp (continuous_snd (X := unitInterval) (Y := Circle × Circle)))
    exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_const.sub hq)).add hq
  have h0 (z : Circle × Circle) : J 0 z = boundaryPoint (circles.symm z) := by
    rw [boundaryPoint_coordinates]
    apply congrArg coordinates.symm
    refine Prod.ext rfl (Subtype.ext ?_)
    exact AffineMap.lineMap_apply_zero _ _
  have h1 (z : Circle × Circle) : J 1 z = boundaryPoint (circles.symm (baseOnly z)) := by
    rw [boundaryPoint_coordinates]
    apply congrArg coordinates.symm
    refine Prod.ext rfl (Subtype.ext ?_)
    exact AffineMap.lineMap_apply_one _ _
  have hpb (z : Torus) : p (u (boundaryPoint z)) = (circles (b z)).1 := by
    rw [hb z]
    unfold p
    rw [boundaryPoint_coordinates, Homeomorph.apply_symm_apply]
    change angleCircle (squareParam.symm (squareParam _)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine ⟨{ toFun := fun v => p (u (J v.1 v.2))
            continuous_toFun := q.symm.continuous.comp
              ((coordinates.continuous.fst).comp (u.continuous.comp hc))
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · rw [h0]; exact hpb _
  · rw [h1]; exact hpb _

/-- The boundary winding matrix has unit longitudinal and meridional coefficients
on its diagonal and an arbitrary integral meridional twist. -/
theorem winding_of_action (u : tube ≃ₜ tube) (b : Torus ≃ₜ Torus) (hb : IsBoundaryAction u b) :
    ∃ (e d : ℤˣ) (k : ℤ), (slope e d k).Homotopic (b : C(Torus,Torus)) := by
  let f := (circles.symm.trans b).trans circles
  obtain ⟨e,d,k,hf⟩ := triangular_homotopic f (fst_homotopic u b hb)
  have h := (ContinuousMap.Homotopic.refl (circles.symm : C(Circle × Circle,Torus))).comp
    (hf.comp (.refl (circles : C(Torus,Circle × Circle))))
  have heq : (circles.symm : C(Circle × Circle,Torus)).comp
      ((linearMap e 0 k d).comp (circles : C(Torus,Circle × Circle))) = slope e d k := by
    ext1 z
    apply circles.injective
    simp only [ContinuousMap.comp_apply]
    apply Prod.ext <;>
      simp [circles, angleCircle, linearMap, character, Submission.Lib.SolidTorusSlopes.slope, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_zsmul, AddCircle.toCircle_add]
  rw [heq] at h
  refine ⟨e,d,k,?_⟩
  convert h using 1
  ext1 z
  change b z = circles.symm (circles (b (circles.symm (circles z))))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
