-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/SectionMarking.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/SectionMarking.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SectionModel
import Submission.Lib.PolyhedralPairs

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Coordinates Plane)
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

private abbrev Elevation := Set.Icc (-1:ℝ) 1

private noncomputable def apex (z : Elevation) : Coordinates := if 0 ≤ z.val then (0,1) else (0,-1)

private theorem apex_mem (z : Elevation) : apex z ∈ sectionSolid := by
  unfold apex
  split
  · exact subset_convexHull ℝ _ (mem_range_self (0 : Fin 4) : sectionVertices 0 ∈ _)
  · exact subset_convexHull ℝ _ (mem_range_self (1 : Fin 4) : sectionVertices 1 ∈ _)

private noncomputable def width (z : Elevation) : ℝ := 1-|z.val|

private theorem width_mem (z : Elevation) : width z ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (abs_le.mpr z.2),sub_le_self _ (abs_nonneg _)⟩

private theorem cone_repr (w : Plane) (z : Elevation) :
    (width z • w,z.val) = apex z + width z • ((w,0)-apex z) := by
  rcases le_or_gt 0 z.val with hz | hz
  · simp [apex,width,hz,abs_of_nonneg hz,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk]
  · simp [apex,width,hz.not_ge,abs_of_neg hz,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk]

private noncomputable def coneProject (p : unitTriangle × Elevation) : sectionSolid :=
  ⟨(width p.2 • p.1.val,p.2.val),cone_repr _ _ ▸ (convex_convexHull ℝ _).add_smul_sub_mem
    (apex_mem p.2) (horizontal_mem p.1.2) (width_mem p.2)⟩

private theorem continuous_coneProject : Continuous coneProject := by
  apply Continuous.subtype_mk
  unfold width
  fun_prop

private theorem section_sum_bound {p : Coordinates} (hp : p ∈ sectionSolid) :
    p.1.1+p.1.2 ≤ 1-|p.2| := by
  let R := {u : Coordinates | u.1.1 + u.1.2 + u.2 ≤ 1 ∧ u.1.1 + u.1.2 - u.2 ≤ 1}
  have cv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    change (a*x.1.1+b*y.1.1)+(a*x.1.2+b*y.1.2)+(a*x.2+b*y.2) ≤ 1 ∧
      (a*x.1.1+b*y.1.1)+(a*x.1.2+b*y.1.2)-(a*x.2+b*y.2) ≤ 1
    have ⟨h₁,h₂⟩ := hx
    have ⟨h₃,h₄⟩ := hy
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₃ hb]
    · nlinarith [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left h₄ hb]
  have bds : sectionSolid ⊆ R := by
    apply convexHull_min _ cv
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [sectionVertices,R]
  have ⟨h₁,h₂⟩ := bds hp
  rcases le_or_gt 0 p.2 with hz | hz
  · rw [abs_of_nonneg hz]; linarith
  · rw [abs_of_neg hz]; linarith

private theorem surjective_coneProject : Surjective coneProject := by
  rintro ⟨⟨w,z⟩,hp⟩
  obtain ⟨hw,hz⟩ := section_bounds hp
  let t : Elevation := ⟨z,abs_le.mp hz⟩
  have total : w.1+w.2 ≤ width t := section_sum_bound hp
  rcases (width_mem t).1.eq_or_lt with zero | pos
  · have hw0 : w = 0 := by
      rw [← zero] at total
      exact Prod.ext (by change w.1 = 0; linarith [hw.1,hw.2.1])
        (by change w.2 = 0; linarith [hw.1,hw.2.1])
    refine ⟨(⟨0,by norm_num [unitTriangle]⟩,t),Subtype.ext ?_⟩
    change (width t • (0:Plane),z) = (w,z)
    rw [hw0,smul_zero]
  · have hin : (width t)⁻¹ • w ∈ unitTriangle := by
      change 0 ≤ (width t)⁻¹*w.1 ∧ 0 ≤ (width t)⁻¹*w.2 ∧ (width t)⁻¹*w.1+(width t)⁻¹*w.2 ≤ 1
      refine ⟨mul_nonneg (inv_nonneg.mpr pos.le) hw.1,mul_nonneg (inv_nonneg.mpr pos.le) hw.2.1,?_⟩
      rwa [← mul_add,← div_eq_inv_mul,div_le_one pos]
    refine ⟨(⟨_,hin⟩,t),Subtype.ext ?_⟩
    change (width t • ((width t)⁻¹ • w),z) = (w,z)
    rw [smul_inv_smul₀ pos.ne']

private theorem respects_fibers (d : unitTriangle ≃ₜ unitTriangle)
    {p u : unitTriangle × Elevation} (he : coneProject p = coneProject u) :
    coneProject (d p.1,p.2) = coneProject (d u.1,u.2) := by
  rcases p with ⟨w,z⟩
  rcases u with ⟨v,t⟩
  have ep := congrArg Subtype.val he
  have ez : z = t := Subtype.ext (congrArg Prod.snd ep)
  subst t
  by_cases hz : width z = 0
  · apply Subtype.ext
    change (width z • (d w).val,z.val) = (width z • (d v).val,z.val)
    rw [hz,zero_smul,zero_smul]
  · have eq : w = v := Subtype.ext (smul_right_injective _ hz (congrArg Prod.fst ep))
    rw [eq]

/-- Extend a reparametrization of the standard midsection to the entire tetrahedron
by coning it separately from the positive and negative vertices. -/
theorem extend_section_marking (d : unitTriangle ≃ₜ unitTriangle)
    (rim : ∀ w : unitTriangle, (w.val,(0:ℝ)) ∈ frontier sectionSolid → d w = w) :
    ∃ e : sectionSolid ≃ₜ sectionSolid, (∀ x : sectionSolid, x.val ∈ frontier sectionSolid → e x = x) ∧
      ∀ w : unitTriangle, (e ⟨(w.val,0),horizontal_mem w.2⟩).val = ((d w).val,0) := by
  let : CompactSpace unitTriangle := isCompact_iff_compactSpace.mp
    (unitTriangle_hull ▸ (finite_range _).isCompact_convexHull ℝ)
  have quotient : Topology.IsQuotientMap coneProject :=
    .of_surjective_continuous surjective_coneProject continuous_coneProject
  let lift (f : unitTriangle ≃ₜ unitTriangle) (x : sectionSolid) :=
    let p := surjInv surjective_coneProject x
    coneProject (f p.1,p.2)
  have map (f : unitTriangle ≃ₜ unitTriangle) (p : unitTriangle × Elevation) :
      lift f (coneProject p) = coneProject (f p.1,p.2) :=
    respects_fibers f (surjInv_eq surjective_coneProject _)
  have cont (f : unitTriangle ≃ₜ unitTriangle) : Continuous (lift f) := by
    apply quotient.continuous_iff.mpr
    have eq : lift f ∘ coneProject = fun p => coneProject (f p.1,p.2) := funext (map f)
    rw [eq]
    exact continuous_coneProject.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  have inv (f : unitTriangle ≃ₜ unitTriangle) : LeftInverse (lift f.symm) (lift f) := by
    intro x
    obtain ⟨⟨w,t⟩,rfl⟩ := surjective_coneProject x
    rw [map f (w,t),map f.symm (f w,t)]
    simp
  let e : sectionSolid ≃ₜ sectionSolid :=
    ⟨⟨lift d,lift d.symm,inv d,inv d.symm⟩,cont d,cont d.symm⟩
  refine ⟨e,?_,?_⟩
  · intro x outer
    obtain ⟨⟨w,t⟩,rfl⟩ := surjective_coneProject x
    change lift d (coneProject (w,t)) = _
    rw [map]
    by_cases hz : width t = 0
    · apply Subtype.ext
      change (width t • (d w).val,t.val) = (width t • w.val,t.val)
      rw [hz,zero_smul,zero_smul]
    · have houter : (w.val,(0:ℝ)) ∈ frontier sectionSolid := by
        refine ⟨subset_closure (horizontal_mem w.2),fun hi => outer.2 ?_⟩
        change (width t • w.val,t.val) ∈ interior sectionSolid
        rw [cone_repr]
        exact (convex_convexHull ℝ _).add_smul_sub_mem_interior (apex_mem t) hi
          ⟨lt_of_le_of_ne (width_mem t).1 (Ne.symm hz),(width_mem t).2⟩
      change coneProject (d w,t) = coneProject (w,t)
      rw [rim w houter]
  · intro w
    let z : Elevation := ⟨0,by norm_num⟩
    have base (v : unitTriangle) : coneProject (v,z) = ⟨(v.val,0),horizontal_mem v.2⟩ := by
      apply Subtype.ext
      simp [coneProject,width,z]
    change (lift d _).val = _
    rw [← base,map]
    exact congrArg Subtype.val (base (d w))

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
