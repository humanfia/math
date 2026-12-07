import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialFlattening
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PoleSupport

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

open Submission.Obl.Piccirillo__collarTriangulatedRegion

private theorem compact_axial_commutator (P : R3 ≃ₜ R3) (fix : EqOn P id (range axialPoint))
    (tip : ⇑P =ᶠ[𝓝 (axialPoint 1)] id) :
    ∃ W : R3 ≃ₜ R3, SupportedIn W univ ∧ EqOn W id (range axialPoint) ∧ ⇑W =ᶠ[𝓝 0] P := by
  let V := ℝ ∙ axialPoint 1
  have line : (V : Set R3) = range axialPoint := by
    ext x
    change x ∈ ℝ ∙ axialPoint 1 ↔ _
    rw [Submodule.mem_span_singleton]
    simp only [axial_smul,mul_one]
    rfl
  obtain ⟨W,K,cK,off,fixed,near⟩ := compact_realization V P (line.symm ▸ fix)
    (Submodule.subset_span (mem_singleton _)) tip
  exact ⟨W,⟨K,cK,subset_univ _,off⟩,line ▸ fixed,near⟩

-- Adapted from same-tree o154/x0408, AxialCone.lean at 83f768c.
theorem reduce_axial_cone (M : R3 ≃ₜ R3) (cM : AffineCharts M)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x) (axis : EqOn M id (range axialPoint)) :
    ∃ (B : R3 ≃ₗ[ℝ] R3) (W : R3 ≃ₜ R3), B (axialPoint 1) = axialPoint 1 ∧
      SupportedIn W univ ∧ EqOn W id (range axialPoint) ∧ ∀ᶠ x in 𝓝 (0:R3), M x = B (W x) := by
  let v := axialPoint 1
  have nv : v ≠ 0 := by intro e; have h := congrArg (fun x : R3 => x 1) e; norm_num [v,axialPoint] at h
  have sm (t : ℝ) : t • v = axialPoint t := (axial_smul t 1).trans (by rw [mul_one])
  obtain ⟨Q,B,_,bv,pos,root,tip,neg⟩ := flatten_on_ray_relative M cM hom v nv (axis (mem_range_self 1))
  have fixed (t : ℝ) : Q (t • v) = t • v :=
    (le_total 0 t).elim (pos t) (fun ht => neg t ht (axis (sm t ▸ mem_range_self t)))
  let b := B.toContinuousLinearEquiv.toHomeomorph
  let P := Q.trans b.symm
  have pline : EqOn P id (range axialPoint) := by
    rintro _ ⟨t,rfl⟩
    change b.symm (Q (axialPoint t)) = axialPoint t
    rw [←sm,fixed]
    apply b.symm_apply_eq.mpr
    change t • v = B (t • v)
    rw [map_smul,bv]
  have ptip : ⇑P =ᶠ[𝓝 v] id := tip.mono fun x hx => b.symm_apply_eq.mpr hx
  obtain ⟨W,sW,lW,near⟩ := compact_axial_commutator P pline ptip
  refine ⟨B,W,bv,sW,lW,?_⟩
  filter_upwards [near,root] with x hx hq
  change W x = b.symm (Q x) at hx
  rw [hx,←show ∀ y, b y = B y from fun _ => rfl,b.apply_symm_apply,hq]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
