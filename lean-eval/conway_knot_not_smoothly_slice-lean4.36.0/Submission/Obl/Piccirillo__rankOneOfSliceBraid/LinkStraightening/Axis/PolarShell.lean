-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarShell.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MarkedZeroFiber
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.GenericRay
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CapCompression
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.NormalizedTrace

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

noncomputable def axisNormal : R3 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 2))

theorem axisNormal_zero_iff (x : R3) : axisNormal x = 0 ↔ x ∈ range axialPoint := by
  rw [axial_mem]
  exact ⟨fun e => ⟨congrArg Complex.re e,congrArg Complex.im e⟩,fun h => Complex.ext h.1 h.2⟩

def radialShell (d : ℝ) : Set R3 := {x | ‖x‖ ∈ Icc (1-d) (1+d)}

theorem radialShell_compact (d : ℝ) : IsCompact (radialShell d) := by
  have sub : radialShell d ⊆ closedBall 0 (1+d) := fun x hx => by
    simpa only [mem_closedBall,dist_zero_right] using hx.2
  exact (isCompact_closedBall (0:R3) _).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) sub

theorem shell_inverse_PL_on_axis (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∀ x ∈ radialShell d, axisNormal x = 0 → PLAt h.symm (h x) := by
  have ca : Continuous axialPoint := by
    have eq : axialPoint = (fun t : ℝ => t • axialPoint 1) := funext (fun t => by simp [axial_smul])
    rw [eq]; fun_prop
  let U := (h ∘ axialPoint) ⁻¹' {y | PLAt h.symm y}
  have oU : IsOpen U := (isOpen_PLAt _).preimage (h.continuous.comp ca)
  obtain ⟨l,hl,left⟩ := Metric.isOpen_iff.mp oU (-1) (inverse_PLAt neg)
  obtain ⟨r,hr,right⟩ := Metric.isOpen_iff.mp oU 1 (inverse_PLAt pos)
  obtain ⟨d,hd,dlt⟩ := exists_between (lt_min (lt_min hl hr) zero_lt_one)
  have bnd := lt_min_iff.mp dlt
  refine ⟨d,⟨hd,bnd.2⟩,fun x hx on => ?_⟩
  obtain ⟨t,rfl⟩ := (axisNormal_zero_iff _).mp on
  change ‖axialPoint t‖ ∈ Icc (1-d) (1+d) at hx
  rw [axial_norm] at hx
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at hx
    apply right
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2,(lt_min_iff.mp bnd.1).2]
  · rw [abs_of_neg (lt_of_not_ge ht)] at hx
    apply left
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2,(lt_min_iff.mp bnd.1).1]

/-- On a spherical shell through the marked poles, a single global PL pair
has exactly the original polar axis as its zero set. The angular half-plane
of a suitable slope has ambient PL plane charts everywhere away from these
two boundary intervals, and the original normal coordinates near them. -/
theorem polar_shell_ray (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1))) (pos : PLAt h (axialPoint 1)) :
    ∃ (d s : ℝ) (q : R3 → ℂ), d ∈ Ioo 0 1 ∧ Continuous q ∧ Formulas q ∧
      (∀ x ∈ radialShell d, (q (h x) = 0 ↔ x ∈ range axialPoint) ∧
        (x ∈ range axialPoint → q =ᶠ[𝓝 (h x)] axisNormal ∘ h.symm)) ∧
      ∀ y : R3, q y ≠ 0 → rayHeight s (q y) = 0 →
        ∃ (G : R3 ≃ₜ R3) (L : R3 →ᵃ[ℝ] ℝ) (v : R3),
          AffineCharts G ∧ G y = y ∧ L y = 0 ∧ L.linear v = 1 ∧
          (rayHeight s ∘ q) ∘ G =ᶠ[𝓝 y] L := by
  obtain ⟨d,bd,good⟩ := shell_inverse_PL_on_axis h neg pos
  obtain ⟨q,cq,Fq,marked⟩ := preserve_normal_zero_fiber h.symm h.symm.continuous axisNormal
    ((radialShell_compact d).image h.continuous) (by
      rintro _ ⟨x,hx,rfl⟩ z
      exact good x hx (by simpa only [h.symm_apply_apply] using z))
  obtain ⟨s,charts⟩ := generic_ray_plane_charts q cq Fq
  refine ⟨d,s,q,bd,cq,Fq,fun x hx => ?_,charts⟩
  obtain ⟨eq,near⟩ := marked _ (mem_image_of_mem h hx)
  simpa only [h.symm_apply_apply,axisNormal_zero_iff] using And.intro eq near

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
