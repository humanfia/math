-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MarkedPolygon.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.AffineMarks
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Polyline

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

/-- A polygonal trace and both ambient PL pole germs of the same
homeomorphism extend together to a global piecewise affine homeomorphism. -/
theorem extend_marked_polygon (a b : R3) (ne : a ≠ b) (h : R3 ≃ₜ R3)
    (pa : PLAt h a) (pb : PLAt h b)
    (trace : TraceFormulasOn (h ∘ AffineMap.lineMap a b) (Icc 0 1)) :
    ∃ (P : R3 ≃ₜ R3) (U : Set R3), AffineCharts P ∧ EqOn P h (segment ℝ a b) ∧
      IsOpen U ∧ a ∈ U ∧ b ∈ U ∧ EqOn P h U := by
  let γ := AffineMap.lineMap (k := ℝ) a b
  let c (t : ℝ) := max 0 (min t 1)
  have cc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc (t : ℝ) : c t ∈ Icc 0 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  have keep {t : ℝ} (ht : t ∈ Icc 0 1) : c t = t := by simp [c,min_eq_left ht.2,max_eq_right ht.1]
  have pc : Formulas c := (Formulas.const 0).max (Formulas.id.min (Formulas.const 1))
  let f := (h ∘ γ) ∘ c
  have inj : InjOn f (Icc 0 1) := by
    intro s hs t ht eq
    change h (γ (c s)) = h (γ (c t)) at eq
    rw [keep hs,keep ht] at eq
    exact AffineMap.lineMap_injective ℝ ne (h.injective eq)
  obtain ⟨M,cM,matchTrace⟩ := extend_free_polygonal_arc a b ne f
    ((h.continuous.comp γ.continuous_of_finiteDimensional).comp cc) (trace.comp pc hc) inj
  have onSeg : EqOn M h (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    exact (matchTrace t ht).trans (congrArg (h ∘ γ) (keep ht))
  let j := h.trans M.symm
  have fixed : EqOn j id (segment ℝ a b) := fun x hx => M.symm_apply_eq.mpr (onSeg hx).symm
  obtain ⟨F,hF⟩ := cM.backward
  have localInv (x : R3) : HasAffineFormulasAt M.symm x := ⟨F,Eventually.of_forall hF⟩
  obtain ⟨Q,cQ,Qfix,Qa,Qb⟩ := extend_both_pole_germs a b ne j fixed
    ((localInv _).comp pa h.continuous.continuousAt) ((localInv _).comp pb h.continuous.continuousAt)
  let P := Q.trans M
  have agrees {x : R3} (hx : Q x = j x) : P x = h x := M.toEquiv.eq_symm_apply.mp hx
  let U := interior {x | P x = h x}
  exact ⟨P,U,cQ.trans cM,fun x hx => (congrArg M (Qfix hx)).trans (onSeg hx),isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (Qa.mono fun _ => agrees),
    mem_interior_iff_mem_nhds.mpr (Qb.mono fun _ => agrees),fun _ hx => interior_subset hx⟩

/-- The marked extension in the scalar parametrization of a diameter. -/
theorem extend_marked_diameter (v : R3) (h : R3 ≃ₜ R3) (hv : ‖v‖ = 1)
    (plNeg : PLAt h (-v)) (plPos : PLAt h v)
    (trace : TraceFormulasOn (fun t : ℝ => h (t • v)) (Icc (-1) 1)) :
    ∃ (P : R3 ≃ₜ R3) (U : Set R3), Formulas P ∧
      (∀ t ∈ Icc (-1:ℝ) 1, P (t • v) = h (t • v)) ∧
      IsOpen U ∧ -v ∈ U ∧ v ∈ U ∧ EqOn P h U := by
  classical
  have nv : v ≠ 0 := fun e => one_ne_zero (hv.symm.trans (e ▸ norm_zero))
  have ne : -v ≠ v := by
    intro e
    have bad := smul_left_injective ℝ nv (show (-1:ℝ) • v = 1 • v by simpa using e)
    norm_num at bad
  let ρ := AffineMap.lineMap (k := ℝ) (-1:ℝ) 1
  have ρt (t : ℝ) : ρ t = 2*t-1 := by simp [ρ,AffineMap.lineMap_apply_ring]; ring
  have line (t : ℝ) : AffineMap.lineMap (-v) v t = (ρ t) • v := by
    rw [AffineMap.lineMap_apply_module',ρt]; module
  obtain ⟨F,sel⟩ := trace
  have poly : TraceFormulasOn (h ∘ AffineMap.lineMap (-v) v) (Icc 0 1) := by
    refine ⟨F.image (fun A => A.comp ρ), fun t ht => ?_⟩
    have rt : ρ t ∈ Icc (-1:ℝ) 1 := by rw [ρt]; constructor <;> linarith [ht.1,ht.2]
    obtain ⟨A,hA,eq⟩ := sel _ rt
    exact ⟨_,Finset.mem_image_of_mem _ hA,(congrArg h (line t)).trans eq⟩
  obtain ⟨P,U,cP,same,oU,u₀,u₁,ends⟩ := extend_marked_polygon (-v) v ne h plNeg plPos poly
  refine ⟨P,U,cP.forward,fun t ht => same ?_,oU,u₀,u₁,ends⟩
  have et : ρ ((t+1)/2) = t := by rw [ρt]; ring
  rw [← et,← line]
  exact lineMap_mem_segment ℝ _ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
