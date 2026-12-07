import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Filling

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Quaternion LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Obl.Piccirillo__existsZeroFraming
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (period period_pos)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain)
open scoped Topology ContinuousMap ContDiff unitInterval

noncomputable section

local instance : Fact (0 < period) := ⟨period_pos⟩

private theorem core_injective (J : Knot) : Injective (core J) := by
  intro x y e
  let r := AddCircle.equivIco period 0
  have rep (z : Clock) : ((r z).val : Clock) = z := AddCircle.coe_equivIco
  apply r.injective
  apply Subtype.ext
  apply J.injOn (by simpa only [zero_add] using (r x).property)
    (by simpa only [zero_add] using (r y).property)
  simpa only [← core_coe,rep] using e

namespace TubeData

variable {J : Knot} {u v : Tube}

/-- The inverse coordinates identify the geometric clock on the core with
the boundary parameter of the tube. -/
theorem clock_homeo (d : TubeData J v) (hv : IsZeroFraming J v) :
    ∃ e : Clock ≃ₜ circle1, ∀ x, (e x).val = d.clock x := by
  let c (x : Clock) : circle1 := ⟨d.clock x,d.clock_mem x⟩
  have ci : Injective c := by
    intro x y eq
    apply core_injective J
    rw [← d.mark x,← d.mark y,show d.clock x = d.clock y from congrArg Subtype.val eq]
  have cs : Surjective c := by
    intro p
    have h : v (p.val,0) ∈ (fun z => v (z,0)) '' circle1 := ⟨p.val,p.2,rfl⟩
    rw [hv.2.2.2.1] at h
    obtain ⟨s,hs⟩ := h
    have eq := congrArg d.q hs
    rw [← core_coe,d.at_core,d.left_inv (show (p.val,0) ∈ tubeDomain from ⟨p.2,by
      change radius 0 < 2; rw [radius_zero]; norm_num⟩)] at eq
    exact ⟨s,Subtype.ext (congrArg Prod.fst eq)⟩
  let e := Equiv.ofBijective c ⟨ci,cs⟩
  have ce : Continuous e := d.clock.continuous.subtype_mk _
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

private def column (d : TubeData J u) : C(Clock,ℍ) :=
  ⟨fun x => quatOf (d.W (0,x)),quatOf.continuous.comp (d.W.continuous.comp
    (continuous_const.prodMk continuous_id))⟩

private theorem column_ne (d : TubeData J u) (hu : IsZeroFraming J u) (x : Clock) : d.column x ≠ 0 := by
  intro e
  have h : d.quotient x (d.column x) = 1 := d.normal_first hu x
  simp_all only [map_zero,zero_ne_one]

private theorem unitQ_column (q : ℍ) :
    unitQ (-((1/2 : ℝ) • q)) = -(‖q‖⁻¹ • q) := by
  rw [← smul_neg,unitQ_smul_pos (by norm_num : (0:ℝ) < 1/2)]
  simp only [unitQ,norm_neg,smul_neg]

/-- In the spatial normal coordinates of one zero-framing, the other has
first column with a continuous logarithm along the geometric knot clock. -/
theorem column_log (a : TubeData J u) (b : TubeData J v)
    (hu : IsZeroFraming J u) (hv : IsZeroFraming J v) :
    ∃ l : C(Clock,ℂ), ∀ x, (l x).exp = a.quotient x (b.column x) := by
  obtain ⟨A,hA⟩ := a.resolution_exists hu
  obtain ⟨B,hB⟩ := b.resolution_exists hv
  obtain ⟨l,hl⟩ := compare_resolutions _ B A a.quotient (a.quotient_ker hu)
  have cn {t : Tube} (d : TubeData J t) (ht : IsZeroFraming J t) :
      Continuous (fun x => Real.log ‖d.column x‖) :=
    d.column.continuous.norm.log (fun x => norm_ne_zero_iff.mpr (d.column_ne ht x))
  let c (x : Clock) := Real.log ‖b.column x‖ - Real.log ‖a.column x‖
  refine ⟨⟨fun x => l x + (c x : ℂ), l.continuous.add
    (Complex.continuous_ofReal.comp ((cn b hv).sub (cn a hu)))⟩, fun x => ?_⟩
  have eq := hl x
  dsimp only at eq
  rw [hA,hB,unitQ_column,unitQ_column,map_neg,map_neg,map_smul,map_smul,a.normal_first hu] at eq
  change -((‖b.column x‖⁻¹ : ℝ) • a.quotient x (b.column x)) =
    (l x).exp * -((‖a.column x‖⁻¹ : ℝ) • (1:ℂ)) at eq
  have na := norm_pos_iff.mpr (a.column_ne hu x)
  have nb := norm_pos_iff.mpr (b.column_ne hv x)
  change (l x + (Real.log ‖b.column x‖ - Real.log ‖a.column x‖ : ℝ)).exp = _
  rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_sub,Real.exp_log nb,Real.exp_log na,Complex.ofReal_div]
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_one,mul_neg,neg_inj] at eq
  field_simp [Complex.ofReal_ne_zero.mpr na.ne',Complex.ofReal_ne_zero.mpr nb.ne'] at eq ⊢
  linear_combination -eq

end TubeData

/-- A continuous logarithm of the normal transition in any smooth spatial
inverse chart of the first tube. -/
theorem transition_logarithm (J : Knot) (u v : Tube) (hu : IsZeroFraming J u)
    (hv : IsZeroFraming J v) (q : R3 → Plane × Plane)
    (sq : ∀ x ∈ u '' (circle1 ×ˢ {w : Plane | radius w < 2}), ContDiffAt ℝ ∞ q x)
    (iq : LeftInvOn q u (circle1 ×ˢ {w : Plane | radius w < 2})) :
    ∃ l : C(circle1,ℂ), ∀ p : circle1, (l p).exp = Complex.equivRealProdCLM.symm
      (fderiv ℝ (fun w : Plane => (q (v (p.val,w))).2) 0 (1,0)) := by
  obtain ⟨a₀⟩ := tubeData_exists hu
  obtain ⟨b⟩ := tubeData_exists hv
  let a : TubeData J u := { a₀ with q := q, q_smooth := sq, left_inv := iq }
  obtain ⟨l,hl⟩ := a.column_log b hu hv
  obtain ⟨e,he⟩ := b.clock_homeo hv
  refine ⟨⟨fun p => l (e.symm p), l.continuous.comp e.symm.continuous⟩, ?_⟩
  intro p
  obtain ⟨x,rfl⟩ := e.surjective p
  change (l (e.symm (e x))).exp = _
  rw [e.symm_apply_apply,hl,he]
  have dq : DifferentiableAt ℝ q (b.fiber x 0) := by
    change DifferentiableAt ℝ q (v (b.clock x,0))
    rw [b.mark]
    exact (sq _ (a.core_inside x)).differentiableAt (by decide)
  have df := (dq.hasFDerivAt.snd.comp 0 ((b.fiber_smooth hv x).differentiableAt (by decide)).hasFDerivAt).fderiv
  change Complex.equivRealProdCLM.symm (a.normalCoord (core J x) (vecOf (quatOf (b.W (0,x))))) =
    Complex.equivRealProdCLM.symm (fderiv ℝ (fun w => (q (b.fiber x w)).2) 0 (1,0))
  rw [vec_quat,b.fiber_first hv]
  apply congrArg Complex.equivRealProdCLM.symm
  change _ = fderiv ℝ ((fun z => (q z).2) ∘ b.fiber x) 0 (1,0)
  rw [df]
  change (fderiv ℝ q (core J x) _).2 = (fderiv ℝ q (b.fiber x 0) _).2
  rw [show b.fiber x 0 = core J x from b.mark x]
  rfl

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
