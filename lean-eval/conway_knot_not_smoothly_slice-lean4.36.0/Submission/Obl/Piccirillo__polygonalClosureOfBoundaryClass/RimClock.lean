-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimOrientation
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes
import Submission.Lib.RibbonBoundary
import Submission.Lib.BraidedSurface

open LeanEval.KnotTheory Set Filter Function Metric Complex
open scoped ContDiff Topology Real

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.RibbonSurface Lib.BraidedSurface
open Piccirillo__exciseMinimaOfMorseDisk
  (center unitLen unitLen_pos planeDist planeDist_cont patchDisk patchDisk_mono patchDisk_nhds
   patchDisk_interior patchDisk_closed patchDisk_disjoint domain_iff rim_iff
   disk_iff_dist circle_iff_dist openDisk_iff_dist hole_affine)
open Piccirillo__planarRamificationCount (jac)

noncomputable section

/-- Boundary circles with their induced orientations and the same clocks as
the frozen family of spatial ribbon boundaries. -/
def rimParameter {d : ℕ} : Option (Fin d) → ℝ → Plane
  | none, t => Lib.RibbonBoundary.unitCircle t
  | some i, t => hole i (Lib.RibbonBoundary.unitCircle (-t))

theorem spatial_rim_parameter (d : ℕ) (f : Plane → R3) (i : Option (Fin d)) (t : ℝ) :
    Lib.RibbonBoundary.rims d f false i t = f (rimParameter i t) := by cases i <;> rfl

private abbrev E := equivRealProdCLM
private abbrev τ : ℝ := 2*π
private def C {d : ℕ} (i : Fin d) : ℂ := E.symm (center i)
private def R (d : ℕ) : ℝ := 4*unitLen d

private theorem Rpos (d : ℕ) : 0 < R d := mul_pos (by norm_num) (unitLen_pos d)

private def γ {d : ℕ} : Option (Fin d) → ℝ → ℂ
  | none, t => circleMap 0 1 (τ*t)
  | some i, t => circleMap (C i) (R d) (-(τ*t))

private def normal {d : ℕ} : Option (Fin d) → ℂ → ℂ
  | none, z => z
  | some i, z => C i - z

private theorem unit_coord (t : ℝ) :
    E (circleMap 0 1 (τ*t)) = Lib.RibbonBoundary.unitCircle t := by
  apply Prod.ext
  · exact (circleMap_zero_re 1 (τ*t)).trans (one_mul _)
  · exact (circleMap_zero_im 1 (τ*t)).trans (one_mul _)

private theorem γ_coord {d : ℕ} (i : Option (Fin d)) (t : ℝ) :
    E (γ i t) = rimParameter i t := by
  cases i with
  | none => exact unit_coord t
  | some i =>
    change E (circleMap (C i) (R d) (-(τ*t))) = hole i (Lib.RibbonBoundary.unitCircle (-t))
    rw [hole_affine,← unit_coord,← E.map_smul,← E.apply_symm_apply (center i),← E.map_add]
    apply congrArg E
    simp [circleMap,C,R,real_smul]

private theorem γ_smooth {d : ℕ} (i : Option (Fin d)) : ContDiff ℝ 1 (γ i) := by
  have ct : ContDiff ℝ 1 (fun t : ℝ => ((τ*t:ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  have cn : ContDiff ℝ 1 (fun t : ℝ => ((-(τ*t):ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg
  cases i with
  | none =>
    change ContDiff ℝ 1 (fun t : ℝ => circleMap 0 1 (τ*t))
    unfold circleMap
    fun_prop
  | some i =>
    change ContDiff ℝ 1 (fun t : ℝ => circleMap (C i) (R d) (-(τ*t)))
    unfold circleMap
    fun_prop

private theorem γ_periodic {d : ℕ} (i : Option (Fin d)) : Periodic (γ i) 1 := by
  intro t
  cases i with
  | none =>
    change circleMap 0 1 (τ*(t+1)) = _
    rw [mul_add,mul_one,periodic_circleMap]
    rfl
  | some i =>
    change circleMap (C i) (R d) (-(τ*(t+1))) = _
    rw [mul_add,mul_one,neg_add, (periodic_circleMap (C i) (R d)).neg]
    rfl

private theorem γ_deriv {d : ℕ} (i : Option (Fin d)) (t : ℝ) :
    HasDerivAt (γ i) (τ • (normal i (γ i t)*I)) t := by
  have dt : HasDerivAt (fun t : ℝ => τ*t) τ t := by simpa using (hasDerivAt_id t).const_mul τ
  cases i with
  | none => exact (hasDerivAt_circleMap 0 1 (τ*t)).scomp t dt
  | some i =>
    have h := (hasDerivAt_circleMap (C i) (R d) (-(τ*t))).scomp t dt.neg
    change HasDerivAt _ (τ • ((C i - circleMap (C i) (R d) (-(τ*t)))*I)) t
    rw [← neg_sub,neg_mul,smul_neg,← neg_smul,circleMap_sub_center]
    exact h

private theorem dist₀ (z : ℂ) : planeDist (E z) 0 = ‖z‖ := by
  simp only [planeDist, ContinuousLinearEquiv.symm_apply_apply,map_zero,dist_zero_right]
private theorem distC {d : ℕ} (z : ℂ) (i : Fin d) : planeDist (E z) (center i) = ‖z-C i‖ := by
  simp only [planeDist,C,ContinuousLinearEquiv.symm_apply_apply,dist_eq_norm]

private theorem outer_collar (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    E z ∈ rim d ∧ ∀ᶠ r in 𝓝[≥] (0:ℝ), E (z-r•z) ∈ domain d := by
  refine ⟨Or.inl (circle_iff_dist.mpr ((dist₀ z).trans hz)),?_⟩
  have away (i : Fin d) : E z ∉ patchDisk i 4 := by
    intro hi
    have h := openDisk_iff_dist.mp (patchDisk_interior i (patchDisk_mono i (by norm_num) hi))
    rw [dist₀,hz] at h
    exact lt_irrefl _ h
  have ct : Continuous (fun r : ℝ => E (z-r•z)) := by fun_prop
  have ev (i : Fin d) : ∀ᶠ r : ℝ in 𝓝 0, E (z-r•z) ∉ patchDisk i 4 :=
    ((patchDisk_closed i 4).isOpen_compl.preimage ct).mem_nhds (by simpa using away i)
  filter_upwards [(eventually_all.mpr ev).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ici (0:ℝ) ∈ 𝓝[≥] 0)] with r hr hlt hge
  refine domain_iff.mpr ⟨disk_iff_dist.mpr ?_,fun i => le_of_not_ge (hr i)⟩
  rw [dist₀,show z-r•z = (1-r)•z by module,norm_smul,hz,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  linarith [show 0 ≤ r from hge]

private theorem inner_collar {d : ℕ} (i : Fin d) {z : ℂ} (hz : ‖z-C i‖ = R d) :
    E z ∈ rim d ∧ ∀ᶠ r in 𝓝[≥] (0:ℝ), E (z-r•(C i-z)) ∈ domain d := by
  have distz := (distC z i).trans hz
  refine ⟨rim_iff.mpr (Or.inr ⟨i,distz⟩),?_⟩
  have ct : Continuous (fun r : ℝ => E (z-r•(C i-z))) := by fun_prop
  have mem : E z ∈ patchDisk i 4 := distz.le
  have ev : ∀ᶠ r : ℝ in 𝓝 0, E (z-r•(C i-z)) ∈ patchDisk i 7 := by
    apply ct.continuousAt.preimage_mem_nhds
    simpa using patchDisk_nhds i (by norm_num : (4:ℝ)<7) mem
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ici (0:ℝ) ∈ 𝓝[≥] 0)] with r hr hge
  refine domain_iff.mpr ⟨disk_iff_dist.mpr (openDisk_iff_dist.mp (patchDisk_interior i hr)).le,?_⟩
  intro j
  by_cases he : j = i
  · subst j
    rw [distC,show z-r•(C i-z)-C i = (1+r)•(z-C i) by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [show 0 ≤ r from hge]),hz]
    exact le_mul_of_one_le_left (Rpos d).le (by linarith [show 0 ≤ r from hge])
  · apply le_of_not_ge
    intro h
    exact disjoint_left.mp (patchDisk_disjoint (Ne.symm he)) hr
      (patchDisk_mono j (by norm_num : (4:ℝ)≤7) h)

private theorem γ_collar {d : ℕ} (i : Option (Fin d)) (t : ℝ) :
    normal i (γ i t) ≠ 0 ∧ E (γ i t) ∈ rim d ∧
    ∀ᶠ r in 𝓝[≥] (0:ℝ), E (γ i t - r • normal i (γ i t)) ∈ domain d := by
  cases i with
  | none =>
    have h : ‖γ (d := d) none t‖ = 1 := by simp [γ,norm_circleMap_zero]
    exact ⟨norm_pos_iff.mp (h.trans_gt zero_lt_one),outer_collar d h⟩
  | some i =>
    have h : ‖γ (some i) t - C i‖ = R d := by
      simpa only [γ,mem_sphere,dist_eq_norm] using circleMap_mem_sphere (C i) (Rpos d).le (-(τ*t))
    refine ⟨?_,inner_collar i h⟩
    change C i - γ (some i) t ≠ 0
    exact sub_ne_zero.mpr (sub_ne_zero.mp (norm_pos_iff.mp (h.trans_gt (Rpos d)))).symm

theorem rimParameter_mem {d : ℕ} (i : Option (Fin d)) (t : ℝ) :
    rimParameter i t ∈ domain d ∧ rimParameter i t ∈ rim d := by
  rw [← γ_coord]
  have h := mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Ici 0 by simp) ((γ_collar i t).2.2)
  exact ⟨by simpa using h,(γ_collar i t).2.1⟩

theorem rimParameter_continuous {d : ℕ} (i : Option (Fin d)) : Continuous (rimParameter i) :=
  (E.continuous.comp (γ_smooth i).continuous).congr (γ_coord i)

theorem rimParameter_periodic {d : ℕ} (i : Option (Fin d)) : Periodic (rimParameter i) 1 := by
  intro t
  rw [← γ_coord,← γ_coord,γ_periodic]

/-- Each oriented rim of the projection is a positive-degree cover of the base
circle in an increasing real clock. -/
theorem positive_rim_clock {d n : ℕ} (P : Projection d n) (i : Option (Fin d)) :
    ∃ (m : ℕ) (a : ℝ ≃o ℝ), 0 < m ∧ (∀ t, a (t+1) = a t + m) ∧
      ∀ t, P.base (rimParameter i t) = exp ((2*π*a t : ℝ)*I) := by
  let p := P.base ∘ E
  have smooth : ContDiff ℝ 1 p := (P.smooth.of_le (by simp)).comp E.contDiff
  have hd (t : ℝ) : E (γ i t) ∈ domain d := γ_coord i t ▸ (rimParameter_mem i t).1
  have hu (t : ℝ) : ‖p (γ i t)‖ = 1 := (P.boundary _ (hd t)).2 (γ_collar i t).2.1
  suffices h : ∃ (m : ℕ) (a : ℝ ≃o ℝ), 0 < m ∧ (∀ t, a (t+1) = a t + m) ∧
      ∀ t, (p ∘ γ i) t = exp ((2*π*a t : ℝ)*I) by
    simpa only [p,Function.comp_apply,γ_coord] using h
  apply clock_of_positive_unit_curve _ (smooth.comp (γ_smooth i)) ((γ_periodic i).comp p) hu
  intro t
  have hreg := P.regular _ (hd t) (fun h => (P.interiorPoints _ h).2 (γ_collar i t).2.1)
  have dj : 0 < jac (fderiv ℝ p (γ i t)) := by
    have eq := (((P.smooth.differentiable (by simp)) _).hasFDerivAt.comp (γ i t) E.hasFDerivAt).fderiv
    change 0 < jac (fderiv ℝ (P.base ∘ E) (γ i t))
    rw [eq]
    exact hreg
  apply angular_pos_of_outward (smooth.differentiable (by simp) _) dj
    (γ_collar i t).1 Real.two_pi_pos (γ_deriv i t) hu
  filter_upwards [((γ_collar i t).2.2).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with r hr
  exact P.toDisk _ hr

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
