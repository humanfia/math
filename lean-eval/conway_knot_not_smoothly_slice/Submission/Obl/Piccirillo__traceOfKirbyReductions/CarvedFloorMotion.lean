import Submission.Obl.Piccirillo__traceOfKirbyReductions.DiskCapGerm
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Comparison

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MarkedHandles
open Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation (open_carved SmoothChart)
open scoped Topology ContDiff

noncomputable section

/-- Conjugate the spatial diffeomorphism by a radial expansion to localize
its support at the deleted cap, as in x0121's finding on o049 at 09:28Z. -/
def capConjugate (e : R3 ≃ₜ R3) (p : FourSpace) : FourSpace :=
  (if p.2 = -2 then p.1 else floorScale (capTime p.2) (e (floorScale (capTime p.2)⁻¹ p.1)),p.2)

private theorem floorScale_cancel {a : ℝ} (ha : 0 < a) (x : R3) : floorScale a (floorScale a⁻¹ x) = x := by
  simpa only [inv_inv] using floorScale_inv (inv_pos.mpr ha) x

theorem capConjugate_inv (e : R3 ≃ₜ R3) (p : FourSpace) : capConjugate e.symm (capConjugate e p) = p := by
  rcases p with ⟨x,z⟩
  by_cases h : z = -2
  · simp [capConjugate,h]
  · simp [capConjugate,h,floorScale_inv (capTime_pos h),floorScale_cancel (capTime_pos h)]

theorem capConjugate_collar (e : R3 ≃ₜ R3) (p : FourSpace) (hp : -1 ≤ p.2) :
    capConjugate e p = (e p.1,p.2) := by
  simp [capConjugate,show p.2 ≠ -2 by linarith,capTime_one hp,floorScale_one]

theorem capConjugate_carved (e : R3 ≃ₜ R3) (red : e '' redCircle = redCircle) (p : FourSpace) :
    capConjugate e p ∈ carved ↔ p ∈ carved := by
  rcases p with ⟨x,z⟩
  by_cases hz : z = -2
  · simp [capConjugate,hz]
  · have re (x : R3) : e x ∈ redCircle ↔ x ∈ redCircle := by
      conv_lhs => rw [← red,e.injective.mem_set_image]
    simp [capConjugate,carved,zeroHandle,Set.mem_sdiff,hz,
      floorScale_red_iff (capTime_pos hz),re,floorScale_red_iff (inv_pos.mpr (capTime_pos hz)),
      mem_singleton_iff,hz,and_false,or_false]

theorem capConjugate_smooth (e : R3 ≃ₜ R3) {K : Set R3} (kc : IsCompact K)
    (fix : EqOn e id Kᶜ) (se : ContDiff ℝ ∞ e) : ContDiffOn ℝ ∞ (capConjugate e) carved := by
  obtain ⟨M,bound⟩ := (kc.image capCoordinates.continuous).isBounded.exists_norm_le
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hz : p.2 = -2
  · have off : p.1 ∉ floorPoint '' disk2 := fun h => hp.2 (Or.inr ⟨h,hz⟩)
    let w (z : FourSpace) := capWeight (capCoordinates z.1)
    have cw : Continuous w := capWeight_continuous.comp (capCoordinates.continuous.comp continuous_fst)
    have near : ∀ᶠ z in 𝓝 p, M*capTime z.2 < w z :=
      (continuous_const.mul (capTime_smooth.continuous.comp continuous_snd)).continuousAt.eventually_lt
        cw.continuousAt (by simpa [w,hz,capTime_at_cap] using capWeight_outside p.1 off)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [near] with z small
    change capConjugate e z = z
    by_cases h : z.2 = -2
    · simpa only [capConjugate,if_pos h] using Prod.mk.eta z
    have ht := capTime_pos h
    have away : floorScale (capTime z.2)⁻¹ z.1 ∉ K := by
      intro hK
      have bd := bound _ (mem_image_of_mem capCoordinates hK)
      change ‖capCoordinates (capCoordinates.symm _)‖ ≤ M at bd
      rw [capCoordinates.apply_symm_apply] at bd
      have value := (capScale_bound (inv_pos.mpr ht) (capCoordinates z.1)).trans bd
      rw [inv_mul_eq_div,div_le_iff₀ ht] at value
      exact small.not_ge value
    simp [capConjugate,h,fix away,floorScale_cancel ht]
  · have ht := capTime_pos hz
    have time : ContDiff ℝ ∞ (fun q : FourSpace => capTime q.2) := capTime_smooth.comp contDiff_snd
    have dil : ContDiffAt ℝ ∞ (fun q : FourSpace => floorScale (capTime q.2)⁻¹ q.1) p :=
      (floorScale_smooth (inv_pos.mpr ht) p.1).comp
        (f := fun q : FourSpace => ((capTime q.2)⁻¹,q.1)) p ((time.contDiffAt.inv ht.ne').prodMk contDiffAt_fst)
    have ret : ContDiffAt ℝ ∞ (fun q : FourSpace =>
        floorScale (capTime q.2) (e (floorScale (capTime q.2)⁻¹ q.1))) p :=
      (floorScale_smooth ht _).comp (f := fun q : FourSpace =>
        (capTime q.2,e (floorScale (capTime q.2)⁻¹ q.1))) p (time.contDiffAt.prodMk (se.contDiffAt.comp p dil))
    apply (ret.prodMk contDiffAt_snd).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hz] with z hn
    simp [capConjugate,hn]

/-- A compact smooth change of the floor preserving the red rim extends over
the carved zero-handle, and acts by the prescribed floor map above depth one. -/
theorem carved_floor_extension (e : R3 ≃ₜ R3) (se : ContDiff ℝ ∞ e) (si : ContDiff ℝ ∞ e.symm)
    {K : Set R3} (kc : IsCompact K) (fix : EqOn e id Kᶜ) (red : e '' redCircle = redCircle) :
    ∃ d : OpenPartialHomeomorph FourSpace FourSpace, d.source = carved ∧ d.target = carved ∧
      SmoothChart d ∧ ∀ p : FourSpace, -1 ≤ p.2 → d p = (e p.1,p.2) := by
  have red' : e.symm '' redCircle = redCircle := (congrArg (fun S : Set R3 => e.symm '' S) red.symm).trans (e.symm_image_image _)
  have fix' : EqOn e.symm id Kᶜ := fun x hx => e.symm_apply_eq.mpr (fix hx).symm
  have s := capConjugate_smooth e kc fix se
  have i := capConjugate_smooth e.symm kc fix' si
  let d : OpenPartialHomeomorph FourSpace FourSpace := {
    toFun := capConjugate e
    invFun := capConjugate e.symm
    source := carved
    target := carved
    map_source' := fun x hx => (capConjugate_carved e red x).mpr hx
    map_target' := fun x hx => (capConjugate_carved e.symm red' x).mpr hx
    left_inv' := fun x _ => capConjugate_inv e x
    right_inv' := fun x _ => capConjugate_inv e.symm x
    open_source := open_carved
    open_target := open_carved
    continuousOn_toFun := s.continuousOn
    continuousOn_invFun := i.continuousOn }
  exact ⟨d,rfl,rfl,⟨s,i⟩,capConjugate_collar e⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
