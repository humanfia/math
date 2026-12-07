import Mathlib
import Submission.Lib.CubicalGraphStokes

/-!
# Conservation of a compactly supported signed integral

For a closed cylinder form supported over a compact set in the spatial
coordinates, the integrals over the two time slices agree. Applying this to
pullbacks of a test volume form allows critical values between the slices.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory
open Submission.Lib.CubicalGraphStokes
open scoped ContDiff

noncomputable section

variable {n : ℕ}

/-- Integral on a time slice with the standard spatial orientation. -/
def sliceIntegral (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∫ x : Coord n, A (Fin.cons t x) (fun i ↦ coordinateFrame i.succ)

theorem sliceIntegral_eq_of_closed
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hA : Differentiable ℝ A) (hd : ∀ q, extDeriv A q = 0)
    {K : Set (Coord n)} (hK : IsCompact K)
    (hsupp : ∀ q : Coord (n+1), Fin.tail q ∉ K → A q = 0) :
    sliceIntegral A 1 = sliceIntegral A 0 := by
  classical
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlt {x : Coord n} (hx : x ∈ K) (i : Fin n) : |x i| < R := by
    exact (norm_le_pi_norm x i).trans_lt ((by simpa using hr hx : ‖x‖ < r).trans_le (le_max_right _ _))
  let a : Coord (n+1) := Fin.cons 0 (fun _ ↦ -R)
  let b : Coord (n+1) := Fin.cons 1 (fun _ ↦ R)
  have hab : a ≤ b := Fin.forall_fin_succ.mpr ⟨by norm_num [a,b],fun i ↦ by simp [a,b,hR.le]⟩
  have hside (i : Fin n) (c : ℝ) (hc : |c| = R) : faceIntegral a b A i.succ c = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x _
    have he : Fin.tail (i.succ.insertNth c x : Coord (n+1)) i = c := Fin.insertNth_apply_same ..
    rw [hsupp _ (fun hh ↦ (hlt hh i).ne (by rw [he,hc]))]
    rfl
  have htime (t : ℝ) : faceIntegral a b A 0 t = sliceIntegral A t := by
    unfold faceIntegral sliceIntegral
    simp only [Fin.insertNth_zero, Fin.removeNth_zero, Fin.succAbove_zero]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : x ∉ K := by
      intro hxK
      exact hx ⟨fun i ↦ (abs_lt.mp (hlt hxK i)).1.le, fun i ↦ (abs_lt.mp (hlt hxK i)).2.le⟩
    rw [hsupp _ (by simpa [Fin.tail_cons] using hnot)]
    rfl
  have h := box_stokes_closed a b hab A hA.continuous.continuousOn (fun x _ ↦ ⟨hA x,hd x⟩)
  rw [Fin.sum_univ_succ] at h
  have hs (i : Fin n) : faceIntegral a b A i.succ (b i.succ) = 0 ∧ faceIntegral a b A i.succ (a i.succ) = 0 :=
    ⟨hside i _ (by simp [b, hR.le]), hside i _ (by simp [a, hR.le])⟩
  simp only [fun i ↦ (hs i).1,fun i ↦ (hs i).2,sub_self,mul_zero,Finset.sum_const_zero,add_zero, htime] at h
  exact sub_eq_zero.mp (by simpa [a,b] using h)

private theorem extDeriv_top_eq_zero
    (η : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ) (x : Coord n) :
    extDeriv η x = 0 := by
  ext v
  apply (extDeriv η x).toAlternatingMap.map_linearDependent
  intro h
  have hd := h.fintype_card_le_finrank
  simp at hd

/-- Extend a pullback by zero off its open source. The compact support
hypothesis keeps the extension smooth across the boundary of the source. -/
def cylinderPull (D : Set (Coord n)) (H : Coord (n+1) → Coord n)
    (η : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ) (q : Coord (n+1)) :
    Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ := by
  classical
  exact if Fin.tail q ∈ D then (η (H q)).compContinuousLinearMap (fderiv ℝ H q) else 0

private theorem continuous_tail : Continuous (Fin.tail : Coord (n+1) → Coord n) :=
  continuous_pi fun i ↦ continuous_apply i.succ

theorem sliceIntegral_cylinderPull_eq {D K : Set (Coord n)} (hD : IsOpen D) (hK : IsCompact K)
    (hKD : K ⊆ D) {H : Coord (n+1) → Coord n}
    (hH : ∀ q : Coord (n+1), Fin.tail q ∈ D → ContDiffAt ℝ ∞ H q)
    {η : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η)
    (hsupp : ∀ q : Coord (n+1), Fin.tail q ∈ D → η (H q) ≠ 0 → Fin.tail q ∈ K) :
    sliceIntegral (cylinderPull D H η) 1 = sliceIntegral (cylinderPull D H η) 0 := by
  classical
  let A := cylinderPull D H η
  have hz (q : Coord (n+1)) (hq : Fin.tail q ∉ K) : A q = 0 := by
    by_cases hx : Fin.tail q ∈ D
    · simp [A,cylinderPull,hx,not_ne_iff.mp (fun h ↦ hq (hsupp q hx h))]
      rfl
    · simp [A,cylinderPull,hx]
  have hd (q : Coord (n+1)) : DifferentiableAt ℝ A q ∧ extDeriv A q = 0 := by
    by_cases hq : Fin.tail q ∈ K
    · have he : A =ᶠ[𝓝 q] (fun z ↦ (η (H z)).compContinuousLinearMap (fderiv ℝ H z)) := by
        filter_upwards [continuous_tail.continuousAt.preimage_mem_nhds (hD.mem_nhds (hKD hq))] with z h
        simp [A,cylinderPull,show Fin.tail z ∈ D from h]
      have hf := hH q (hKD hq)
      have hC := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
        (𝕜 := ℝ) (ι := Fin n) (G := ℝ) (univ : Set (Coord (n+1) →L[ℝ] Coord n))
      have hs := (hC.contDiff.contDiffAt.comp q (hf.fderiv_right (by simp))).clm_apply
        (hη.contDiffAt.comp q hf)
      refine ⟨(hs.differentiableAt (by simp)).congr_of_eventuallyEq he,?_⟩
      rw [he.extDeriv_eq, extDeriv_pullback (hη.differentiable (by simp) _) hf (by simp),
        extDeriv_top_eq_zero]
      rfl
    · have he : A =ᶠ[𝓝 q] 0 := by
        filter_upwards [continuous_tail.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hq)] with z hz' using hz z hz'
      refine ⟨he.differentiableAt_iff.mpr (by fun_prop),?_⟩
      rw [he.extDeriv_eq]
      simp [extDeriv]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact sliceIntegral_eq_of_closed A (fun q ↦ (hd q).1) (fun q ↦ (hd q).2) hK hz

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
