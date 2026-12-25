import Mathlib
import Submission.Lib.IHarmCalculus
import Submission.Obl.iharm_contact_initial_slopes.Defs

/-!
# Common slope limits of a solution from the subsolution slope facts

Time reversal `timeRev v (x, t) = -v (x, -t)` turns the supersolution half of a solution into a
subsolution and exchanges the two envelopes: `P_r (timeRev v) (x, t) = -M_r v (x, -t)` and
`M_r (timeRev v) (x, t) = -P_r v (x, -t)`. Applying `ForwardSlopeMono` (A1) and
`BackwardLowerForwardLower` (A2) to `v` and to `timeRev v` gives
`CommonLimitsOfForwardBddBelow` (A3): `commonLimits_of_api`.
-/

open Filter Set
open scoped Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.iharm_contact_initial_slopes

open Submission.Seed.IHarm Submission.Lib.IHarmCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time reversal `(x, t) ↦ -v (x, -t)`. -/
def timeRev (v : E × ℝ → ℝ) : E × ℝ → ℝ := fun z => -v (z.1, -z.2)

lemma Penv_timeRev (v : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) :
    Penv r (timeRev v) z = -Menv r v (z.1, -z.2) := by
  have hFG : ∀ y : E, timeRev v (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) =
      -(v (y, -z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)) := by
    intro y
    unfold timeRev
    show -v (y, -(z.2 + r)) - ‖y - z.1‖ ^ 2 / (2 * r) =
      -(v (y, -z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))
    rw [show -z.2 - r = -(z.2 + r) from by ring]
    ring
  unfold Penv Menv
  rw [← Real.sSup_neg]
  apply congrArg sSup
  ext s
  simp only [Set.mem_range, Set.mem_neg]
  show (∃ y : E, timeRev v (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) = s) ↔
    (∃ y : E, v (y, -z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) = -s)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith [hFG y, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith [hFG y, hy]⟩

lemma Menv_timeRev (v : E × ℝ → ℝ) (r : ℝ) (z : E × ℝ) :
    Menv r (timeRev v) z = -Penv r v (z.1, -z.2) := by
  have hFG : ∀ y : E, timeRev v (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) =
      -(v (y, -z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)) := by
    intro y
    unfold timeRev
    show -v (y, -(z.2 - r)) + ‖y - z.1‖ ^ 2 / (2 * r) =
      -(v (y, -z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))
    rw [show -z.2 + r = -(z.2 - r) from by ring]
    ring
  unfold Penv Menv
  rw [← Real.sInf_neg]
  apply congrArg sInf
  ext s
  simp only [Set.mem_range, Set.mem_neg]
  show (∃ y : E, timeRev v (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r) = s) ↔
    (∃ y : E, v (y, -z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) = -s)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith [hFG y, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith [hFG y, hy]⟩

lemma SubquadGrowth.timeRev {v : E × ℝ → ℝ} (hv : SubquadGrowth v Set.univ) :
    SubquadGrowth (timeRev v) Set.univ := by
  intro δ hδ T
  obtain ⟨A, hA⟩ := hv δ hδ T
  refine ⟨A, fun y t _ ht => ?_⟩
  have := hA y (-t) (Set.mem_univ _) (by rwa [abs_neg])
  simpa [Submission.Obl.iharm_contact_initial_slopes.timeRev, abs_neg] using this

lemma continuous_timeRev {v : E × ℝ → ℝ} (hv : Continuous v) : Continuous (timeRev v) := by
  unfold timeRev
  fun_prop

variable [FiniteDimensional ℝ E]

/-- The reflection `(x, t) ↦ (x, -t)`. -/
noncomputable def reflT : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.id ℝ E).prodMap (-ContinuousLinearMap.id ℝ ℝ)

@[simp] lemma reflT_apply (w : E × ℝ) : (reflT : (E × ℝ) →L[ℝ] (E × ℝ)) w = (w.1, -w.2) := rfl

/-- Time reversal turns the supersolution half of the frozen solution property into a
subsolution. -/
lemma isDirSubsolution_timeRev {v : E × ℝ → ℝ}
    (hsuper : ∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z →
      (∀ᶠ w in 𝓝 z, φ w ≤ v w) →
      fderiv ℝ (fderiv ℝ φ) z (stDir (fderiv ℝ φ z)) (stDir (fderiv ℝ φ z)) ≤ 0)
    (U : Set (E × ℝ)) : IsDirSubsolution stDir U (timeRev v) := by
  intro z _ φ hφ htouch hupper
  -- work with an opaque copy of the reflection, so that unification never unfolds it
  obtain ⟨R, hR⟩ : ∃ R : (E × ℝ) →L[ℝ] (E × ℝ), ∀ w, R w = (w.1, -w.2) := ⟨reflT, reflT_apply⟩
  set z' : E × ℝ := (z.1, -z.2) with hz'
  have hRz' : R z' + 0 = z := by simp [hR, hz']
  have hφ' : ContDiffAt ℝ 2 φ (R z' + 0) := by rw [hRz']; exact hφ
  set ψ : E × ℝ → ℝ := fun w => -φ (R w + 0) with hψ
  have hψC : ContDiffAt ℝ 2 ψ z' :=
    (hφ'.comp z' (R.contDiff.contDiffAt.add contDiffAt_const)).neg
  have hψz : ψ z' = v z' := by
    simp only [hψ, hRz', htouch, timeRev, neg_neg]
    rfl
  have hψle : ∀ᶠ w in 𝓝 z', ψ w ≤ v w := by
    have ht : Tendsto (fun w => R w + 0) (𝓝 z') (𝓝 z) := by
      have hc : Continuous (fun w => R w + (0 : E × ℝ)) := by fun_prop
      have := hc.tendsto z'
      rwa [hRz'] at this
    filter_upwards [ht.eventually hupper] with w hw
    simp only [timeRev, hR, add_zero, neg_neg] at hw
    simp only [hψ, hR, add_zero]
    linarith
  have h := hsuper z' ψ hψC hψz hψle
  have hd : DifferentiableAt ℝ φ (R z' + 0) := hφ'.differentiableAt (by norm_num)
  have hD : fderiv ℝ ψ z' = -((fderiv ℝ φ z).comp R) := by
    rw [hψ, fderiv_fun_neg, fderiv_affine_comp R 0 z' hd, hRz']
  have hD2 : ∀ u w, fderiv ℝ (fderiv ℝ ψ) z' u w =
      -fderiv ℝ (fderiv ℝ φ) z (R u) (R w) := by
    intro u w
    rw [hψ, fderiv2_neg, fderiv2_affine_comp R 0 z' u w hφ', hRz']
  have hinl : R.comp (ContinuousLinearMap.inl ℝ E ℝ) = ContinuousLinearMap.inl ℝ E ℝ := by
    ext x <;> simp [hR]
  have hdir : R (stDir (fderiv ℝ ψ z')) = -stDir (fderiv ℝ φ z) := by
    rw [hD]
    simp only [stDir, hR, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      hinl, map_neg, Prod.neg_mk]
  rw [hD2, hdir] at h
  simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg] at h
  linarith

/-- (A3) from (A1) and (A2). -/
theorem commonLimits_of_api {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hA1 : ForwardSlopeMono E) (hA2 : BackwardLowerForwardLower E) :
    CommonLimitsOfForwardBddBelow E := by
  intro v hsol hv hvg z B hB
  have hsub : ∀ a : ℝ, IsDirSubsolution stDir {z : E × ℝ | a < z.2} v :=
    fun a z _ φ hφ h1 h2 => (hsol z φ hφ h1).1 h2
  have hsubR : ∀ a : ℝ, IsDirSubsolution stDir {z : E × ℝ | a < z.2} (timeRev v) :=
    fun a => isDirSubsolution_timeRev (fun z φ hφ h1 h2 => (hsol z φ hφ h1).2 h2) _
  have hvR : Continuous (timeRev v) := continuous_timeRev hv
  have hvgR : SubquadGrowth (timeRev v) Set.univ := hvg.timeRev
  set zR : E × ℝ := (z.1, -z.2) with hzR
  set Fp : ℝ → ℝ := fun ℓ => (Penv ℓ v z - v z) / ℓ with hFp
  set Fm : ℝ → ℝ := fun ℓ => (v z - Menv ℓ v z) / ℓ with hFm
  have hzRR : (zR.1, -zR.2) = z := by simp [hzR]
  have hvzR : timeRev v zR = -v z := by simp [timeRev, hzR]
  -- the backward slopes of `v` are the forward slopes of `timeRev v` and conversely
  have hFm_eq : ∀ ℓ, Fm ℓ = (Penv ℓ (timeRev v) zR - timeRev v zR) / ℓ := by
    intro ℓ
    rw [Penv_timeRev, hzRR, hvzR, hFm]
    ring
  have hFp_eq : ∀ ℓ, Fp ℓ = (timeRev v zR - Menv ℓ (timeRev v) zR) / ℓ := by
    intro ℓ
    rw [Menv_timeRev, hzRR, hvzR, hFp]
    ring
  have hFp_mono : MonotoneOn Fp (Set.Ioi 0) := fun ℓ₁ h₁ ℓ₂ _ h12 =>
    hA1 v (z.2 - 1) (hsub _) hv.continuousOn (hvg.mono (Set.subset_univ _)) z (by linarith)
      ℓ₁ ℓ₂ h₁ h12
  have hFm_mono : MonotoneOn Fm (Set.Ioi 0) := by
    intro ℓ₁ h₁ ℓ₂ _ h12
    rw [hFm_eq, hFm_eq]
    exact hA1 (timeRev v) (zR.2 - 1) (hsubR _) hvR.continuousOn (hvgR.mono (Set.subset_univ _))
      zR (by linarith) ℓ₁ ℓ₂ h₁ h12
  have hbdd : BddBelow (Fp '' Set.Ioi 0) := ⟨B, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hB ℓ hℓ⟩
  have hFpT := hFp_mono.tendsto_nhdsGT hbdd
  set H := sInf (Fp '' Set.Ioi 0) with hH
  have hH_le : ∀ ℓ, 0 < ℓ → H ≤ Fp ℓ := fun ℓ hℓ => csInf_le hbdd ⟨ℓ, hℓ, rfl⟩
  -- the slope order for `timeRev v` bounds the backward slopes of `v` below by `H`
  have hHFm : ∀ h : ℝ, 0 < h → H ≤ Fm h := by
    intro h hh
    rw [hFm_eq]
    exact hA2 (timeRev v) (zR.2 - 1) (hsubR _) hvR.continuousOn (hvgR.mono (Set.subset_univ _))
      zR (by linarith) H 1 one_pos (fun ℓ h0 _ => by rw [← hFp_eq]; exact hH_le ℓ h0) h hh
  have hbdd' : BddBelow (Fm '' Set.Ioi 0) := ⟨H, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hHFm ℓ hℓ⟩
  have hFmT := hFm_mono.tendsto_nhdsGT hbdd'
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, Set.mem_Ioi.2 one_pos⟩
  have hHH' : H ≤ sInf (Fm '' Set.Ioi 0) :=
    le_csInf (hne.image _) (by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hHFm ℓ hℓ)
  have hH'_le : ∀ ℓ, 0 < ℓ → sInf (Fm '' Set.Ioi 0) ≤ Fm ℓ :=
    fun ℓ hℓ => csInf_le hbdd' ⟨ℓ, hℓ, rfl⟩
  -- the slope order for `v` bounds the forward slopes below by the backward limit
  have hH'Fp : ∀ h : ℝ, 0 < h → sInf (Fm '' Set.Ioi 0) ≤ Fp h := fun h hh =>
    hA2 v (z.2 - 1) (hsub _) hv.continuousOn (hvg.mono (Set.subset_univ _)) z (by linarith)
      _ 1 one_pos (fun ℓ h0 _ => hH'_le ℓ h0) h hh
  have hH'H : sInf (Fm '' Set.Ioi 0) ≤ H :=
    le_csInf (hne.image _) (by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hH'Fp ℓ hℓ)
  have hEq : sInf (Fm '' Set.Ioi 0) = H := le_antisymm hH'H hHH'
  refine ⟨H, hFpT, ?_, hHFm⟩
  rw [← hEq]
  exact hFmT

end Submission.Obl.iharm_contact_initial_slopes
