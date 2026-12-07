import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Interface
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RegFamily
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B2Int

/-!
# The analytic core `SysACT`

From the regularized family (`reg_family`): the limit `w` (`Sys/B2Lim.lean`) solves the integral
equation `w t = φ + ∫₀ᵗ P (w s) ds` on `[0,T₀]` (`Sys/B2Int.lean`); in every chart the integrand
is a smooth function of the 2-jet (`jetF`, `Sys/B2Op.lean`), so the bootstrap
(`main_generic_vec`, values in `Fin N → ℝ`) gives joint smoothness on `[0,T₀) × target`; the
fundamental theorem of calculus (one-sided on `[0,T₀]`) gives the equation, including at `t = 0`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

universe u

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace CoreB2

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux
  (hasDerivWithinAt_of_integral_rep)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas d M}
  {N : ℕ}

lemma regData_exists (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (φ : Fin N → M → ℝ)
    (hφ : ∀ α, A.Smooth (φ α)) : Nonempty (RegData A P φ) := by
  obtain ⟨T₀, hT₀, W, h1, h2, h3, h4, h5, h6, h7⟩ := reg_family A hd P hP φ hφ
  exact ⟨⟨hd, hP, T₀, hT₀, W, h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace RegData

variable {P : QOp A N} {φ : Fin N → M → ℝ} (D : RegData A P φ)

/-- Continuity in time of the operator along the limit. -/
lemma Fw_continuousOn (α : Fin N) (x : M) :
    ContinuousOn (fun r => P.op (D.w r) α x) (Icc 0 D.T₀) := by
  refine op_continuousOn_param P D.hP D.w (fun r hr β => D.w_smooth hr β)
    (fun i β m _ z hz => ?_) α x
  have h3 := (D.step3 i).2 β m
  have hf : ContinuousOn (fun r : ℝ => (r, z)) (Icc 0 D.T₀) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hm : MapsTo (fun r : ℝ => (r, z)) (Icc 0 D.T₀) (Icc 0 D.T₀ ×ˢ (A.ch i).target) :=
    fun r hr => ⟨hr, hz⟩
  have := h3.comp hf hm
  simp only [Function.comp_def] at this
  exact this

/-- Step 5: joint smoothness in every chart, from the bootstrap. -/
lemma bootstrap (i : A.ι) (α : Fin N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Rn d => D.w p.1 α ((A.ch i).symm p.2))
      (Ico 0 D.T₀ ×ˢ (A.ch i).target) := by
  have h3 := D.step3 i
  set wv : ℝ → Rn d → (Fin N → ℝ) := fun t y β => D.w t β ((A.ch i).symm y) with hwv
  have hsm : ∀ t ∈ Icc 0 D.T₀, ContDiffOn ℝ ∞ (wv t) (A.ch i).target := fun t ht =>
    contDiffOn_pi.2 fun β => h3.1 t ht β
  have hcd : ∀ t ∈ Icc 0 D.T₀, ∀ z ∈ (A.ch i).target, ∀ m : ℕ, ContDiffAt ℝ m (wv t) z :=
    fun t ht z hz m =>
      ((hsm t ht).contDiffAt ((A.ch i).open_target.mem_nhds hz)).of_le
        (by exact_mod_cast le_top)
  have hcont : ∀ m : ℕ, ContinuousOn (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (wv p.1) p.2)
      (Icc 0 D.T₀ ×ˢ (A.ch i).target) := fun m =>
    continuousOn_iteratedFDeriv_pi wv _ m (fun p hp => hcd p.1 hp.1 p.2 hp.2 m)
      (fun β => h3.2 β m)
  have heq : ∀ t ∈ Icc 0 D.T₀, ∀ z ∈ (A.ch i).target, wv t z = wv 0 z +
      ∫ s in (0 : ℝ)..t, jetF P i z (wv s z) (fderiv ℝ (wv s) z)
        (fderiv ℝ (fderiv ℝ (wv s)) z) := by
    intro t ht z hz
    set G : ℝ → Fin N → ℝ := fun s β => P.op (D.w s) β ((A.ch i).symm z) with hGdef
    have hG : ∀ s ∈ Icc 0 D.T₀, jetF P i z (wv s z) (fderiv ℝ (wv s) z)
        (fderiv ℝ (fderiv ℝ (wv s)) z) = G s := by
      intro s hs
      funext β
      have hV : ∀ γ, ContDiffAt ℝ 2 (A.hat i (D.w s γ)) z := fun γ =>
        smooth_contDiffAt_nat A (D.w_smooth hs γ) hz 2
      exact (jetF_eq P i hV β).trans
        (B1.op_chart A P D.hP (fun γ => D.w_smooth hs γ) i β hz).symm
    have hsub : uIcc 0 t ⊆ Icc 0 D.T₀ := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hGc : ContinuousOn G (Icc 0 D.T₀) :=
      continuousOn_pi.2 fun β => D.Fw_continuousOn β ((A.ch i).symm z)
    have hGi : IntervalIntegrable G volume 0 t := (hGc.mono hsub).intervalIntegrable
    rw [intervalIntegral.integral_congr (fun s hs => hG s (hsub hs))]
    funext β
    have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) β).intervalIntegral_comp_comm
      hGi
    simp only [ContinuousLinearMap.proj_apply] at hcomm
    rw [Pi.add_apply, ← hcomm]
    show D.w t β ((A.ch i).symm z) = D.w 0 β ((A.ch i).symm z) +
      ∫ s in (0 : ℝ)..t, P.op (D.w s) β ((A.ch i).symm z)
    rw [D.w_zero]
    exact D.w_integral_eq ht β _
  have h := main_generic_vec (A.ch i).open_target wv (jetF P i) (jetF_smooth P i) hsm hcont heq
  exact contDiffOn_pi.1 h α

/-- Step 6: the equation, by the fundamental theorem of calculus (one-sided at `0` and `T₀`). -/
lemma hasDerivWithinAt_w {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) (x : M) :
    HasDerivWithinAt (fun s => D.w s α x) (P.op (D.w t) α x) (Icc 0 D.T₀) t := by
  refine hasDerivWithinAt_of_integral_rep (fun s => D.w s α x) (fun s => P.op (D.w s) α x)
    (D.Fw_continuousOn α x) (fun s hs => ?_) ht
  show D.w s α x = D.w 0 α x + ∫ r in (0 : ℝ)..s, P.op (D.w r) α x
  rw [D.w_zero]
  exact D.w_integral_eq hs α x

end RegData

end CoreB2

open CoreB2 in
/-- The analytic core for systems: short-time existence of a solution of `∂ₜ u = P u`, smooth up
to the initial time. -/
theorem act : SysACT.{u} := by
  intro d N hd M _ _ _ A P hP φ hφ
  obtain ⟨D⟩ := regData_exists hd P hP φ hφ
  exact ⟨D.T₀, D.hT₀, D.w, fun α x => D.w_zero α x, fun i α => D.bootstrap i α,
    fun t ht α x => (D.hasDerivWithinAt_w (Ico_subset_Icc_self ht) α x).mono Ico_subset_Icc_self⟩

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
