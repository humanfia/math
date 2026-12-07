import Submission.Lib.MonopoleVortices

/-! # A local primitive controlled by the curvature

Integrating along the chord from a base point gives an exact gauge change. The
remaining potential is an integral of the curvature along that chord.
-/

noncomputable section

namespace Submission.Lib.RadialGauge

open Submission.Lib.MonopoleVortices Set MeasureTheory Filter
open scoped ContDiff Interval Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def chord (a x : V) (t : ℝ) := t • (x - a) + a

def lineIntegral (A : V → V →L[ℝ] ℝ) (a x : V) := ∫ t in (0 : ℝ)..1, A (chord a x t) (x - a)

private theorem chord_mem {s : Set V} (hs : Convex ℝ s) {a x : V} (ha : a ∈ s) (hx : x ∈ s)
    {t : ℝ} (ht : t ∈ [[(0 : ℝ), 1]]) : chord a x t ∈ s := by
  exact hs.lineMap_mem ha hx (by simpa only [uIcc_of_le (zero_le_one' ℝ)] using ht)

theorem lineIntegral_smooth {A : V → V →L[ℝ] ℝ} {s : Set V} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ContDiffOn ℝ ∞ A s) : ContDiffOn ℝ ∞ (Function.uncurry (lineIntegral A)) (s ×ˢ s) := by
  let path (q : (V × V) × ℝ) := chord q.1.1 q.1.2 q.2
  have hc : ContDiff ℝ ∞ path :=
    (contDiff_snd.smul ((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst))).add
      (contDiff_fst.comp contDiff_fst)
  have hm : MapsTo path ((s ×ˢ s) ×ˢ [[(0 : ℝ), 1]]) s :=
    fun _ h ↦ chord_mem hs h.1.1 h.1.2 h.2
  let f (q : V × V) (t : ℝ) := A (path (q, t)) (q.2 - q.1)
  have hf : ContDiffOn ℝ ∞ f.uncurry ((s ×ˢ s) ×ˢ [[(0 : ℝ),1]]) :=
    (hA.comp hc.contDiffOn hm).clm_apply
      ((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)).contDiffOn
  exact hf.parametric_intervalIntegral (hopen.prod hopen)

theorem sub_fderiv_lineIntegral_eq {A : V → V →L[ℝ] ℝ} {s : Set V} (hopen : IsOpen s)
    (hs : Convex ℝ s) (hA : ContDiffOn ℝ ∞ A s) {a x : V} (ha : a ∈ s) (hx : x ∈ s) (v : V) :
    A x v - fderiv ℝ (lineIntegral A a) x v =
      ∫ t in (0 : ℝ)..1, t * curv A (chord a x t) (x - a) v := by
  let path := chord a x
  let w := x - a
  let f (z : V) (t : ℝ) := A (chord a z t) (z - a)
  have hmap : MapsTo path [[(0 : ℝ), 1]] s := fun _ ↦ chord_mem hs ha hx
  have hpath : Continuous path := (continuous_id.smul continuous_const).add continuous_const
  have hA' {t} (ht : t ∈ [[(0 : ℝ), 1]]) := ((hA _ (hmap ht)).contDiffAt
    (hopen.mem_nhds (hmap ht))).differentiableAt (by simp) |>.hasFDerivAt
  let D (t : ℝ) := A (path t) + t • (fderiv ℝ A (path t)).flip w
  have hD {t} (ht : t ∈ [[(0 : ℝ), 1]]) : HasFDerivAt (fun z ↦ f z t) (D t) x := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
    have hz := (hsub.const_smul t).add_const a
    apply (((hA' ht).comp (f := fun z ↦ chord a z t) x hz).clm_apply hsub).congr_fderiv
    ext u
    simp [D, path, w, chord]
  have hDac := hA.continuousOn.comp hpath.continuousOn hmap
  have hDAC := (hA.fderiv_of_isOpen hopen (m := 0) (by simp)).continuousOn.comp hpath.continuousOn hmap
  have hflip := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hDAC
  have hDc : ContinuousOn D [[(0 : ℝ), 1]] :=
    hDac.add (continuousOn_id.smul (hflip.clm_apply continuousOn_const))
  have hf : ContDiffOn ℝ 1 f.uncurry (s ×ˢ [[(0 : ℝ), 1]]) := by
    let P (q : V × ℝ) := chord a q.1 q.2
    have hP : ContDiff ℝ 1 P := (contDiff_snd.smul (contDiff_fst.sub contDiff_const)).add contDiff_const
    have hm : MapsTo P (s ×ˢ [[(0 : ℝ), 1]]) s := fun _ h ↦ chord_mem hs ha h.1 h.2
    apply ((hA.of_le (by simp)).comp hP.contDiffOn hm).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  have hχ := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hopen.mem_nhds hx) hf
  have hdiff : fderiv ℝ (lineIntegral A a) x = ∫ t in (0 : ℝ)..1, D t := by
    rw [show fderiv ℝ (lineIntegral A a) x = _ from hχ.fderiv]
    exact intervalIntegral.integral_congr fun _ ht ↦ (hD ht).fderiv
  have hdt (t : ℝ) : HasDerivAt path w t := by
    change HasDerivAt (fun u : ℝ ↦ u • w + a) w t
    simpa only [path, chord, w, one_smul, id_eq] using ((hasDerivAt_id t).smul_const w).add_const a
  let F (t : ℝ) := t * A (path t) v
  let dF (t : ℝ) := A (path t) v + t * fderiv ℝ A (path t) w v
  have hdF (t) (ht : t ∈ [[(0 : ℝ), 1]]) : HasDerivAt F (dF t) t := by
    have hv := ((hA' ht).comp_hasDerivAt t (hdt t)).clm_apply (hasDerivAt_const t v)
    simpa [F, dF, Pi.mul_def, mul_comm] using (hasDerivAt_id t).mul hv
  have hFc : ContinuousOn dF [[(0 : ℝ), 1]] :=
    (hDac.clm_apply continuousOn_const).add
      (continuousOn_id.mul ((hDAC.clm_apply continuousOn_const).clm_apply continuousOn_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hFc.intervalIntegrable
  have hval : A x v = ∫ t in (0 : ℝ)..1, dF t := by
    simpa [F, path, chord] using hFTC.symm
  rw [hval, hdiff, ContinuousLinearMap.intervalIntegral_apply hDc.intervalIntegrable,
    ← intervalIntegral.integral_sub hFc.intervalIntegrable (hDc.clm_apply continuousOn_const).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [D, dF, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, curv, path, w]
  ring

set_option maxHeartbeats 600000 in
/-- Radial gauge for a one-form of bounded curvature on an open convex domain. -/
theorem exists_radialGauge {A : V → V →L[ℝ] ℝ} {s : Set V} (hopen : IsOpen s)
    (hs : Convex ℝ s) (hA : ContDiffOn ℝ ∞ A s) {a : V} (ha : a ∈ s)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ p ∈ s, ∀ v w, |curv A p v w| ≤ C * ‖v‖ * ‖w‖) :
    ∃ χ : V → ℝ, ContDiffOn ℝ ∞ χ s ∧
      let B := A - fderiv ℝ χ
      ContDiffOn ℝ ∞ B s ∧ ∀ x ∈ s, (∀ v w, curv B x v w = curv A x v w) ∧
        B x (x - a) = 0 ∧ ‖B x‖ ≤ C * ‖x - a‖ / 2 := by
  let χ := lineIntegral A a
  have hp : ContDiff ℝ ∞ (fun x : V ↦ (a, x)) := contDiff_const.prodMk contDiff_id
  have hχ : ContDiffOn ℝ ∞ χ s := by
    change ContDiffOn ℝ ∞ ((lineIntegral A).uncurry ∘ fun x : V ↦ (a, x)) s
    exact (lineIntegral_smooth hopen hs hA).comp hp.contDiffOn (fun _ hx ↦ ⟨ha, hx⟩)
  have hdχ := hχ.fderiv_of_isOpen hopen (m := ∞) (by simp)
  refine ⟨χ, hχ, hA.sub hdχ, ?_⟩
  intro x hx
  have hdA := ((hA x hx).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hdd := ((hdχ x hx).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hrepr := sub_fderiv_lineIntegral_eq hopen hs hA ha hx
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    simp only [curv, fderiv_sub hdA hdd, sub_apply]
    rw [((hχ x hx).contDiffAt (hopen.mem_nhds hx)).isSymmSndFDerivAt (by simp) v w]
    ring
  · change A x (x - a) - fderiv ℝ (lineIntegral A a) x (x - a) = 0
    rw [hrepr]
    simp [curv]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖A x v - fderiv ℝ (lineIntegral A a) x v‖ ≤ _
    rw [hrepr]
    let K := C * ‖x - a‖ * ‖v‖
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, t * K := by
        apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
          ((continuous_id.mul (continuous_const (y := K))).intervalIntegrable 0 1)
        filter_upwards with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le]
        exact mul_le_mul_of_nonneg_left
          (hF _ (chord_mem hs ha hx (by simpa only [uIcc_of_le zero_le_one] using
            (Ioc_subset_Icc_self ht))) _ _) ht.1.le
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        dsimp [K]
        ring

set_option maxHeartbeats 600000 in
/-- Averaging chord gauges over a compact support preserves smoothness. The residual
one-form is the average of the chord integrals of the curvature. -/
theorem exists_averagedGauge [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) {s T : Set V} (hopen : IsOpen s) (hs : Convex ℝ s) (hT : IsCompact T)
    (hTs : T ⊆ s) (hμ : μ T = 1) {A : V → V →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A s) :
    ∃ χ : V → ℝ, ContDiffOn ℝ ∞ χ s ∧ ∀ x ∈ s, ∀ v,
      A x v - fderiv ℝ χ x v =
        ∫ a in T, (∫ t in (0 : ℝ)..1, t * curv A (chord a x t) (x - a) v) ∂μ := by
  let f (x a : V) := lineIntegral A a x
  have hswap : ContDiff ℝ ∞ (fun p : V × V ↦ (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hf : ContDiffOn ℝ ∞ f.uncurry (s ×ˢ T) := by
    change ContDiffOn ℝ ∞ ((lineIntegral A).uncurry ∘ fun p : V × V ↦ (p.2, p.1)) (s ×ˢ T)
    exact (lineIntegral_smooth hopen hs hA).comp hswap.contDiffOn (fun _ hp ↦ ⟨hTs hp.2, hp.1⟩)
  have hfin : μ T ≠ ⊤ := by simp [hμ]
  refine ⟨fun x ↦ ∫ a in T, f x a ∂μ,
    hf.parametric_integral hopen hT Subset.rfl hfin, ?_⟩
  intro x hx v
  have hf1 : ContDiffOn ℝ 1 f.uncurry (s ×ˢ T) := hf.of_le (by simp)
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := μ) (hopen.mem_nhds hx)
    hT hfin Subset.rfl hf1
  let D (y a : V) := fderiv ℝ (fun z ↦ f z a) y
  have hc : ContinuousOn D.uncurry (s ×ˢ T) := (hf1.fderiv_left hopen (n := 0)).continuousOn
  have hcD : ContinuousOn (D x) T := hc.uncurry_left x hx
  have hiD := hcD.integrableOn_of_subset_isCompact hT hT.measurableSet Subset.rfl hfin
  have hiDv := (hcD.clm_apply (continuousOn_const (c := v))).integrableOn_of_subset_isCompact
    hT hT.measurableSet Subset.rfl hfin
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hiD]
  calc
    _ = (∫ _a in T, A x v ∂μ) - ∫ a in T, fderiv ℝ (fun z ↦ f z a) x v ∂μ := by
      simp [measureReal_def, hμ, D]
    _ = _ := by
      rw [← integral_sub (integrableOn_const hfin) hiDv]
      exact setIntegral_congr_fun hT.measurableSet fun a ha ↦
        sub_fderiv_lineIntegral_eq hopen hs hA (hTs ha) hx v

end Submission.Lib.RadialGauge
