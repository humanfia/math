import Submission.Lib.CutTorusFrameCap.Approximation
import Submission.Lib.CutTorusFrameCap.Continuous

/-! Smooth framed caps for the marked cutting circle of a four-disk torus.
Adapted from: here:o003
-/

namespace Submission.Lib.CutTorusFrameCap

open FramedDisk TetrahedronIntegral TetrahedronTorus
open Set Metric Topology Function
open scoped unitInterval ContDiff

noncomputable section

/-- A cylinder with the given cutting-circle frame on a collar of its first
end and the standard frame on a collar of its capped end. -/
structure SmoothCap (T : CutTorus) where
  degree : ℕ
  positive : 0 < degree
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < 1
  field : Base × E → E →L[ℝ] E
  smooth : ContDiff ℝ ∞ field
  invertible : ∀ z, Bijective (field z)
  periodic : ∀ s x, Function.Periodic (fun t ↦ field ((s,t),x)) 1
  start : ∀ s ≤ (1/4 : ℝ), ∀ t x, field ((s,t),x) = T.frame ((0,degree*t),x)
  finish : ∀ s ≥ (3/4 : ℝ), ∀ t x, field ((s,t),x) = ContinuousLinearMap.id ℝ E
  marked : ∀ s x, field ((s,0),x) = ContinuousLinearMap.id ℝ E
  collar : ∀ q x, radius ≤ ‖x‖ → field (q,x) = ContinuousLinearMap.id ℝ E

private abbrev Mat := E →L[ℝ] E
private abbrev idMat : Mat := ContinuousLinearMap.id ℝ E

private theorem safe_error (H : C(I × (I × E), Frame 4)) :
    ∃ ε > (0 : ℝ), ∀ (s t : I) (x : ↥(FixedDisk.ball 4)) (M : Mat),
      dist M (H (s,t,x)).val < ε → Bijective M := by
  let A (z : I × (I × ↥(FixedDisk.ball 4))) := (H (z.1,z.2.1,z.2.2.val)).val
  have hc : Continuous A := continuous_subtype_val.comp
    (H.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.subtype_val)))
  have ho : IsOpen {M : Mat | Bijective M} := by
    have eq : {M : Mat | Bijective M} = {M : Mat | M.IsInvertible} := by
      ext M
      exact ⟨fun h ↦ ⟨ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩, fun h ↦ h.bijective⟩
    rw [eq]
    exact ContinuousLinearMap.isOpen_setOfPred_isInvertible
  obtain ⟨ε,hε,he⟩ := (isCompact_range hc).exists_thickening_subset_open ho
    (fun _ ⟨z,hz⟩ ↦ hz ▸ (H (z.1,z.2.1,z.2.2.val)).property)
  exact ⟨ε,hε,fun s t x M h ↦ he (mem_thickening_iff.mpr ⟨A (s,t,x), ⟨_,rfl⟩,h⟩)⟩

private def blend (s : ℝ) (L : Mat) : Mat := (1-s) • L + s • idMat

private theorem blend_id (s : ℝ) : blend s idMat = idMat := by
  apply ContinuousLinearMap.ext
  intro v
  change (1-s) • v + s • v = v
  rw [← add_smul, sub_add_cancel, one_smul]

private theorem blend_zero (L : Mat) : blend 0 L = L := by
  apply ContinuousLinearMap.ext
  intro v
  change (1-(0:ℝ)) • L v + (0:ℝ) • v = L v
  simp

private theorem blend_one (L : Mat) : blend 1 L = idMat := by
  apply ContinuousLinearMap.ext
  intro v
  change (1-(1:ℝ)) • L v + (1:ℝ) • v = v
  simp

/-- Smooth the difference from a periodic affine interpolation on the circle.
Approximation preserves the zero values at the ends, marked angle and collar,
and the uniform error bound preserves invertibility. -/
theorem exists_smooth_cap (T : CutTorus) (e : (Fin 4 → I) ≃ₜ ↥(FixedDisk.ball 4))
    (he : ∀ u, u ∈ Cube.boundary _ ↔ ‖(e u).val‖ = 1)
    (ht : ∀ a : HomotopyGroup.Pi 5 (Frame 4) (standard 4), IsOfFinOrder a) :
    Nonempty (SmoothCap T) := by
  obtain ⟨d,hd,R,hR,hR1,H,hstart,hend,hside,hout⟩ := exists_continuous_cap T e he ht
  let J (t : ℝ) (x : E) := T.frame ((0,d*t),x)
  have hJ (x : E) : Function.Periodic (fun t ↦ J t x) 1 := by
    intro t
    change T.frame ((0,d*(t+1)),x) = _
    rw [mul_add]
    exact (T.periodic_frame 0 x).nat_mul d (d*t)
  have hJ0 (x) : J 0 x = idMat := by change T.frame ((0,d*0),x) = _; simpa using T.marked x
  have hJ1 (x) : J 1 x = idMat := (by simpa using hJ x 0 : J 1 x = J 0 x).trans (hJ0 x)
  have hJout (t : I) (x) (hx : R ≤ ‖x‖) : J t x = idMat :=
    (hstart t x).symm.trans (congrArg Subtype.val (hout 0 t x hx))
  let B (z : Base × E) := blend z.1.1 (J z.1.2 z.2)
  have hB : ContDiff ℝ ∞ B := by
    have hmat : ContDiff ℝ ∞ (fun z : Base × E ↦ J z.1.2 z.2) :=
      T.smooth_frame.comp ((contDiff_const.prodMk (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
    exact ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).smul hmat).add
      ((contDiff_fst.comp contDiff_fst).smul contDiff_const)
  let D (z : I × (I × E)) := (H z).val - B ((z.1,z.2.1),z.2.2)
  have hD : Continuous D := (continuous_subtype_val.comp H.continuous).sub
    (hB.continuous.comp ((continuous_fst.subtype_val.prodMk continuous_snd.fst.subtype_val).prodMk continuous_snd.snd))
  have hb (s : I) (x : E) : D (s,0,x) = 0 ∧ D (s,1,x) = 0 := by
    obtain ⟨h₀,h₁⟩ := hside s x
    change (H (s,0,x)).val - blend s (J 0 x) = 0 ∧ (H (s,1,x)).val - blend s (J 1 x) = 0
    rw [h₀,h₁,hJ0,hJ1,blend_id]
    exact ⟨sub_self idMat,sub_self idMat⟩
  obtain ⟨ε,hε,hsafe⟩ := safe_error H
  obtain ⟨C,hC,hper,hclose,hzero⟩ := approximate_periodic hD hb hε
  let M := B + C
  have hM : ContDiff ℝ ∞ M := hB.add hC
  have hMp (s : ℝ) (x : E) : Function.Periodic (fun t ↦ M ((s,t),x)) 1 := by
    intro t
    change blend s (J (t+1) x) + C ((s,t+1),x) = _
    exact congrArg₂ (· + ·) (congrArg (blend s) (hJ x t)) (hper s x t)
  have exact_zero (s t : I) (x : E) (h : (H (s,t,x)).val = B ((s,t),x)) :
      M ((s,t),x) = (H (s,t,x)).val := by
    change B ((s,t),x) + C ((s,t),x) = _
    rw [hzero s t x (sub_eq_zero.mpr h), add_zero, ← h]
  have m0 (t : I) (x) : M ((0,t),x) = J t x := by
    refine (exact_zero 0 t x ?_).trans (hstart t x)
    rw [hstart]
    exact (blend_zero (J t x)).symm
  have m1 (t : I) (x) : M ((1,t),x) = idMat := by
    have hval : (H (1,t,x)).val = idMat := congrArg Subtype.val (hend t x)
    refine (exact_zero 1 t x ?_).trans hval
    rw [hval]
    exact (blend_one (J t x)).symm
  have mark (s : I) (x) : M ((s,0),x) = idMat := by
    have hval : (H (s,0,x)).val = idMat := congrArg Subtype.val (hside s x).1
    refine (exact_zero s 0 x ?_).trans hval
    rw [hval]
    change idMat = blend s (J 0 x)
    rw [hJ0,blend_id]
  have mout (s t : I) x (hx : R ≤ ‖x‖) : M ((s,t),x) = idMat := by
    have hval : (H (s,t,x)).val = idMat := congrArg Subtype.val (hout s t x hx)
    refine (exact_zero s t x ?_).trans hval
    change _ = blend s (J t x)
    rw [hval,hJout t x hx,blend_id]
  have hinv (s t : I) (x : E) : Bijective (M ((s,t),x)) := by
    by_cases hx : ‖x‖ ≤ 1
    · apply hsafe s t ⟨x,mem_closedBall_zero_iff.mpr hx⟩
      have h := hclose s t x
      rw [dist_eq_norm] at h ⊢
      refine lt_of_eq_of_lt (congrArg norm ?_) h
      change B ((s,t),x) + C ((s,t),x) - (H (s,t,x)).val = C ((s,t),x) - ((H (s,t,x)).val - B ((s,t),x))
      abel
    · rw [mout s t x (hR1.le.trans (le_of_not_ge hx))]
      exact Function.bijective_id
  let θ (s : ℝ) := Real.smoothTransition (2*s-1/2)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let u (s : ℝ) : I := ⟨θ s, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let v (t : ℝ) : I := ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let W (z : Base × E) := M ((θ z.1.1,z.1.2),z.2)
  refine ⟨⟨d,hd,R,hR,hR1,W,hM.comp (((hθ.comp (contDiff_fst.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd), ?_, fun s x ↦ hMp (θ s) x, ?_, ?_, fun s x ↦ mark (u s) x, ?_⟩⟩
  · rintro ⟨⟨s,t⟩,x⟩
    change Bijective (M ((θ s,t),x))
    rw [← periodic_fract (hMp (θ s) x) t]
    exact hinv (u s) (v t) x
  · intro s hs t x
    have hst : θ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    change M ((θ s,t),x) = J t x
    rw [hst, ← periodic_fract (hMp 0 x) t, ← periodic_fract (hJ x) t]
    exact m0 (v t) x
  · intro s hs t x
    have hst : θ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    change M ((θ s,t),x) = idMat
    rw [hst, ← periodic_fract (hMp 1 x) t]
    exact m1 (v t) x
  · rintro ⟨s,t⟩ x hx
    change M ((θ s,t),x) = idMat
    rw [← periodic_fract (hMp (θ s) x) t]
    exact mout (u s) (v t) x hx

private def turns (z : ℂ) := z.arg / (2 * Real.pi)

private theorem smooth_turns {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ turns z := by
  have ha : ContDiffAt ℝ ∞ Complex.arg z := by
    rw [show Complex.arg = Complex.im ∘ Complex.log from funext fun w ↦ (Complex.log_im w).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  exact ha.div_const _

private theorem turns_neg {z : ℂ} (hz : z ≠ 0) :
    turns (-z) + 1/2 = turns z ∨ turns (-z) + 1/2 = turns z + 1 := by
  have hπ := Real.pi_pos.ne'
  by_cases h : 0 < z.im ∨ z.im = 0 ∧ z.re < 0
  · left
    rw [turns, turns, Complex.arg_neg_eq_arg_sub_pi_iff.mpr h]
    field_simp
    ring
  · right
    have h' : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re := by
      rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact Or.inl hi
      · refine Or.inr ⟨hi,lt_of_le_of_ne (le_of_not_gt (fun hr ↦ h (.inr ⟨hi,hr⟩))) ?_⟩
        exact fun e ↦ hz (Complex.ext e.symm hi)
      · exact (h (Or.inl hi)).elim
    rw [turns, turns, Complex.arg_neg_eq_arg_add_pi_iff.mpr h']
    field_simp
    ring

/-- The cap in the complex disk, including a smooth extension across its rim. -/
def SmoothCap.round {T : CutTorus} (K : SmoothCap T) (z : ℂ × E) : Mat :=
  K.field ((1-‖z.1‖, turns z.1),z.2)

theorem SmoothCap.round_smooth {T : CutTorus} (K : SmoothCap T) : ContDiff ℝ ∞ K.round := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z.1 = 0
  · have hm : {w : ℂ × E | ‖w.1‖ < 1/4} ∈ 𝓝 z :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds (by simp [h])
    apply (contDiffAt_const (c := idMat)).congr_of_eventuallyEq
    filter_upwards [hm] with w hw
    exact K.finish _ (by change ‖w.1‖ < 1/4 at hw; linarith) _ _
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ × E ↦ 1-‖w.1‖) z :=
    contDiffAt_const.sub ((contDiffAt_norm ℝ h).comp z contDiffAt_fst)
  by_cases hpos : z.1 ∈ Complex.slitPlane
  · exact K.smooth.contDiffAt.comp z
      ((hr.prodMk ((smooth_turns hpos).comp z contDiffAt_fst)).prodMk contDiffAt_snd)
  · have hn : -z.1 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hpos ⊢
      push Not at hpos
      left
      simp only [Complex.neg_re, neg_pos]
      exact lt_of_le_of_ne hpos.1 (fun e ↦ h (Complex.ext e hpos.2))
    have hs : ContDiffAt ℝ ∞ (fun w : ℂ × E ↦ K.field ((1-‖w.1‖,turns (-w.1)+1/2),w.2)) z :=
      K.smooth.contDiffAt.comp z ((hr.prodMk
        (((smooth_turns hn).comp z contDiffAt_fst.neg).add contDiffAt_const)).prodMk contDiffAt_snd)
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne h] with w hw
    change K.field ((1-‖w.1‖,turns w.1),w.2) = _
    rcases turns_neg hw with eq | eq <;> rw [eq]
    exact (K.periodic _ _ _).symm

theorem SmoothCap.round_polar {T : CutTorus} (K : SmoothCap T) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : E) :
    K.round (r • (Circle.exp (2 * Real.pi * t) : ℂ),x) = K.field ((1-r,t),x) := by
  let u := Circle.exp (2 * Real.pi * t)
  have hu : ‖(u:ℂ)‖ = 1 := Circle.norm_coe u
  have he : Circle.exp ((u:ℂ).arg) = Circle.exp (2 * Real.pi * t) := Circle.exp_arg u
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have ht : turns (r • (u:ℂ)) = t + k := by
    change (↑r * (u:ℂ)).arg / (2 * Real.pi) = _
    rw [Complex.arg_real_mul _ hr, hk]
    field_simp
  change K.field ((1-‖r • (u:ℂ)‖,turns (r • (u:ℂ))),x) = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,ht]
  simpa using (K.periodic (1-r) x).int_mul k t

theorem SmoothCap.round_core {T : CutTorus} (K : SmoothCap T) {w : ℂ} (hw : ‖w‖ ≤ 1/4) (x : E) :
    K.round (w,x) = ContinuousLinearMap.id ℝ E :=
  K.finish _ (by linarith) _ _

theorem SmoothCap.round_rim {T : CutTorus} (K : SmoothCap T) {r : ℝ} (hr : 3/4 ≤ r)
    (t : ℝ) (x : E) :
    K.round (r • (Circle.exp (2 * Real.pi * t) : ℂ),x) = T.frame ((0,K.degree*t),x) :=
  (K.round_polar (by linarith) t x).trans (K.start _ (by linarith) t x)

theorem SmoothCap.round_invertible {T : CutTorus} (K : SmoothCap T) (z : ℂ × E) :
    Bijective (K.round z) := K.invertible _

theorem SmoothCap.round_collar {T : CutTorus} (K : SmoothCap T) (w : ℂ) {x : E}
    (hx : K.radius ≤ ‖x‖) : K.round (w,x) = ContinuousLinearMap.id ℝ E := K.collar _ x hx

end
end Submission.Lib.CutTorusFrameCap
