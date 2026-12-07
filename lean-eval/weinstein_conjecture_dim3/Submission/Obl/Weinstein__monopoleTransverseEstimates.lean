import Submission.Lib.MonopoleVortices

namespace Submission.Obl.Weinstein__monopoleTransverseEstimates

open Submission.Lib.MonopoleVortices
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff

private noncomputable def strip : Set BoxSpace := Icc (-(1/2) : ℝ) (1/2) ×ˢ closedBall (0 : ℂ) (1/2)

private theorem strip_subset_box : strip ⊆ box := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, closedBall_subset_ball (by norm_num) hz⟩

private theorem exists_frame_bound {X Y : BoxSpace → BoxSpace} (hX : ContinuousOn X box)
    (hY : ContinuousOn Y box) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ strip, ‖X p‖ ≤ C ∧ ‖Y p‖ ≤ C := by
  have hcomp : IsCompact strip := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨a, ha⟩ := hcomp.exists_bound_of_continuousOn (hX.mono strip_subset_box)
  obtain ⟨b, hb⟩ := hcomp.exists_bound_of_continuousOn (hY.mono strip_subset_box)
  exact ⟨max 1 (max a b), le_max_left _ _, fun p hp ↦ ⟨(ha p hp).trans
    ((le_max_left a b).trans (le_max_right _ _)), (hb p hp).trans
    ((le_max_right a b).trans (le_max_right _ _))⟩⟩

private theorem cov_time_norm {D B : BoxSpace → ℂ} {W X Y : BoxSpace} {K C : ℝ}
    (hK : 0 ≤ K) (hX : ‖X‖ ≤ C) (hY : ‖Y‖ ≤ C) (hB : ∀ v, ‖B v‖ ≤ K * ‖v‖)
    (heq : ‖Complex.I * D W - B X + Complex.I * B Y‖ ≤ K) :
    ‖D W‖ ≤ K * (1 + 2 * C) := by
  let G := Complex.I * D W - B X + Complex.I * B Y
  calc
    ‖D W‖ = ‖G + B X - Complex.I * B Y‖ := by
      have h : G + B X - Complex.I * B Y = Complex.I * D W := by dsimp [G]; ring
      rw [h, norm_mul, Complex.norm_I, one_mul]
    _ ≤ (‖G‖ + ‖B X‖) + ‖Complex.I * B Y‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ K * (1 + 2 * C) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      nlinarith [hB X, hB Y, mul_le_mul_of_nonneg_left hX hK, mul_le_mul_of_nonneg_left hY hK]

/-- In temporal gauge, the first Dirac equation bounds the ordinary time derivative
of the first component uniformly in the large parameter. -/
theorem timeControl_of_monopoleBounds {r : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {f : ℕ → BoxSpace → ℂ} (hm : MonopoleBounds r τ f) : TimeControl f := by
  obtain ⟨K, X, Y, b, A, hK, hX, hY, _, hreg, hpt⟩ := hm
  obtain ⟨C, hC, hframe⟩ := exists_frame_bound hX.continuousOn hY.continuousOn
  let L := τ * (K * (1 + 2 * C))
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨fun n ↦ (hreg n).1.continuousOn, L, hL, ?_⟩
  intro n s z hs hz
  let g (w : ℝ) := f n (w,z)
  let J := Icc (-(1/2) : ℝ) (1/2)
  have hder (w : ℝ) (hw : w ∈ J) :
      HasDerivAt g (fderiv ℝ (f n) (w,z) (1,0)) w ∧ ‖fderiv ℝ (f n) (w,z) (1,0)‖ ≤ L := by
    let p : BoxSpace := (w,z)
    have hp : p ∈ strip := ⟨hw, ball_subset_closedBall hz⟩
    have hp' := strip_subset_box hp
    have hfn : DifferentiableAt ℝ (f n) (w,z) := ((hreg n).1.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp')).differentiableAt
      (by simp)
    refine ⟨((hfn.hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w z)).hasDerivAt), ?_⟩
    obtain ⟨hA, _, _, _, hB, Heq, _, _, _, _⟩ := hpt n p hp'
    have hb := cov_time_norm hK.le (hframe p hp).1 (hframe p hp).2 hB Heq
    change ‖cov (A n) (f n) p (τ⁻¹,0)‖ ≤ _ at hb
    simp only [cov, hA, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hb
    have hscale : (1, (0:ℂ)) = τ • ((τ⁻¹,0) : BoxSpace) := by simp [hτ.ne']
    change ‖fderiv ℝ (f n) p (1,0)‖ ≤ _
    rw [hscale, map_smul, norm_smul, Real.norm_of_nonneg hτ.le]
    exact mul_le_mul_of_nonneg_left hb hτ.le
  have h := (convex_Icc (-(1/2) : ℝ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hder w hw).1.hasDerivWithinAt) (fun w hw ↦ (hder w hw).2)
    (x := 0) (y := s) (by norm_num [J]) (by obtain ⟨ha,hb⟩ := abs_lt.mp hs; exact ⟨ha.le,hb.le⟩)
  simpa [g,Real.norm_eq_abs] using h

private theorem zero_slice_mem {z : ℂ} (hz : z ∈ disk) : ((0 : ℝ), z) ∈ box :=
  ⟨by norm_num, ball_subset_ball (by norm_num) hz⟩

/-- A transverse deficit persists over a fixed interval of time by the uniform
time bound. Integrating over that cylinder controls the area of every sublevel. -/
theorem slice_sublevel_area {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    {f : ℕ → BoxSpace → ℂ} (ht : TimeControl f) {K : ℝ}
    (henergy : ∀ n, r n * (∫ p in box, max 0 (1 - ‖f n p‖ ^ 2)) ≤ K) {c : ℝ} (hc : c < 1) :
    ∃ B : ℝ, ∀ n, r n * volume.real {z ∈ disk | ‖f n (0,z)‖ ≤ c} ≤ B := by
  obtain ⟨hcont, L, hL, htime⟩ := ht
  let d := (1 - max 0 c) / 2
  have hd : 0 < d := by dsimp [d]; linarith [max_lt (show (0:ℝ)<1 by norm_num) hc]
  have hd' : d ≤ 1/2 := by dsimp [d]; linarith [le_max_left (0:ℝ) c]
  let a := min (1/4) (d/L)
  have ha : 0 < a := lt_min (by norm_num) (div_pos hd hL)
  have ha' : L * a ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  let k := 1 - (1 - d)^2
  have hk : 0 < k := by dsimp [k]; nlinarith [mul_pos hd (show 0 < 2-d by linarith)]
  refine ⟨K / (k * a), fun n ↦ (le_div_iff₀ (mul_pos hk ha)).mpr ?_⟩
  let S := {z ∈ disk | ‖f n (0,z)‖ ≤ c}
  let I := Icc 0 a
  let U := I ×ˢ S
  have hdisk : IsOpen disk := isOpen_ball
  have hsn : ContinuousOn (fun z : ℂ ↦ ‖f n (0,z)‖) disk :=
    (hcont n).norm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ zero_slice_mem h)
  have hS : MeasurableSet S := by
    have h := hdisk.measurableSet.diff (hsn.isOpen_inter_preimage hdisk (isOpen_Ioi (a := c))).measurableSet
    convert h using 1
    ext z
    simp [S,not_lt]
  have hU : MeasurableSet U := measurableSet_Icc.prod hS
  have hass (p : BoxSpace) (hp : p ∈ U) : p ∈ box := by
    obtain ⟨ht, hz⟩ := hp
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2, show a ≤ 1/4 from min_le_left _ _]⟩,
      ball_subset_ball (by norm_num) hz.1⟩
  let G (p : BoxSpace) : ℝ := max 0 (1 - ‖f n p‖^2)
  have hpos (p : BoxSpace) (hp : p ∈ U) : k ≤ G p := by
    obtain ⟨hs, hz⟩ := hp
    have his : |p.1| < 1/2 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, show a ≤ 1/4 from min_le_left _ _]
    have hdiff := htime n p.1 p.2 his hz.1
    rw [abs_of_nonneg hs.1] at hdiff
    have hfp : ‖f n p‖ ≤ 1-d := calc
      ‖f n p‖ ≤ ‖f n p - f n (0,p.2)‖ + ‖f n (0,p.2)‖ := by simpa using norm_add_le (f n p - f n (0,p.2)) (f n (0,p.2))
      _ ≤ L * a + c := by gcongr; exact hdiff.trans (mul_le_mul_of_nonneg_left hs.2 hL.le); exact hz.2
      _ ≤ 1-d := by dsimp [d] at ha' ⊢; linarith [le_max_right (0:ℝ) c]
    apply le_trans _ (le_max_right _ _)
    dsimp [k]
    nlinarith [sq_nonneg (1-d-‖f n p‖), mul_nonneg (sub_nonneg.mpr hfp) (norm_nonneg (f n p))]
  have hbox : IsOpen box := isOpen_Ioo.prod isOpen_ball
  have hfin : volume box < ⊤ := ((isBounded_Ioo _ _).prod isBounded_ball).measure_lt_top
  have hG : IntegrableOn G box := by
    have hcg : ContinuousOn G box :=
      continuousOn_const.sup (continuousOn_const.sub ((hcont n).norm.pow 2))
    apply IntegrableOn.of_bound hfin (hcg.aestronglyMeasurable hbox.measurableSet) 1
    exact Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ G p)]
      exact max_le (by norm_num) (by nlinarith [sq_nonneg ‖f n p‖])
  have hgu := setIntegral_ge_of_const_le_real hU ((measure_mono (show U ⊆ box from hass)).trans_lt hfin).ne
    hpos (hG.mono_set hass)
  have hgi := setIntegral_mono_set hG (Eventually.of_forall (fun p ↦ le_max_left _ _ : ∀ p, 0 ≤ G p))
    (Eventually.of_forall (show ∀ p, p ∈ U → p ∈ box from hass))
  have hmeasure : volume.real U = a * volume.real S := by
    change volume.real (Icc 0 a ×ˢ S) = _
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le ha.le, sub_zero]
  rw [hmeasure] at hgu
  calc
    _ = r n * (k * (a * volume.real S)) := by ring
    _ ≤ r n * (∫ p in box, G p) := mul_le_mul_of_nonneg_left (hgu.trans hgi) (hr n)
    _ ≤ K := henergy n

private noncomputable abbrev j : ℂ →L[ℝ] BoxSpace := ContinuousLinearMap.inr ℝ ℝ ℂ

private noncomputable def sliceConnection (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (z : ℂ) :=
  (A (j z)).comp j

private theorem cov_slice (A : BoxSpace → BoxSpace →L[ℝ] ℝ) {f : BoxSpace → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (j z)) (v : ℂ) :
    cov (sliceConnection A) (f ∘ j) z v = cov A f (j z) (j v) := by
  delta cov
  rw [fderiv_comp z hf j.differentiableAt, j.fderiv]
  rfl

private theorem curv_slice {A : BoxSpace → BoxSpace →L[ℝ] ℝ} {z : ℂ}
    (hA : DifferentiableAt ℝ A (j z)) (v w : ℂ) :
    curv (sliceConnection A) z v w = curv A (j z) (j v) (j w) := by
  let P := (ContinuousLinearMap.compL ℝ ℂ BoxSpace ℝ).flip j
  have h : HasFDerivAt (sliceConnection A) (P.comp ((fderiv ℝ A (j z)).comp j)) z :=
    P.hasFDerivAt.comp z (hA.hasFDerivAt.comp z j.hasFDerivAt)
  delta curv
  rw [h.fderiv]
  rfl

private theorem cov_sub_smul (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (f : BoxSpace → ℂ)
    (p v W : BoxSpace) (a : ℝ) :
    cov A f p (v - a • W) = cov A f p v - (a:ℂ) * cov A f p W := by
  simp only [cov, map_sub, map_smul, Complex.ofReal_sub, smul_eq_mul, Complex.ofReal_mul,
    Complex.real_smul]
  ring

private theorem curv_sub_smul (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (p X Y W : BoxSpace) (a b : ℝ) :
    curv A p (X - a • W) (Y - b • W) =
      curv A p X Y + a * curv A p Y W + b * curv A p W X := by
  simp only [curv, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem spatial_eq_sub_time {τ : ℝ} (hτ : τ ≠ 0) (v : BoxSpace) :
    j v.2 = v - (τ * v.1) • ((τ⁻¹, 0) : BoxSpace) := by
  ext <;> simp [j, Prod.smul_mk]
  field_simp
  ring

private theorem norm_transverse_error {F G D B : ℂ} {a b C K L : ℝ} (hC : 0 ≤ C)
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hD : ‖D‖ ≤ L) (h : ‖F + Complex.I * G - Complex.I * B‖ ≤ K) :
    ‖F - (a : ℂ) * D + Complex.I * (G - (b : ℂ) * D)‖ ≤ K + ‖B‖ + 2 * C * L := by
  let P := F + Complex.I * G - Complex.I * B
  have h' : F - (a:ℂ)*D + Complex.I * (G - (b:ℂ)*D) =
      P + Complex.I * B - (a:ℂ)*D - Complex.I*((b:ℂ)*D) := by dsimp [P]; ring
  rw [h']
  calc
    _ ≤ ‖P + Complex.I * B - (a:ℂ)*D‖ + ‖Complex.I*((b:ℂ)*D)‖ := norm_sub_le _ _
    _ ≤ (‖P + Complex.I * B‖ + ‖(a:ℂ)*D‖) + ‖Complex.I*((b:ℂ)*D)‖ := by gcongr; apply norm_sub_le
    _ ≤ (‖P‖ + ‖Complex.I * B‖ + ‖(a:ℂ)*D‖) + ‖Complex.I*((b:ℂ)*D)‖ := by gcongr; apply norm_add_le
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [mul_le_mul ha hD (norm_nonneg _) hC, mul_le_mul hb hD (norm_nonneg _) hC]

private theorem curvature_error {G P Q u b r K C a d : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hb : |b| ≤ K / √r) (ha : |a| ≤ C) (hd : |d| ≤ C)
    (hg : |G - r * (u^2-b^2-1)| ≤ K) (hp : |P| ≤ K * √r) (hq : |Q| ≤ K * √r) :
    |G + a*P + d*Q - r*(u^2-1)| ≤ (K + K^2 + 2*C*K) * √r := by
  have hr' : 0 < r := by linarith
  have hroot : 1 ≤ √r := (Real.one_le_sqrt).mpr hr
  have hsq : r * b^2 ≤ K^2 := calc
    _ = (|b| * √r)^2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hr'.le]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (Real.sqrt_pos.mpr hr')).mp hb) 2
  have heq : G + a*P + d*Q - r*(u^2-1) = (G - r*(u^2-b^2-1)) + a*P + d*Q - r*b^2 := by ring
  rw [heq]
  calc
    _ ≤ |G - r*(u^2-b^2-1)| + |a*P| + |d*Q| + |r*b^2| := by
      grw [abs_sub, abs_add_le, abs_add_le]
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ r*b^2 by positivity)]
      nlinarith [mul_le_mul ha hp (abs_nonneg P) hC, mul_le_mul hd hq (abs_nonneg Q) hC,
        mul_le_mul_of_nonneg_left hroot (show 0 ≤ K + K^2 by positivity)]

/-- Restrict the connection to the transverse slice. The temporal gauge and the
time derivative estimate absorb the time components of both frame vectors. -/
theorem sliceBounds_of_monopoleBounds {r : ℕ → ℝ} {τ : ℝ} (hr : LargeScale r) (hτ : 0 < τ)
    {f : ℕ → BoxSpace → ℂ} (hm : MonopoleBounds r τ f) : SliceBounds r (fun n z ↦ f n (0,z)) := by
  have ht := timeControl_of_monopoleBounds hτ hm
  obtain ⟨K, X, Y, b, A, hK, hX, hY, harea, hreg, hpt⟩ := hm
  obtain ⟨C, hC, hframe⟩ := exists_frame_bound hX.continuousOn hY.continuousOn
  let P := τ * C
  let W : BoxSpace := (τ⁻¹,0)
  let D := K * (1 + 2 * C)
  let U := K + K * ‖W‖ + 2 * P * D
  let G := K + K^2 + 2 * P * K
  let L := max K (max U G)
  have hP : 0 ≤ P := mul_nonneg hτ.le (by linarith)
  have hKL : K ≤ L := le_max_left _ _
  have hUL : U ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hGL : G ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hmaps : MapsTo j disk box := fun _ hz ↦ zero_slice_mem hz
  have hreg' (n : ℕ) : ContDiffOn ℝ ∞ (f n ∘ j) disk ∧
      ContDiffOn ℝ ∞ (sliceConnection (A n)) disk :=
    ⟨(hreg n).1.comp j.contDiff.contDiffOn hmaps,
      ((hreg n).2.2.1.comp j.contDiff.contDiffOn hmaps).clm_comp contDiffOn_const⟩
  refine ⟨L, fun z ↦ (X (j z)).2, fun z ↦ (Y (j z)).2, fun n ↦ sliceConnection (A n),
    hK.trans_le hKL, (hX.continuousOn.comp j.continuous.continuousOn hmaps).snd,
    (hY.continuousOn.comp j.continuous.continuousOn hmaps).snd, fun z hz ↦ harea _ (hmaps hz),
    hreg', fun c hc ↦ slice_sublevel_area (fun n ↦ (zero_le_one.trans (hr.1 n))) ht
      (fun n ↦ (hreg n).2.2.2) hc, ?_⟩
  intro n z hz
  let p := j z
  have hp : p ∈ box := hmaps hz
  have hstrip : p ∈ strip := ⟨by norm_num [j,p], ball_subset_closedBall hz⟩
  let a := τ * (X p).1
  let d := τ * (Y p).1
  have habs (V : BoxSpace) (hV : ‖V‖ ≤ C) : |τ * V.1| ≤ P := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le V).trans hV) hτ.le
  have ha : |a| ≤ P := habs _ (hframe p hstrip).1
  have hd : |d| ≤ P := habs _ (hframe p hstrip).2
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_ball
  have hfn := ((hreg n).1.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hAn := ((hreg n).2.2.1.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨_, hf, hb, hDf, hDb, ht', hs, hF, hFY, hFX⟩ := hpt n p hp
  have hD : ‖cov (A n) (f n) p W‖ ≤ D :=
    cov_time_norm hK.le (hframe p hstrip).1 (hframe p hstrip).2 hDb ht'
  have hpos : 0 < r n := zero_lt_one.trans_le (hr.1 n)
  have hroot : 0 ≤ √(r n) := Real.sqrt_nonneg _
  refine ⟨hf.trans (by gcongr), fun v ↦ ?_, ?_, ?_⟩
  · change ‖cov (sliceConnection (A n)) (f n ∘ j) z v‖ ≤ _
    rw [cov_slice (A n) hfn]
    simpa [p,j,Prod.norm_def] using
      (hDf (j v)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hroot) (norm_nonneg _))
  · change ‖cov (sliceConnection (A n)) (f n ∘ j) z (X p).2 +
      Complex.I * cov (sliceConnection (A n)) (f n ∘ j) z (Y p).2‖ ≤ L
    rw [cov_slice (A n) hfn, cov_slice (A n) hfn, spatial_eq_sub_time hτ.ne' (X p),
      spatial_eq_sub_time hτ.ne' (Y p), cov_sub_smul, cov_sub_smul]
    exact (norm_transverse_error hP ha hd hD hs).trans ((by
      dsimp [U]; linarith [hDb W] : K + ‖cov (A n) (b n) p W‖ + 2*P*D ≤ U).trans hUL)
  · rw [curv_slice hAn, spatial_eq_sub_time hτ.ne' (X p), spatial_eq_sub_time hτ.ne' (Y p),
      curv_sub_smul]
    have hb' : |‖b n p‖| ≤ K / √(r n) := by rwa [abs_of_nonneg (norm_nonneg _)]
    exact (curvature_error (hr.1 n) hK.le hP hb' ha hd hF hFY hFX).trans
      (mul_le_mul_of_nonneg_right hGL hroot)

end Submission.Obl.Weinstein__monopoleTransverseEstimates

namespace Submission.Weinstein

open Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__monopoleTransverseEstimates

theorem monopoleTransverseEstimates (r : ℕ → ℝ) (τ : ℝ) (f : ℕ → BoxSpace → ℂ)
    (hr : LargeScale r) (hτ : 0 < τ) (hm : MonopoleBounds r τ f) :
    TimeControl f ∧ SliceBounds r (fun n z ↦ f n (0,z)) :=
  ⟨timeControl_of_monopoleBounds hτ hm, sliceBounds_of_monopoleBounds hr hτ hm⟩

end Submission.Weinstein
