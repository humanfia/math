-- Adapted from: here:o107
import Mathlib

/-! Relative rounding of two nonlinearly parametrized smooth branches of a locally
injective map across a hyperplane, with support and conical width control. -/

namespace Submission.Lib.SmoothFaceSplicing

open Set Filter Function
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem interpolate_transverse {D : E →L[ℝ] E} {L : E →L[ℝ] ℝ} {n : E}
    (hn : L n = 1) (tangent : ∀ z, L z = 0 → D z = z) (pos : 0 < L (D n))
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    Injective ((1-s) • ContinuousLinearMap.id ℝ E + s • D) := by
  have transverse (z : E) : L (D z) = L z * L (D n) := by
    have h := congrArg L (tangent (z - L z • n) (by simp [hn]))
    simp only [map_sub, map_smul, smul_eq_mul, hn, mul_one, sub_self] at h
    exact sub_eq_zero.mp h
  have hpos : 0 < (1-s) + s*L (D n) := by
    rcases hs.1.eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h pos)
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro z he
  change (1-s) • z + s • D z = 0 at he
  have hL := congrArg L he
  rw [map_add, map_smul, map_smul, map_zero, transverse z] at hL
  change (1-s)*L z + s*(L z * L (D n)) = 0 at hL
  have hz : ((1-s)+s*L (D n))*L z = 0 := by linear_combination hL
  rw [tangent z ((mul_eq_zero.mp hz).resolve_left hpos.ne'), ← add_smul] at he
  simpa using he

private theorem normalized_branches {k : E → E} {a n : E} {D : E →L[ℝ] E}
    {L : E →L[ℝ] ℝ} (ha : L a = 0) (hn : L n = 1) (hka : k a = a)
    (hk : HasFDerivAt k D a) (inj : Injective D)
    (fix : ∀ᶠ y in 𝓝 a, L y = 0 → k y = y)
    (side : ∀ᶠ y in 𝓝 a, 0 < L y → 0 < L (k y))
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    Injective ((1-s) • ContinuousLinearMap.id ℝ E + s • D) := by
  let line (z : E) (t : ℝ) := a + t • z
  have line₀ (z : E) : line z 0 = a := by simp [line]
  have dline (z : E) : HasDerivAt (line z) z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add a
    rw [one_smul] at h
    exact h
  have tends (z : E) : Tendsto (line z) (𝓝 0) (𝓝 a) := line₀ z ▸ (dline z).continuousAt.tendsto
  have tangent (z : E) (hz : L z = 0) : D z = z := by
    have eq : k ∘ line z =ᶠ[𝓝 0] line z := by
      filter_upwards [(tends z).eventually fix] with t h using h (by simp [line, hz, ha])
    exact ((hk.comp_hasDerivAt_of_eq _ (dline z) (line₀ z).symm).congr_of_eventuallyEq eq.symm).unique
      (dline z)
  have hder := L.hasFDerivAt.comp_hasDerivAt 0 (hk.comp_hasDerivAt_of_eq _ (dline n) (line₀ n).symm)
  have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  have hnorm : 0 ≤ L (D n) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [((tends n).eventually side).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h ht
    have ht' : 0 < t := ht
    have hpos : 0 < L (k (line n t)) := h (by simpa [line, ha, hn] using ht')
    simpa [slope_def_module, line₀, hka, ha, smul_eq_mul] using
      (mul_nonneg (inv_nonneg.mpr ht'.le) hpos.le)
  have hne : L (D n) ≠ 0 := by
    intro h
    have he := inj (tangent (D n) h)
    rw [he, hn] at h
    exact one_ne_zero h
  exact interpolate_transverse hn tangent (lt_of_le_of_ne hnorm hne.symm) hs

/-- Local injectivity of the glued map and agreement on the face force every
convex combination of its two one-sided derivatives to be nonsingular. -/
theorem regular_derivative_segment [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ)
    {a n : E} (ha : L a = 0) (hn : L n = 1) {u v : E → E}
    (hface : ∀ᶠ y in 𝓝 a, L y = 0 → u y = v y)
    (hu : ContDiffAt ℝ 1 u a) (hv : DifferentiableAt ℝ v a)
    (hDu : Injective (fderiv ℝ u a)) (hDv : Injective (fderiv ℝ v a))
    {N : Set E} (hN : N ∈ 𝓝 a) (hinj : InjOn (fun y => if L y ≤ 0 then u y else v y) N)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    Injective ((1-s) • fderiv ℝ u a + s • fderiv ℝ v a) := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ u a)
    (LinearMap.ker_eq_bot.mpr hDu) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hDu))
  have du : HasFDerivAt u (A : E →L[ℝ] E) a := (hu.differentiableAt one_ne_zero).hasFDerivAt
  have du' := hu.hasStrictFDerivAt du one_ne_zero
  let j := du'.localInverse u A a
  let k := j ∘ v
  let D := A.symm.toContinuousLinearMap.comp (fderiv ℝ v a)
  have value := hface.self_of_nhds ha
  have hi : HasFDerivAt j (A.symm : E →L[ℝ] E) (v a) := value ▸ du'.to_localInverse.hasFDerivAt
  have hk : HasFDerivAt k D a := hi.comp a hv.hasFDerivAt
  have hk₀ : k a = a := (congrArg j value.symm).trans du'.localInverse_apply_image
  have hf : ∀ᶠ y in 𝓝 a, L y = 0 → k y = y := by
    filter_upwards [hface, du'.eventually_left_inverse] with y hy hj h
    exact (congrArg j (hy h).symm).trans hj
  have lt_side : ∀ᶠ y in 𝓝 a, 0 < L y → 0 < L (k y) := by
    have hright : ∀ᶠ y in 𝓝 a, u (k y) = v y :=
      hv.continuousAt.tendsto.eventually (value ▸ du'.eventually_right_inverse)
    have tk : Tendsto k (𝓝 a) (𝓝 a) := by simpa only [hk₀] using hk.continuousAt.tendsto
    filter_upwards [hright, hN, tk.eventually hN] with y hright hy hky hpos
    by_contra! hn
    have he : k y = y := hinj hky hy (by simpa [hn, hpos.not_ge] using hright)
    exact hpos.not_ge (he ▸ hn)
  have hreg := normalized_branches ha hn hk₀ hk (A.symm.injective.comp hDv) hf lt_side hs
  intro z w he
  apply hreg
  change (1-s) • z + s • A.symm (fderiv ℝ v a z) = (1-s) • w + s • A.symm (fderiv ℝ v a w)
  change (1-s) • A z + s • fderiv ℝ v a z = (1-s) • A w + s • fderiv ℝ v a w at he
  simpa only [map_add, map_smul, A.symm_apply_apply] using congrArg A.symm he

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Function Metric Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a compact face patch, regularity of the derivative segments at height
zero persists throughout a thin band under a uniform operator perturbation. -/
theorem face_operator_margin {K : Set E} (hK : IsCompact K) (L : E →L[ℝ] ℝ)
    {A B : E → E →L[ℝ] E} (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hreg : ∀ x ∈ K, L x = 0 → ∀ t ∈ Icc (0:ℝ) 1, Injective ((1-t) • A x + t • B x)) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, |L x| < η → ∀ t ∈ Icc (0:ℝ) 1,
      ∀ e : E →L[ℝ] E, ‖e‖ < η → Injective (((1-t) • A x + t • B x) + e) := by
  let T := K ×ˢ Icc (0:ℝ) 1
  let J (z : E × ℝ) : ℝ × (E →L[ℝ] E) := (L z.1, (1-z.2) • A z.1 + z.2 • B z.1)
  have cA : ContinuousOn (fun z : E × ℝ => A z.1) T :=
    hA.comp continuous_fst.continuousOn (fun _ h => h.1)
  have cB : ContinuousOn (fun z : E × ℝ => B z.1) T :=
    hB.comp continuous_fst.continuousOn (fun _ h => h.1)
  have cJ : ContinuousOn J T := (L.continuous.comp continuous_fst).continuousOn.prodMk
    (((continuous_const.sub continuous_snd).continuousOn.smul cA).add (continuous_snd.continuousOn.smul cB))
  let U := {p : ℝ × (E →L[ℝ] E) | p.1 ≠ 0} ∪ {p | Injective p.2}
  have hU : IsOpen U := ((isClosed_eq continuous_fst continuous_const).isOpen_compl).union
    (ContinuousLinearMap.isOpen_injective.preimage continuous_snd)
  have inside : J '' T ⊆ U := by
    rintro _ ⟨⟨x,t⟩, ⟨hx,ht⟩, rfl⟩
    by_cases h : L x = 0
    · exact Or.inr (hreg x hx h t ht)
    · exact Or.inl h
  obtain ⟨η, hη, good⟩ := ((hK.prod isCompact_Icc).image_of_continuousOn cJ).exists_thickening_subset_open hU inside
  refine ⟨η, hη, ?_⟩
  intro x hx hL t ht e he
  let D := (1-t) • A x + t • B x
  have near : (0, D+e) ∈ thickening η (J '' T) := by
    apply mem_thickening_iff.mpr ⟨J (x,t), mem_image_of_mem J (show (x,t) ∈ T from ⟨hx,ht⟩), ?_⟩
    change max (dist (0 : ℝ) (L x)) (dist (D+e) D) < η
    simpa only [dist_zero_left, Real.norm_eq_abs, dist_eq_norm, zero_sub, abs_neg, add_sub_cancel_left] using max_lt hL he
  exact (good near).resolve_left (fun h => h rfl)

/-- Two smooth formulas equal on a flat interface differ by at most a fixed
multiple of the height in a small band around a compact patch. -/
theorem face_difference_bound {K N : Set E} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (L : E →L[ℝ] ℝ) (n : E) (hn : L n = 1) {u v : E → E}
    (hu : ContDiffOn ℝ 1 u N) (hv : ContDiffOn ℝ 1 v N)
    (agree : ∀ x ∈ N, L x = 0 → u x = v x) :
    ∃ r > 0, ∃ C > (0:ℝ), ∀ x ∈ K, |L x| ≤ r → ‖v x - u x‖ ≤ C * |L x| := by
  obtain ⟨R, hR, hsub⟩ := hK.exists_cthickening_subset_open hN hKN
  let T := cthickening R K
  let g := v - u
  have hg : ContDiffOn ℝ 1 g N := hv.sub hu
  obtain ⟨M, bound⟩ := (hK.cthickening (r := R)).exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hN le_rfl).mono hsub)
  let r := R / (1 + ‖n‖)
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : r*‖n‖ ≤ R := by
    have he : r*(1+‖n‖) = R := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨r, hr, |M| *(1+‖n‖)+1, by positivity, ?_⟩
  intro x hx ht
  let y := x - L x • n
  have ymem : y ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, show y-x = -(L x • n) by dsimp [y]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg n)).trans hrR
  have ballsub : closedBall x R ⊆ T := closedBall_subset_cthickening hx R
  have yN := hsub (ballsub ymem)
  have hy : g y = 0 := sub_eq_zero.mpr (agree y yN (by simp [y,hn])).symm
  have est := (convex_closedBall x R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hg.contDiffAt (hN.mem_nhds (hsub (ballsub hz)))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => bound z (ballsub hz)) ymem (mem_closedBall_self hR.le)
  rw [hy, sub_zero, show x-y = L x • n by dsimp [y]; abel, norm_smul, Real.norm_eq_abs] at est
  change ‖g x‖ ≤ _
  apply est.trans
  calc
    M * (|L x| * ‖n‖) = (M*‖n‖)*|L x| := by ring
    _ ≤ (|M| *(1+‖n‖)+1)*|L x| := by
      gcongr
      have h := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg n)
      linarith [abs_nonneg M]

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Set Filter
open scoped Topology ContDiff

/-- A transition in logarithmic coordinates has an arbitrarily small
derivative in the radial direction t∂/∂t. It is constant on a full neighborhood
of zero and agrees exactly with one from radius one onward. -/
theorem slow_transition {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ : ℝ → ℝ) (a : ℝ), 0 < a ∧ ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t, t ≤ a → θ t = 0) ∧ (∀ t, 1 ≤ t → θ t = 1) ∧
      ∀ t, |t * deriv θ t| < ε := by
  let χ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hχ.continuous_deriv (by simp)).continuousOn
  let M := (|C|+1)/ε
  have hM : 0 < M := div_pos (by positivity) hε
  have hbound : C/M < ε := by
    rw [div_lt_iff₀ hM]
    have : ε*M = |C|+1 := by dsimp [M]; field_simp
    linarith [le_abs_self C]
  let a := Real.exp (-M)
  have ha : 0 < a := Real.exp_pos _
  let q (t : ℝ) := 1 + Real.log t / M
  let θ (t : ℝ) := if 0 < t then χ (q t) else 0
  have hpos (t : ℝ) (ht : 0 < t) : θ =ᶠ[𝓝 t] χ ∘ q := by
    filter_upwards [lt_mem_nhds ht] with y hy using ite_eq_left hy
  have hzero (t : ℝ) (ht : t ≤ a) : θ t = 0 := by
    by_cases ht' : 0 < t
    · rw [(hpos t ht').self_of_nhds]
      apply Real.smoothTransition.zero_of_nonpos
      have hlog : Real.log t ≤ -M := (Real.log_le_iff_le_exp ht').mpr ht
      change 1 + Real.log t / M ≤ 0
      have : Real.log t / M ≤ -1 := (div_le_iff₀ hM).mpr (by linarith)
      linarith
    · exact ite_eq_right ht'
  have hone (t : ℝ) (ht : 1 ≤ t) : θ t = 1 := by
    rw [(hpos t (zero_lt_one.trans_le ht)).self_of_nhds]
    exact Real.smoothTransition.one_of_one_le (by
      dsimp [q]; linarith [div_nonneg (Real.log_nonneg ht) hM.le])
  have smooth : ContDiff ℝ ∞ θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : 0 < t
    · exact (hχ.contDiffAt.comp t (contDiffAt_const.add
        ((Real.contDiffAt_log.mpr ht.ne').div_const M))).congr_of_eventuallyEq (hpos t ht)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds ((le_of_not_gt ht).trans_lt ha)] with y hy using hzero y hy.le
  refine ⟨θ, a, ha, smooth, ?_, hzero, hone, ?_⟩
  · intro t
    by_cases ht : 0 < t
    · rw [(hpos t ht).self_of_nhds]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp [θ, ht]
  · intro t
    by_cases ht : t < a
    · have eq : θ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht] with y hy using hzero y hy.le
      simpa [eq.deriv_eq] using hε
    by_cases ht' : 1 < t
    · have eq : θ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds ht'] with y hy using hone y hy.le
      simpa [eq.deriv_eq] using hε
    have tp : 0 < t := ha.trans_le (le_of_not_gt ht)
    have hq : q t ∈ Icc 0 1 := by
      have lo : -M ≤ Real.log t := (Real.le_log_iff_exp_le tp).mpr (le_of_not_gt ht)
      have hi : Real.log t ≤ 0 := Real.log_nonpos tp.le (le_of_not_gt ht')
      change 0 ≤ 1 + Real.log t / M ∧ 1 + Real.log t / M ≤ 1
      constructor
      · have : -1 ≤ Real.log t / M := (le_div_iff₀ hM).mpr (by linarith)
        linarith
      · linarith [div_nonpos_of_nonpos_of_nonneg hi hM.le]
    have d : HasDerivAt q (t⁻¹ / M) t := ((Real.hasDerivAt_log tp.ne').div_const M).const_add 1
    have deq := (((hχ.differentiable (by simp) (q t)).hasDerivAt.comp t d).congr_of_eventuallyEq
      (hpos t tp)).deriv
    rw [deq, show t * (deriv χ (q t) * (t⁻¹ / M)) = deriv χ (q t) / M by field_simp]
    rw [abs_div, abs_of_pos hM]
    exact (div_le_div_of_nonneg_right (hC _ hq) hM.le).trans_lt hbound

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Set Function
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of the normalized height has one term from the plane
and one from the variation in width. -/
private theorem scale_height {L : E →L[ℝ] ℝ} {w : E → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w x) (hx : 0 < w x) :
    HasFDerivAt (fun y => L y / w y)
      ((w x)⁻¹ • (L - (L x / w x) • fderiv ℝ w x)) x := by
  have hi := (hasDerivAt_inv (𝕜 := ℝ) hx.ne').comp_hasFDerivAt (𝕜 := ℝ) x hw.hasFDerivAt
  have hq := L.hasFDerivAt.fun_mul hi
  simp only [comp_apply, ← div_eq_mul_inv] at hq
  apply hq.congr_fderiv
  ext z
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp [hx.ne']
  ring

/-- The rank-one error in the derivative of a smooth blend stays uniformly
small even when the width tends to zero. -/
theorem splice_derivative_error (L : E →L[ℝ] ℝ) {θ : ℝ → ℝ} {w : E → ℝ}
    {x d : E} {C η : ℝ} (hC : 0 < C) (ht : L x ∈ Icc 0 (w x)) (hx : 0 < w x)
    (hw : DifferentiableAt ℝ w x) (hDw : ‖fderiv ℝ w x‖ ≤ 1)
    (hθ : Differentiable ℝ θ) (hd : ‖d‖ ≤ C * |L x|)
    (small : ∀ z, |z * deriv θ z| < η / (C*(‖L‖+1))) :
    ‖(fderiv ℝ (fun y => θ (L y / w y)) x).smulRight d‖ < η := by
  let z := L x / w x
  have hz : z ∈ Icc 0 1 := ⟨div_nonneg ht.1 hx.le, (div_le_one₀ hx).mpr ht.2⟩
  have dd := ((hθ _).hasDerivAt.comp_hasFDerivAt x (scale_height hw hx (L := L))).fderiv
  have eq : fderiv ℝ (fun y => θ (L y / w y)) x =
      (deriv θ z / w x) • (L - z • fderiv ℝ w x) := by
    simpa only [smul_smul, div_eq_mul_inv, z, Function.comp_def] using dd
  have nD : ‖L - z • fderiv ℝ w x‖ ≤ ‖L‖+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact add_le_add_right ((mul_le_mul hz.2 hDw (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) _
  have hd' : ‖d‖ ≤ C * (z*w x) := by simpa only [z, div_mul_cancel₀ _ hx.ne', abs_of_nonneg ht.1] using hd
  have hc : 0 < C*(‖L‖+1) := mul_pos hC (by positivity)
  rw [ContinuousLinearMap.norm_smulRight_apply, eq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx]
  calc
    |deriv θ z| / w x * ‖L - z • fderiv ℝ w x‖ * ‖d‖ ≤
        (|deriv θ z| / w x * (‖L‖+1)) * (C*(z*w x)) := by gcongr
    _ = |z * deriv θ z| * (C*(‖L‖+1)) := by
      rw [abs_mul, abs_of_nonneg hz.1]
      field_simp
    _ < η := (lt_div_iff₀ hc).mp (small z)

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Function Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The right branch has weight zero on the left. At zero width the
two branches meet along the original sharp interface. -/
noncomputable def faceWeight (θ : ℝ → ℝ) (w t : ℝ) : ℝ :=
  if 0 < w then θ (t/w) else if t ≤ 0 then 0 else 1

noncomputable def faceSplice (θ : ℝ → ℝ) (L : E →L[ℝ] ℝ) (w : E → ℝ)
    (u v : E → E) (x : E) : E := u x + faceWeight θ (w x) (L x) • (v x-u x)

theorem faceWeight_apply (θ : ℝ → ℝ) (w t : ℝ) :
    faceWeight θ w t = if 0 < w then θ (t/w) else if t ≤ 0 then 0 else 1 := rfl

theorem faceSplice_apply (θ : ℝ → ℝ) (L : E →L[ℝ] ℝ) (w : E → ℝ) (u v : E → E) (x : E) :
    faceSplice θ L w u v x = u x + faceWeight θ (w x) (L x) • (v x-u x) := rfl

theorem faceSplice_outside {θ : ℝ → ℝ} (left : ∀ t, t ≤ 0 → θ t = 0)
    (right : ∀ t, 1 ≤ t → θ t = 1) (L : E →L[ℝ] ℝ) (w : E → ℝ) (u v : E → E) {x : E}
    (h : L x ≤ 0 ∨ w x ≤ L x ∨ w x ≤ 0) :
    faceSplice θ L w u v x = if L x ≤ 0 then u x else v x := by
  by_cases hw : 0 < w x
  · rw [faceSplice_apply, faceWeight_apply, ite_eq_left hw]
    split_ifs with ht
    · simp [left _ (div_nonpos_of_nonpos_of_nonneg ht hw.le)]
    · rw [right _ ((one_le_div hw).mpr (h.resolve_left ht |>.resolve_right hw.not_ge))]
      simp
  · simp only [faceSplice_apply, faceWeight_apply, ite_eq_right hw]
    split_ifs <;> simp

theorem faceSplice_of_equal (θ : ℝ → ℝ) (L : E →L[ℝ] ℝ) (w : E → ℝ) {u v : E → E} {x : E}
    (h : u x = v x) : faceSplice θ L w u v x = u x := by simp [faceSplice_apply, h]

theorem faceSplice_continuousAt_of_equal {θ : ℝ → ℝ} (rangeθ : ∀ z, θ z ∈ Icc 0 1)
    (L : E →L[ℝ] ℝ) (w : E → ℝ) {u v : E → E} {x : E}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (he : u x = v x) :
    ContinuousAt (faceSplice θ L w u v) x := by
  have bd (y : E) : faceWeight θ (w y) (L y) ∈ Icc 0 1 := by
    rw [faceWeight_apply]
    split_ifs <;> first | exact rangeθ _ | simp
  have lim : Tendsto (fun y => ‖v y - u y‖) (𝓝 x) (𝓝 0) := by
    simpa [he] using (hv.sub hu).norm.tendsto
  have term : Tendsto (fun y => faceWeight θ (w y) (L y) • (v y-u y)) (𝓝 x) (𝓝 0) :=
    squeeze_zero_norm (fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bd y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (bd y).2) lim
  change Tendsto _ _ (𝓝 (faceSplice θ L w u v x))
  rw [faceSplice_of_equal _ _ _ he]
  change Tendsto (fun y => u y + faceWeight θ (w y) (L y) • (v y-u y)) (𝓝 x) (𝓝 (u x))
  simpa only [add_zero] using hu.tendsto.add term

/-- A homogeneous width gives a constant weight along each ray. In affine
coordinates the splice therefore inherits homogeneity of both branches. -/
theorem faceSplice_radial {θ : ℝ → ℝ} {L : E →L[ℝ] ℝ} {w : E → ℝ} {u v : E → E}
    {a c x : E} {t : ℝ} (ha : L a = 0) (ht : 0 < t)
    (hw : w (a + t • (x-a)) = t*w x)
    (hu : u (a + t • (x-a)) = c + t • (u x-c))
    (hv : v (a + t • (x-a)) = c + t • (v x-c)) :
    faceSplice θ L w u v (a + t • (x-a)) = c + t • (faceSplice θ L w u v x-c) := by
  have scale : faceWeight θ (t*w x) (t*L x) = faceWeight θ (w x) (L x) := by
    have eqp : 0 < t*L x ↔ 0 < L x := mul_pos_iff_of_pos_left ht
    have eqn := not_congr eqp
    simp only [not_lt] at eqn
    simp only [faceWeight_apply, mul_pos_iff_of_pos_left ht, eqn,
      mul_div_mul_left _ _ ht.ne']
  simp only [faceSplice_apply, map_add, map_smul, map_sub, ha, zero_add, sub_zero, smul_eq_mul,
    hw, hu, hv, scale]
  module

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Function Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two smooth branches of a locally injective map that meet on a flat
interface admit a regular interpolation. The positive width can be prescribed
with a uniform upper bound and slope bound, and can vanish on protected sets. -/
theorem smooth_face_splice_with_width {K N : Set E} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (L : E →L[ℝ] ℝ) (n : E) (hn : L n = 1) {u v : E → E}
    (hu : ContDiffOn ℝ ∞ u N) (hv : ContDiffOn ℝ ∞ v N)
    (regu : ∀ x ∈ N, Injective (fderiv ℝ u x)) (regv : ∀ x ∈ N, Injective (fderiv ℝ v x))
    (agree : ∀ x ∈ N, L x = 0 → u x = v x)
    (inj : ∀ x ∈ K, L x = 0 → ∃ S ∈ 𝓝 x, InjOn (fun y => if L y ≤ 0 then u y else v y) S) :
    ∃ (r : ℝ) (θ : ℝ → ℝ), 0 < r ∧ ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧
      (∀ z, z ≤ 0 → θ z = 0) ∧ (∀ z, 1 ≤ z → θ z = 1) ∧
      ∀ (w : E → ℝ), ContinuousOn w N → (∀ x ∈ N, 0 ≤ w x) →
      (∀ x ∈ N, 0 < w x → x ∈ K ∧ w x < r ∧ ContDiffAt ℝ ∞ w x ∧ ‖fderiv ℝ w x‖ ≤ 1) →
      ContinuousOn (faceSplice θ L w u v) N ∧
        ∀ x ∈ N, 0 < w x ∨ L x ≠ 0 →
          ContDiffAt ℝ ∞ (faceSplice θ L w u v) x ∧ Injective (fderiv ℝ (faceSplice θ L w u v) x) := by
  have cu (x) (hx : x ∈ N) := hu.contDiffAt (hN.mem_nhds hx)
  have cv (x) (hx : x ∈ N) := hv.contDiffAt (hN.mem_nhds hx)
  obtain ⟨η, hη, margin⟩ := face_operator_margin hK L
    ((hu.continuousOn_fderiv_of_isOpen hN (by simp)).mono hKN)
    ((hv.continuousOn_fderiv_of_isOpen hN (by simp)).mono hKN) (by
      intro x hx hL t ht
      obtain ⟨S, hS, hI⟩ := inj x hx hL
      exact regular_derivative_segment L hL hn (Filter.Eventually.mono (hN.mem_nhds (hKN hx)) (fun y hy => agree y hy))
        ((cu x (hKN hx)).of_le (by simp)) ((cv x (hKN hx)).differentiableAt (by simp))
        (regu x (hKN hx)) (regv x (hKN hx)) hS hI ht)
  obtain ⟨R, hR, C, hC, bound⟩ := face_difference_bound hK hN hKN L n hn
    (hu.of_le (by simp)) (hv.of_le (by simp)) agree
  obtain ⟨θ, a, ha, cθ, rangeθ, zeroθ, oneθ, small⟩ :=
    slow_transition (ε := η/(C*(‖L‖+1))) (by positivity)
  have left (z : ℝ) (hz : z ≤ 0) := zeroθ z (hz.trans ha.le)
  refine ⟨min R η, θ, lt_min hR hη, cθ, rangeθ, left, oneθ, ?_⟩
  intro w cw nonnegw width
  let F := faceSplice θ L w u v
  have reg (x : E) (hx : x ∈ N) (good : 0 < w x ∨ L x ≠ 0) :
      ContDiffAt ℝ ∞ F x ∧ Injective (fderiv ℝ F x) := by
    have outside (y : E) := faceSplice_outside left oneθ L w u v (x := y)
    have cw' := (cw x hx).continuousAt (hN.mem_nhds hx)
    by_cases neg : L x < 0
    · have he : F =ᶠ[𝓝 x] u := by
        filter_upwards [L.continuous.continuousAt.eventually_lt continuousAt_const neg] with y hy
        simpa only [ite_eq_left hy.le] using outside y (Or.inl hy.le)
      exact ⟨(cu x hx).congr_of_eventuallyEq he, he.fderiv_eq (𝕜 := ℝ) ▸ regu x hx⟩
    by_cases past : w x < L x
    · have he : F =ᶠ[𝓝 x] v := by
        filter_upwards [cw'.eventually_lt L.continuous.continuousAt past, hN.mem_nhds hx] with y hy hyN
        simpa only [ite_eq_right ((nonnegw y hyN).trans_lt hy).not_ge] using
          outside y (Or.inr (Or.inl hy.le))
      exact ⟨(cv x hx).congr_of_eventuallyEq he, he.fderiv_eq (𝕜 := ℝ) ▸ regv x hx⟩
    have hband : L x ∈ Icc 0 (w x) := ⟨le_of_not_gt neg, le_of_not_gt past⟩
    have hpos : 0 < w x := good.elim id (fun h => (lt_of_le_of_ne hband.1 h.symm).trans_le hband.2)
    obtain ⟨hxK, hr, sw, dsmall⟩ := width x hx hpos
    let α (y : E) := θ (L y / w y)
    have hα : ContDiffAt ℝ ∞ α x := cθ.contDiffAt.comp x (L.contDiff.contDiffAt.div sw hpos.ne')
    have he : F =ᶠ[𝓝 x] (fun y => u y + α y • (v y-u y)) := by
      filter_upwards [continuousAt_const.eventually_lt cw' hpos] with y hy
      simp [F, faceSplice_apply, faceWeight_apply, hy, α]
    have dα := (hα.differentiableAt (by simp)).hasFDerivAt
    have du := ((cu x hx).differentiableAt (by simp)).hasFDerivAt
    have dv := ((cv x hx).differentiableAt (by simp)).hasFDerivAt
    have df := (du.fun_add (dα.fun_smul (dv.fun_sub du))).congr_of_eventuallyEq he
    have diffus : |L x| < min R η := by rw [abs_of_nonneg hband.1]; exact hband.2.trans_lt hr
    have de := splice_derivative_error L hC hband hpos (sw.differentiableAt (by simp)) dsmall
      (cθ.differentiable (by simp)) (bound x hxK (diffus.trans_le (min_le_left ..)).le) small
    refine ⟨((cu x hx).add (hα.smul ((cv x hx).sub (cu x hx)))).congr_of_eventuallyEq he, ?_⟩
    rw [df.fderiv]
    convert margin x hxK (diffus.trans_le (min_le_right ..)) (α x) (rangeθ _) _ de using 2
    module
  refine ⟨?_, reg⟩
  intro x hx
  by_cases h : L x = 0
  · exact (faceSplice_continuousAt_of_equal rangeθ L w (cu x hx).continuousAt
      (cv x hx).continuousAt (agree x hx h)).continuousWithinAt
  · exact (reg x hx (Or.inr h)).1.continuousAt.continuousWithinAt

end Submission.Lib.SmoothFaceSplicing

namespace Submission.Lib.SmoothFaceSplicing

open Function Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A relatively compact open set has a smooth defining width with a
prescribed upper bound and a uniform differential bound. -/
theorem exists_small_face_width {U : Set E} (hU : IsOpen U) (hK : IsCompact (closure U))
    {r : ℝ} (hr : 0 < r) : ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, w x ∈ Ico 0 r) ∧
      (∀ x, 0 < w x ↔ x ∈ U) ∧ ∀ x ∈ U, ‖fderiv ℝ w x‖ ≤ 1 := by
  obtain ⟨β, hβ, rangeβ, supportβ, -⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hU isClosed_empty (empty_subset U)
  obtain ⟨M, bound⟩ := hK.exists_bound_of_continuousOn
    (hβ.continuous_fderiv (by simp)).continuousOn
  let a := min (r/2) (1/(1+|M|))
  have den : 0 < 1+|M| := by positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ar : a < r := (min_le_left ..).trans_lt (by linarith)
  have aM : a*(1+|M|) ≤ 1 := (le_div_iff₀ den).mp (min_le_right ..)
  have rb (x : E) : β x ∈ Icc 0 1 := rangeβ (mem_range_self x)
  refine ⟨fun x => a * β x, contDiff_const.mul hβ, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg ha.le (rb x).1, (mul_le_of_le_one_right ha.le (rb x).2).trans_lt ar⟩
  · intro x
    rw [mul_pos_iff_of_pos_left ha, ← supportβ, mem_support]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (rb x).1 h.symm⟩
  · intro x hx
    have d : HasFDerivAt (fun y => a * β y) (a • fderiv ℝ β x) x :=
      (hβ.differentiable (by simp) x).hasFDerivAt.const_smul a
    rw [d.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left _ ha.le).trans aM
    have b := bound x (subset_closure hx)
    linarith [le_abs_self M]

/-- Localized rounding of a nonlinear face. It keeps both given branches
off the chosen open set and outside any prescribed thin slab. -/
theorem localize_smooth_face {U N : Set E} (hU : IsOpen U) (hK : IsCompact (closure U))
    (hN : IsOpen N) (hUN : closure U ⊆ N) (L : E →L[ℝ] ℝ) (n : E) (hn : L n = 1)
    {u v : E → E} (hu : ContDiffOn ℝ ∞ u N) (hv : ContDiffOn ℝ ∞ v N)
    (regu : ∀ x ∈ N, Injective (fderiv ℝ u x)) (regv : ∀ x ∈ N, Injective (fderiv ℝ v x))
    (agree : ∀ x ∈ N, L x = 0 → u x = v x)
    (inj : ∀ x ∈ closure U, L x = 0 → ∃ S ∈ 𝓝 x, InjOn (fun y => if L y ≤ 0 then u y else v y) S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : E → E, ContinuousOn f N ∧
      (∀ x, x ∉ U ∨ δ ≤ |L x| → f x = if L x ≤ 0 then u x else v x) ∧
      ∀ x ∈ N, x ∈ U ∨ L x ≠ 0 → ContDiffAt ℝ ∞ f x ∧ Injective (fderiv ℝ f x) := by
  obtain ⟨r, θ, hr, _, _, left, right, make⟩ := smooth_face_splice_with_width hK hN hUN
    L n hn hu hv regu regv agree inj
  obtain ⟨w, cw, rb, pos, dw⟩ := exists_small_face_width hU hK (lt_min hr hδ)
  obtain ⟨cont, reg⟩ := make w cw.continuous.continuousOn (fun x _ => (rb x).1)
    (fun x _ h => ⟨subset_closure ((pos x).mp h), (rb x).2.trans_le (min_le_left ..),
      cw.contDiffAt, dw x ((pos x).mp h)⟩)
  refine ⟨faceSplice θ L w u v, cont, ?_, fun x hx h => reg x hx (h.imp (pos x).mpr id)⟩
  intro x h
  apply faceSplice_outside left right
  rcases h with no | far
  · exact Or.inr (Or.inr (le_of_not_gt (fun h => no ((pos x).mp h))))
  · by_cases l : L x ≤ 0
    · exact Or.inl l
    · rw [abs_of_pos (lt_of_not_ge l)] at far
      exact Or.inr (Or.inl ((rb x).2.le.trans ((min_le_right ..).trans far)))

end Submission.Lib.SmoothFaceSplicing
