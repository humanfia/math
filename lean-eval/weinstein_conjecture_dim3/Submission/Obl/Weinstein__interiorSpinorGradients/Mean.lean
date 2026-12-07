import Mathlib

/-! A local gradient estimate for a scalar equation with divergence-form errors.
We differentiate averages on concentric dilates of a radial test function. -/

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

abbrev Coords := Fin 3 → ℝ

def axis (i : Fin 3) : Coords := Pi.single i 1

lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis, Pi.norm_single]

lemma coord_expand (x : Coords) : ∑ i, x i • axis i = x := by
  ext j
  simp [axis, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def part (i : Fin 3) (f : Coords → E) (x : Coords) := fderiv ℝ f x (axis i)

theorem part_smooth {f : Coords → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma part_comm {f : Coords → E} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    part i (part j f) = part j (part i f) := by
  ext x
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable_one x
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (axis j)) x (axis i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (axis i)) x (axis j)
  rw [fderiv_clm_apply hd (differentiableAt_const (axis j)),
    fderiv_clm_apply hd (differentiableAt_const (axis i))]
  simp
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private structure Test where
  f : Coords → ℝ
  sm : ContDiff ℝ ∞ f
  vanish : ∀ z, 1 < ‖z‖ → f z = 0

local instance : CoeFun Test (fun _ ↦ Coords → ℝ) := ⟨Test.f⟩

private lemma Test.compact (k : Test) : HasCompactSupport k.f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coords) 1)
    (fun x hx ↦ by simpa [mem_closedBall, dist_zero_right] using le_of_not_gt (fun h ↦ hx (k.vanish x h)))

private def Test.diff (k : Test) (i : Fin 3) : Test where
  f := part i k.f
  sm := part_smooth k.sm i
  vanish z hz := by
    have he : k.f =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with x hx using k.vanish x hx
    simp [part, he.fderiv_eq]

private def Test.moment (k : Test) (i : Fin 3) : Test where
  f x := x i * k x
  sm := (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).mul k.sm
  vanish x hx := by simp [k.vanish x hx]

private def Test.mean (k : Test) (f : Coords → ℂ) (t : ℝ) : ℂ := ∫ z, k z • f (t • z)

private def Test.size (k : Test) : ℝ := ∫ z, ‖k z‖

private lemma Test.int (k : Test) {f : Coords → ℂ} (hf : Continuous f) (t : ℝ) :
    Integrable (fun z ↦ k z • f (t • z)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have := k.sm.continuous
    fun_prop
  · exact k.compact.smul_right

private lemma Test.bound (k : Test) (f : Coords → ℂ) (t B : ℝ) (_hB : 0 ≤ B)
    (h : ∀ z : Coords, ‖z‖ ≤ 1 → ‖f (t • z)‖ ≤ B) :
    ‖k.mean f t‖ ≤ k.size * B := by
  rw [Test.mean, Test.size, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((k.sm.continuous.norm.integrable_of_hasCompactSupport
    k.compact.norm).mul_const B)
  filter_upwards with z
  rw [norm_smul]
  by_cases hz : ‖z‖ ≤ 1
  · gcongr; exact h z hz
  · simp [k.vanish z (lt_of_not_ge hz)]

private lemma Test.ibp (k : Test) {g : Coords → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) (i : Fin 3) :
    t • k.mean (part i g) t = -(k.diff i).mean g t := by
  let G := fun z : Coords ↦ g (t • z)
  have hG : ContDiff ℝ ∞ G := hg.comp (f := fun z : Coords ↦ t • z) (by fun_prop)
  have hd z : part i G z = t • part i g (t • z) := by
    have hh := (hg.differentiable (by simp) _).hasFDerivAt.comp z
      (t • ContinuousLinearMap.id ℝ Coords).hasFDerivAt
    unfold part
    rw [show fderiv ℝ G z = _ from hh.fderiv]
    simp
  have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (v := axis i) (f := k.f) (g := G) ((k.diff i).int hg.continuous t)
    (show Integrable (fun z ↦ k z • fderiv ℝ G z (axis i)) from
      (k.sm.continuous.smul (part_smooth hG i).continuous).integrable_of_hasCompactSupport k.compact.smul_right)
    (k.int hg.continuous t) (fun _ _ ↦ k.sm.differentiable (by simp) _)
    (fun _ _ ↦ hG.differentiable (by simp) _)
  unfold Test.mean
  rw [← integral_smul]
  convert H using 1
  apply integral_congr_ae
  filter_upwards with z
  change t • (k z • part i g (t • z)) = k z • part i G z
  rw [hd, smul_comm]
  rfl


private def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

private def squares (z : Coords) := ∑ i, z i ^ 2

private lemma squares_smooth : ContDiff ℝ ∞ squares := by unfold squares; fun_prop

private def radial : Test where
  f z := bump (squares z)
  sm := bump.contDiff.comp squares_smooth
  vanish z hz := by
    apply bump.zero_of_le_dist
    change 1 ≤ dist (squares z) 0
    rw [Real.dist_eq, sub_zero]
    have hex : ¬∀ i, ‖z i‖ ≤ 1 := fun h ↦ hz.not_ge ((pi_norm_le_iff_of_nonempty z).mpr h)
    push Not at hex
    obtain ⟨i, hi⟩ := hex
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ z j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    apply (le_trans · (le_abs_self _))
    exact le_trans (by nlinarith [sq_abs (z i), show 1 < |z i| from hi, sq_nonneg (|z i| - 1)] : 1 ≤ z i ^ 2) h

private lemma radial_mass : 0 < ∫ z, radial z := by
  apply integral_pos_of_integrable_nonneg_ne_zero radial.sm.continuous
    (radial.sm.continuous.integrable_of_hasCompactSupport radial.compact)
    (fun _ ↦ bump.nonneg) (x := 0)
  change bump (squares 0) ≠ 0
  simp [squares, bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)]

private lemma squares_part (z : Coords) (i : Fin 3) : part i squares z = 2 * z i := by
  have d (j : Fin 3) : DifferentiableAt ℝ (fun x : Coords ↦ x j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  unfold part squares
  rw [fderiv_fun_sum (A := fun j (x : Coords) ↦ x j ^ 2) (fun j _ ↦ (d j).pow 2)]
  simp [fderiv_fun_pow _ (d _), show ∀ j, fderiv ℝ (fun x : Coords ↦ x j) z =
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j from fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).fderiv,
    axis, Pi.single_apply]

private lemma moment_symm (i j : Fin 3) : ((radial.moment i).diff j).f =
    ((radial.moment j).diff i).f := by
  funext z
  have hd l : part l radial.f z = deriv bump (squares z) * (2 * z l) := by
    unfold part
    change fderiv ℝ (bump ∘ squares) z (axis l) = _
    rw [fderiv_comp _ (bump.contDiff.differentiable (by simp : ∞ ≠ 0) _)
      (squares_smooth.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      show fderiv ℝ squares z (axis l) = _ from squares_part z l, fderiv_eq_deriv_mul]
  have h (a b : Fin 3) : ((radial.moment a).diff b).f z =
      z a * part b radial.f z + (axis b a) * radial z := by
    change fderiv ℝ (fun x : Coords ↦ x a * radial.f x) z (axis b) = _
    rw [fderiv_fun_mul (show DifferentiableAt ℝ (fun x : Coords ↦ x a) z from
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).differentiableAt)
      (radial.sm.differentiable (by simp) _)]
    simp [part, show fderiv ℝ (fun x : Coords ↦ x a) z =
        ContinuousLinearMap.proj (R := ℝ) a from (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).fderiv, smul_eq_mul, mul_comm]
  rw [h, h, hd, hd]
  by_cases hij : i = j
  · subst j; rfl
  · simp [axis, hij, Ne.symm hij]; ring

private lemma Test.der (k : Test) {g : Coords → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (k.mean g) (∑ i, (k.moment i).mean (part i g) t) t := by
  let S := closedBall (0 : Coords) 1
  let F := fun (s : ℝ) (z : Coords) ↦ k z • g (s • z)
  have sm : ContDiff ℝ ∞ F.uncurry := by
    change ContDiff ℝ ∞ (fun x : ℝ × Coords ↦ k.f x.2 • g (x.1 • x.2))
    exact (k.sm.comp contDiff_snd).smul (hg.comp (contDiff_fst.smul contDiff_snd))
  have cp : IsCompact S := isCompact_closedBall ..
  have rep s : k.mean g s = ∫ z in S, F s z := by
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [F, k.vanish z (by simpa [S, mem_closedBall, not_le] using hz)]
  have h := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := t)
    univ_mem cp cp.measure_lt_top.ne (Subset.rfl) ((sm.of_le (by simp)).contDiffOn)).hasDerivAt
  simp_rw [funext rep]
  convert h using 1
  rw [ContinuousLinearMap.integral_apply]
  · have dd z : deriv (fun s ↦ F s z) t = k z • fderiv ℝ g (t • z) z := by
      have hh := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).smul_const z)).const_smul (k z)
      exact (show HasDerivAt (fun s ↦ F s z) _ t from hh).deriv.trans (by simp)
    simp_rw [fderiv_apply_one_eq_deriv, dd]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun z hz ↦ by
      simp [k.vanish z (by simpa [S, mem_closedBall, not_le] using hz)])]
    unfold Test.mean
    rw [← integral_finsetSum _ (fun i _ ↦ (k.moment i).int (part_smooth hg i).continuous t)]
    apply integral_congr_ae
    filter_upwards with z
    conv_rhs => arg 2; arg 2; rw [← coord_expand z]
    simp [part, map_sum, Finset.smul_sum, Test.moment, mul_left_comm, mul_assoc]
  · apply ContinuousOn.integrableOn_compact cp
    have hcont := ContDiffOn.fderiv_left (f := F) (s := S) (n := 0) isOpen_univ
      ((sm.of_le (by simp)).contDiffOn)
    exact ContinuousOn.comp (f := fun z : Coords ↦ (t,z))
      (g := fun x : ℝ × Coords ↦ fderiv ℝ (fun y ↦ F y x.2) x.1)
      hcont.continuousOn (by fun_prop) (fun z hz ↦ ⟨mem_univ t, hz⟩)


def cap (a : Fin 3 → ℝ) : ℝ := 1 + ∑ i, |a i|

lemma cap_one (a : Fin 3 → ℝ) : 1 ≤ cap a := by unfold cap; linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i ↦ |a i|) (fun i _ ↦ abs_nonneg _)]

lemma le_cap (a : Fin 3 → ℝ) (i : Fin 3) : a i ≤ cap a := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ |a j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  unfold cap
  linarith [le_abs_self (a i)]

private lemma Test.mean_sum (k : Test) (g : Fin 3 → Coords → ℂ)
    (hg : ∀ i, Continuous (g i)) (t : ℝ) :
    k.mean (fun z ↦ ∑ i, g i z) t = ∑ i, k.mean (g i) t := by
  unfold Test.mean
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ ↦ k.int (hg i) t)

private lemma Test.mean_sub (k : Test) {g f : Coords → ℂ}
    (hg : Continuous g) (hf : Continuous f) (t : ℝ) :
    k.mean (fun z ↦ g z - f z) t = k.mean g t - k.mean f t := by
  unfold Test.mean
  simp_rw [smul_sub]
  exact integral_sub (k.int hg t) (k.int hf t)

private lemma radial_switch {f : Coords → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3)
    {t : ℝ} (ht : 0 < t) :
    (radial.moment i).mean (part i (part j f)) t =
    (radial.moment j).mean (part i (part i f)) t := by
  apply (smul_right_injective _ ht.ne')
  dsimp only
  rw [part_comm hf i j, (radial.moment i).ibp (part_smooth hf i),
    (radial.moment j).ibp (part_smooth hf i)]
  simp only [Test.mean, moment_symm i j]

/-- At the center, a linearly vanishing flux error costs only its linear growth bound. -/
theorem divergence_gradient_estimate : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (f : Coords → ℂ) (g : Fin 3 → Coords → ℂ) (U B H : ℝ),
      ContDiff ℝ ∞ f → (∀ i, ContDiff ℝ ∞ (g i)) →
      0 ≤ U → 0 ≤ B → 0 ≤ H →
      (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ U) →
      (∀ z, ‖z‖ ≤ 1 → ‖∑ i, part i (g i) z‖ ≤ B) →
      (∀ i z, ‖z‖ ≤ 1 → ‖part i f z - g i z‖ ≤ H * ‖z‖) →
      ∀ j, ‖part j f 0‖ ≤ C * (U + B + H) := by
  let m := ∫ z, radial z
  have hm : 0 < m := radial_mass
  let a := fun j ↦ cap ![(radial.diff j).size, (radial.moment j).size,
    ∑ i, ((radial.moment j).diff i).size]
  let C := cap a
  refine ⟨max 1 (C/m), le_max_left .., ?_⟩
  intro f g U B H hf hg hU hB hH hu hb he j
  let M := radial.mean (part j f)
  have d := radial.der (part_smooth hf j)
  have est (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖∑ i, (radial.moment i).mean (part i (part j f)) t‖ ≤
        (radial.moment j).size * B + (∑ i, ((radial.moment j).diff i).size) * H := by
    let k := radial.moment j
    let e := fun i (z : Coords) ↦ part i f z - g i z
    have es i : ContDiff ℝ ∞ (e i) := (part_smooth hf i).sub (hg i)
    have ee i z : part i (e i) z = part i (part i f) z - part i (g i) z := by
      change fderiv ℝ (fun x ↦ part i f x - g i x) z (axis i) = _
      rw [fderiv_fun_sub ((part_smooth hf i).differentiable (by simp) z)
        ((hg i).differentiable (by simp) z)]
      rfl
    have within (z : Coords) (hz : ‖z‖ ≤ 1) : ‖t • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      simpa using mul_le_mul ht.2 hz (norm_nonneg _) zero_le_one
    have de i : ‖k.mean (part i (e i)) t‖ ≤ (k.diff i).size * H := by
      apply le_of_mul_le_mul_left (a := t) _ ht.1
      have heq := congrArg norm (k.ibp (es i) t i)
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, norm_neg] at heq
      rw [heq]
      rw [mul_left_comm]
      apply (k.diff i).bound (e i) t (t*H) (mul_nonneg ht.1.le hH)
      intro z hz
      apply (he i _ (within z hz)).trans
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [mul_nonneg (mul_nonneg hH ht.1.le) (sub_nonneg.mpr hz)]
    simp_rw [radial_switch hf _ j ht.1]
    have hs i : k.mean (part i (part i f)) t =
        k.mean (part i (g i)) t + k.mean (part i (e i)) t := by
      rw [show part i (e i) = _ from funext (ee i), k.mean_sub (part_smooth (part_smooth hf i) i).continuous
        (part_smooth (hg i) i).continuous]
      abel
    change ‖∑ i, k.mean (part i (part i f)) t‖ ≤ _
    simp_rw [hs, Finset.sum_add_distrib]
    apply (norm_add_le ..).trans
    apply add_le_add
    · rw [← k.mean_sum _ (fun i ↦ (part_smooth (hg i) i).continuous)]
      exact k.bound _ t B hB (fun z hz ↦ hb _ (within z hz))
    · exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ de i)).trans_eq
        (Finset.sum_mul ..).symm)
  have mean_change : ‖M 0 - M 1‖ ≤ (radial.moment j).size * B +
      (∑ i, ((radial.moment j).diff i).size) * H := by
    have rev (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1-s) (-1) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    have D (t : ℝ) : HasDerivAt (fun s ↦ M (1-s))
        ((-1 : ℝ) • ∑ i, (radial.moment i).mean (part i (part j f)) (1-t)) t :=
      (d (1-t)).scomp t (rev t)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun t _ ↦ (D t).hasDerivWithinAt) (fun t ht ↦ by
        simpa using est (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) 1 (by simp)
    simpa [M, Function.comp_def] using h
  have end_bound := (radial.diff j).bound f 1 U hU (by simpa using hu)
  have at_one : ‖M 1‖ ≤ (radial.diff j).size * U := by
    have hh := congrArg norm (radial.ibp hf 1 j)
    simpa [M, ← show ‖radial.mean (part j f) 1‖ = _ from (by simpa using hh : ‖radial.mean (part j f) 1‖ = ‖(radial.diff j).mean f 1‖)] using end_bound
  have at_zero : ‖M 0‖ = m * ‖part j f 0‖ := by
    change ‖∫ z, radial z • part j f ((0 : ℝ) • z)‖ = _
    simp only [zero_smul, integral_smul_const, norm_smul]
    rw [show ‖∫ z, radial z‖ = m from Real.norm_of_nonneg hm.le]
  have hz := norm_sub_le (M 0 - M 1) (-M 1)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, at_zero] at hz
  have hc (l : Fin 3) : ![(radial.diff j).size, (radial.moment j).size,
      ∑ i, ((radial.moment j).diff i).size] l ≤ C :=
    (le_cap _ l).trans (le_cap a j)
  have hc0 := mul_le_mul_of_nonneg_right (hc 0) hU
  have hc1 := mul_le_mul_of_nonneg_right (hc 1) hB
  have hc2 := mul_le_mul_of_nonneg_right (hc 2) hH
  dsimp at hc0 hc1 hc2
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (C/m)) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [hz, at_one, mean_change, hc0, hc1, hc2]

end Submission.Obl.Weinstein__interiorSpinorGradients
