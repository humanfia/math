import Submission.Port.RealIrreducible
import Mathlib
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
A holomorphic self-map of the right half-plane commuting with a nontrivial positive dilation
is itself a positive dilation. Schwarz's lemma gives equality at an interior point after
conjugating by Cayley maps. This needs no separate upper bound on the real part.
-/

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Metric Complex
open scoped ComplexConjugate

private noncomputable def cayley (a w : ℂ) : ℂ := (w - a) / (w + conj a)
private noncomputable def uncayley (ζ : ℂ) : ℂ := (1 + ζ) / (1 - ζ)

private lemma cayley_denom_ne {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    w + conj a ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
  linarith

private lemma cayley_norm_lt_one {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    ‖cayley a w‖ < 1 := by
  have hn := norm_pos_iff.mpr (cayley_denom_ne ha hw)
  rw [cayley, norm_div, div_lt_one hn]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos ha hw]

private lemma uncayley_denom_ne {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 - ζ ≠ 0 := by
  intro he
  have : ζ = 1 := (sub_eq_zero.mp he).symm
  simpa [this] using hζ

private lemma uncayley_re_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (uncayley ζ).re := by
  have hd : 0 < normSq (1 - ζ) := normSq_pos.mpr (uncayley_denom_ne hζ)
  have hz2 : normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  rw [uncayley, Complex.div_re, ← add_div]
  apply div_pos _ hd
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im, zero_add, zero_sub, normSq_apply] at *
  nlinarith

private lemma uncayley_zero : uncayley 0 = 1 := by simp [uncayley]

private lemma uncayley_cayley_one {w : ℂ} (hw : 0 < w.re) :
    uncayley (cayley 1 w) = w := by
  have hd : w + 1 ≠ 0 := by simpa using cayley_denom_ne (a := (1 : ℂ)) (by norm_num) hw
  have he : 1 - cayley 1 w ≠ 0 :=
    uncayley_denom_ne (cayley_norm_lt_one (by norm_num) hw)
  simp only [cayley, map_one] at he ⊢
  unfold uncayley
  field_simp
  <;> ring

private lemma cayley_injective {a u v : ℂ} (ha : 0 < a.re)
    (hu : 0 < u.re) (hv : 0 < v.re) (he : cayley a u = cayley a v) : u = v := by
  have hd := cayley_denom_ne ha hu
  have hd' := cayley_denom_ne ha hv
  have he' := (div_eq_div_iff hd hd').mp he
  have hane : a + conj a ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, conj_re, zero_re] at this
    linarith
  have : (u - v) * (a + conj a) = 0 := by linear_combination he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hane)

/-- Homogeneity and preservation of the right half-plane force a positive real dilation. -/
theorem eq_pos_real_mul_of_halfPlane_homogeneous {f : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 < w.re})
    (hpos : ∀ w : ℂ, 0 < w.re → 0 < (f w).re)
    (hhom : ∀ w : ℂ, 0 < w.re → f ((D : ℂ) * w) = (D : ℂ) * f w) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, 0 < w.re → f w = (a : ℂ) * w := by
  let a : ℂ := f 1
  have ha : 0 < a.re := hpos 1 (by norm_num)
  let g : ℂ → ℂ := fun ζ => cayley a (f (uncayley ζ))
  have hg0 : g 0 = 0 := by simp [g, uncayley_zero, cayley, a]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hU : 0 < (uncayley ζ).re := uncayley_re_pos hζ'
    have hf' := hf.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hU)
    have hu : DifferentiableAt ℂ uncayley ζ := by
      exact ((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) (uncayley_denom_ne hζ')
    have hcomp := hf'.comp ζ hu
    exact ((hcomp.sub_const a).div (hcomp.add_const (conj a))
      (cayley_denom_ne ha (hpos _ hU))).differentiableWithinAt
  have hgmap : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    exact (cayley_norm_lt_one ha (hpos _ (uncayley_re_pos (mem_ball_zero_iff.mp hζ)))).le
  let t : ℝ := (D - 1) / (D + 1)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith)]
    linarith
  have htc : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht0]
  have hut : uncayley (t : ℂ) = D := by
    have hD1 : (D + 1 : ℂ) ≠ 0 := by
      have : (D + 1 : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    dsimp [uncayley, t]
    push_cast
    field_simp
    <;> ring
  have hgt : g (t : ℂ) = ((D - 1 : ℝ) : ℂ) * a / ((D : ℂ) * a + conj a) := by
    dsimp [g]
    rw [hut]
    have h := hhom 1 (by norm_num)
    simp only [mul_one] at h
    rw [cayley, h]
    dsimp [a]
    congr 1
    push_cast
    ring
  have hgtn : ‖g (t : ℂ)‖ ≤ t := by
    have := Complex.norm_le_norm_of_mapsTo_ball hgd hgmap hg0 (by rwa [htc])
    rwa [htc] at this
  have haim : a.im = 0 := by
    have hDa : 0 < ((D : ℂ) * a).re := by simp; positivity
    have hden : 0 < ‖(D : ℂ) * a + conj a‖ := norm_pos_iff.mpr (cayley_denom_ne ha hDa)
    rw [hgt, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < D - 1)] at hgtn
    have hh := (div_le_iff₀ hden).mp hgtn
    have hD1 : 0 < D + 1 := by linarith
    have hh' : (D + 1) * ‖a‖ ≤ ‖(D : ℂ) * a + conj a‖ := by
      dsimp [t] at hh
      have := (le_div_iff₀ hD1).mp (show (D - 1) * ‖a‖ ≤
        (D - 1) * ‖(D : ℂ) * a + conj a‖ / (D + 1) by simpa [div_mul_eq_mul_div] using hh)
      nlinarith
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (D + 1) * ‖a‖) (norm_nonneg _)).mpr hh'
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
    simp only [normSq_apply, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, add_re, add_im, conj_re, conj_im] at hsq
    have : a.im ^ 2 = 0 := by nlinarith [sq_nonneg a.im]
    exact (sq_eq_zero_iff).mp this
  have hareal : (a.re : ℂ) = a := by
    apply Complex.ext <;> simp [haim]
  have hgt' : g (t : ℂ) = t := by
    rw [hgt, ← hareal]
    simp only [Complex.conj_ofReal]
    have han : (a.re : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hDn : (D + 1 : ℂ) ≠ 0 := by
      have : (D + 1 : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    dsimp [t]
    push_cast
    field_simp
    <;> ring
  have hslope : dslope g 0 (t : ℂ) = 1 := by
    rw [dslope_of_ne g (by exact_mod_cast ht0.ne'), slope_def_field, sub_zero, hg0, sub_zero, hgt']
    exact div_self (by exact_mod_cast ht0.ne')
  have hgid : ∀ ζ ∈ ball (0 : ℂ) 1, g ζ = ζ := by
    have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hgd
      (by simpa [hg0] using hgmap) (mem_ball_zero_iff.mpr (by rwa [htc]))
      (by rw [hslope]; norm_num)
    intro ζ hζ
    simpa [hg0, hslope] using he hζ
  refine ⟨a.re, ha, fun w hw => ?_⟩
  have hc := cayley_norm_lt_one (a := (1 : ℂ)) (by norm_num) hw
  have he := hgid (cayley 1 w) (mem_ball_zero_iff.mpr hc)
  dsimp [g] at he
  rw [uncayley_cayley_one hw] at he
  have hw' : 0 < ((a.re : ℂ) * w).re := by simp; positivity
  apply cayley_injective ha (hpos w hw) hw'
  rw [he, hareal]
  have hac : conj a = a := Complex.conj_eq_iff_im.mpr haim
  simp only [cayley, hac, map_one]
  have han : a ≠ 0 := by
    intro he
    rw [he, zero_re] at ha
    exact lt_irrefl _ ha
  rw [show a * w - a = a * (w - 1) by ring,
    show a * w + a = a * (w + 1) by ring, mul_div_mul_left _ _ han]


/-- A compatible local dilation law extends a holomorphic half-plane self-map to the whole
half-plane, provided the domain absorbs every point under inverse dilation. -/
theorem eq_pos_real_mul_of_local_halfPlane_homogeneous {f : ℂ → ℂ} {D : ℝ} {S : Set ℂ}
    (hD : 1 < D) (hSo : IsOpen S) (hSH : ∀ w ∈ S, 0 < w.re)
    (hdown : ∀ w ∈ S, w / (D : ℂ) ∈ S)
    (habs : ∀ w : ℂ, 0 < w.re → ∃ n : ℕ, w / (D : ℂ) ^ n ∈ S)
    (hf : DifferentiableOn ℂ f S) (hpos : ∀ w ∈ S, 0 < (f w).re)
    (hhom : ∀ w ∈ S, (D : ℂ) * w ∈ S → f ((D : ℂ) * w) = (D : ℂ) * f w) :
    ∃ a : ℝ, 0 < a ∧ ∀ w ∈ S, f w = (a : ℂ) * w := by
  classical
  have hDp : 0 < D := by linarith
  have hDn : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hDp.ne'
  have hpown : ∀ w ∈ S, ∀ n : ℕ, w / (D : ℂ) ^ n ∈ S := by
    intro w hw n
    induction n with
    | zero => simpa using hw
    | succ n ih => simpa [pow_succ, ← div_div] using hdown _ ih
  have hscale : ∀ w ∈ S, ∀ n : ℕ, (D : ℂ) ^ n * f (w / (D : ℂ) ^ n) = f w := by
    intro w hw n
    induction n with
    | zero => simp
    | succ n ih =>
      have hv := hpown w hw n
      have hv' := hdown _ hv
      have hid : (D : ℂ) * ((w / (D : ℂ) ^ n) / D) = w / (D : ℂ) ^ n := by field_simp
      have he := hhom _ hv' (hid.symm ▸ hv)
      rw [hid] at he
      rw [pow_succ, ← div_div, mul_assoc, ← he, ih]
  have hcompat : ∀ w : ℂ, ∀ n m : ℕ, w / (D : ℂ) ^ n ∈ S → w / (D : ℂ) ^ m ∈ S →
      (D : ℂ) ^ n * f (w / (D : ℂ) ^ n) = (D : ℂ) ^ m * f (w / (D : ℂ) ^ m) := by
    intro w n m hn hm
    wlog hnm : n ≤ m generalizing n m
    · exact (this m n hm hn (Nat.le_of_not_ge hnm)).symm
    have he := hscale _ hn (m - n)
    have hp : (D : ℂ) ^ n * (D : ℂ) ^ (m - n) = (D : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hnm]
    have he' := congrArg (fun q : ℂ => (D : ℂ) ^ n * q) he
    rw [div_div, hp, ← mul_assoc, hp] at he'
    exact he'.symm
  choose N hN using habs
  let F : ℂ → ℂ := fun w => if hw : 0 < w.re then
    (D : ℂ) ^ N w hw * f (w / (D : ℂ) ^ N w hw) else 0
  have hformula : ∀ w : ℂ, 0 < w.re → ∀ n : ℕ, w / (D : ℂ) ^ n ∈ S →
      F w = (D : ℂ) ^ n * f (w / (D : ℂ) ^ n) := by
    intro w hw n hn
    simp only [F, dite_eq_left hw]
    exact hcompat w _ n (hN w hw) hn
  have hFpos : ∀ w : ℂ, 0 < w.re → 0 < (F w).re := by
    intro w hw
    rw [hformula w hw _ (hN w hw), ← ofReal_pow, re_ofReal_mul]
    simpa only [ofReal_pow] using mul_pos (pow_pos hDp (N w hw)) (hpos _ (hN w hw))
  have hFd : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
    intro w hw
    let n := N w hw
    have hn : w / (D : ℂ) ^ n ∈ S := hN w hw
    have hloc : F =ᶠ[nhds w] (fun v => (D : ℂ) ^ n * f (v / (D : ℂ) ^ n)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw,
        (hSo.preimage (continuous_id.div_const ((D : ℂ) ^ n))).mem_nhds hn] with v hv hvn
      exact hformula v hv n hvn
    have hdiff : DifferentiableAt ℂ (fun v => (D : ℂ) ^ n * f (v / (D : ℂ) ^ n)) w :=
      ((hf.differentiableAt (hSo.mem_nhds hn)).comp w
        (differentiableAt_id.div_const _)).const_mul _
    exact (hdiff.congr_of_eventuallyEq hloc).differentiableWithinAt
  have hFhom : ∀ w : ℂ, 0 < w.re → F ((D : ℂ) * w) = (D : ℂ) * F w := by
    intro w hw
    have hDw : 0 < ((D : ℂ) * w).re := by simp; positivity
    let n := N w hw
    have hn : w / (D : ℂ) ^ n ∈ S := hN w hw
    have he : (D : ℂ) * w / (D : ℂ) ^ (n + 1) = w / (D : ℂ) ^ n := by
      rw [pow_succ]
      field_simp
    rw [hformula w hw n hn, hformula _ hDw (n + 1) (he.symm ▸ hn), he, pow_succ]
    ring
  obtain ⟨a, ha, hFa⟩ := eq_pos_real_mul_of_halfPlane_homogeneous hD hFd hFpos hFhom
  refine ⟨a, ha, fun w hw => ?_⟩
  have he := hformula w (hSH w hw) 0 (by simpa using hw)
  simp only [pow_zero, div_one, one_mul] at he
  rw [← he, hFa w (hSH w hw)]

end Submission.Obl.symmetric_basin_polynomial_correspondence
